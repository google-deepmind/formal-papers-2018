module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Innocent Ndikubwayo, "Criterion of reality
   of zeros in a polynomial sequence satisfying a three-term recurrence relation",
   arXiv:1812.08601, https://arxiv.org/abs/1812.08601. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_08601.CharacteristicCurve

/-!
# Main Reality Criterion (Theorem 5: Necessity, Sharp Repaired Iff, and Corollaries)

This module formalizes Theorem 5 of Innocent Ndikubwayo, "Criterion of reality of zeros in a
polynomial sequence satisfying a three-term recurrence relation" (`arXiv:1812.08601`):

1. **Necessity (parts (a)–(e) and behavior at $\infty$)**: `theorem5_necessity_a`,
   `theorem5_necessity_b`, `theorem5_necessity_c`, `theorem5_necessity_d`,
   `theorem5_necessity_e`, `theorem5_necessity_infty`, and `theorem5_necessity`.
2. **Sharp repaired criterion**: `theorem5_repaired_iff` proves that for coprime real polynomials
   $Q_1, Q_2$ with $Q_2 \neq 0$ and $Q_1^2 / Q_2$ non-constant, all zeros of $P_i$ ($i \ge 1$)
   are real if and only if conditions (a)–(e) hold together with the infinity boundary condition
   ($\deg Q_2 \le 2 \deg Q_1 + 1$, or $\deg Q_2 = 2 \deg Q_1 + 2$ with
   $\mathrm{lc}(Q_2) > 0$).
3. **Degree-balanced corollary & constant-map remark**: `theorem5_iff_of_natDegree_le` gives the
   five-condition equivalence when $\deg Q_2 \le 2 \deg Q_1 + 1$, and
   `constant_case_allZerosReal_discriminant_zero` records the degenerate constant-ratio boundary.

## Main declarations

* `Papers.arxiv_1812_08601.theorem5_necessity_a`,
  `Papers.arxiv_1812_08601.theorem5_necessity_b`,
  `Papers.arxiv_1812_08601.theorem5_necessity_c`,
  `Papers.arxiv_1812_08601.theorem5_necessity_d`,
  `Papers.arxiv_1812_08601.theorem5_necessity_e`,
  `Papers.arxiv_1812_08601.theorem5_necessity_infty`,
  `Papers.arxiv_1812_08601.theorem5_necessity`
* `Papers.arxiv_1812_08601.theorem5_repaired_iff`,
  `Papers.arxiv_1812_08601.theorem5_iff_of_natDegree_le`,
  `Papers.arxiv_1812_08601.constant_case_allZerosReal_discriminant_zero`
-/

namespace Papers.arxiv_1812_08601

open Complex Filter Function OnePoint Polynomial Set TauCeti.RiemannSurface Topology

public section

section TheoremFiveNecessity

/-- Reality of all zeros of `P_i` (`i ≥ 1`) implies `Q₁ ≠ 0` and all zeros of `Q₁` are real and
simple. -/
theorem theorem5_necessity_a {Q₁ Q₂ : ℝ[X]} (hcop : IsCoprime Q₁ Q₂)
    (hnc : ∀ c : ℂ, (Q₁ ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ))
    (hreal : AllZerosReal Q₁ Q₂) :
    Q₁ ≠ 0 ∧ ∀ z : ℂ, (Q₁.map (algebraMap ℝ ℂ)).IsRoot z →
      z.im = 0 ∧ Polynomial.rootMultiplicity z (Q₁.map (algebraMap ℝ ℂ)) = 1 := by
  have hQ₁_ne : Q₁ ≠ 0 := by
    intro h0
    have hP1 : (threeTermPoly Q₁ Q₂ 1).map (algebraMap ℝ ℂ) = 0 := by
      simp [threeTermPoly_one, h0]
    have him : Complex.I.im = 0 := hreal 1 le_rfl Complex.I (by rw [hP1]; simp)
    simp at him
  refine ⟨hQ₁_ne, fun z hz ↦ ?_⟩
  have hP1_root : ((threeTermPoly Q₁ Q₂ 1).map (algebraMap ℝ ℂ)).IsRoot z := by
    rw [threeTermPoly_one, Polynomial.map_neg, Polynomial.IsRoot.def, eval_neg,
      Polynomial.IsRoot.def.mp hz, neg_zero]
  have him : z.im = 0 := hreal 1 le_rfl z hP1_root
  refine ⟨him, ?_⟩
  set x₀ : ℝ := z.re
  have hz_eq : z = (x₀ : ℂ) := Complex.ext rfl (by simp [him])
  have hx₀ : Q₁.IsRoot x₀ := by
    rw [Polynomial.IsRoot.def] at hz ⊢
    rw [hz_eq, eval_map_ofReal] at hz
    exact Complex.ofReal_eq_zero.mp hz
  rw [hz_eq, rootMultiplicity_map_ofReal hQ₁_ne x₀]
  obtain ⟨hk_pos, _, U, r, e, _, _, hr, _, hsrc, htgt, _, _, heim, hQ₂ne, hgeq⟩ :=
    exists_real_local_pow_normalForm_at_Q1_root hcop hQ₁_ne hx₀
  by_contra hne1
  have hk2 : 2 ≤ Q₁.rootMultiplicity x₀ := by omega
  set m : ℕ := 2 * Q₁.rootMultiplicity x₀
  have hm4 : 4 ≤ m := by omega
  set s : ℝ := if 0 < Q₂.eval x₀ then 1 else -1
  set kidx : ℕ := if 0 < Q₂.eval x₀ then 2 else 1
  have hkidx1 : 1 ≤ kidx := by simp only [kidx]; split_ifs <;> omega
  have hkidxm : kidx < m := by simp only [kidx]; split_ifs <;> omega
  have hsign_pos : (-1 : ℝ) ^ kidx * s = 1 := by
    simp only [kidx, s]
    split_ifs <;> norm_num
  set ρ : ℝ := min (r / 2) (1 / 2)
  have hρ0 : 0 < ρ := lt_min (by linarith) (by norm_num)
  have hρr : ρ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρle : ρ ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  obtain ⟨w, hwU, hwim, hgw⟩ :=
    exists_nonreal_realVal_of_normalForm (by omega : 2 ≤ m) hsrc htgt heim hgeq kidx hkidx1 hkidxm
      hρ0 hρr
  rw [hsign_pos, one_mul] at hgw
  have hw_gamma : w ∈ gammaQReal Q₁ Q₂ := by
    refine ⟨hQ₂ne w hwU, ?_, ?_, ?_⟩
    · rw [hgw, Complex.ofReal_im]
    · rw [hgw, Complex.ofReal_re]
      positivity
    · rw [hgw, Complex.ofReal_re]
      have hle1 : ρ ^ m ≤ 1 := pow_le_one₀ hρ0.le hρle
      linarith
  exact hwim ((allZerosReal_iff_gammaQReal_subset_real hcop hnc).mp hreal w hw_gamma)

/-- Reality of all zeros of `P_i` (`i ≥ 1`) implies there is no Jordan curve
`γ ⊆ tildeGammaQ Q₁ Q₂ \ RP1`. -/
theorem theorem5_necessity_b {Q₁ Q₂ : ℝ[X]} (hcop : IsCoprime Q₁ Q₂) (hQ₂ : Q₂ ≠ 0)
    (hnc : ∀ c : ℂ, (Q₁ ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ))
    (hreal : AllZerosReal Q₁ Q₂) :
    ¬ ∃ γ : Set CP1, TauCeti.IsJordanCurve γ ∧ γ ⊆ tildeGammaQ Q₁ Q₂ \ RP1 := by
  rintro ⟨γ, hγ, hsub⟩
  obtain ⟨z, hzim, hz_gamma⟩ :=
    exists_nonreal_gammaQReal_of_isJordanCurve_disjoint_RP1 hcop hQ₂ hnc hγ hsub
  exact hzim ((allZerosReal_iff_gammaQReal_subset_real hcop hnc).mp hreal z hz_gamma)

/-- Reality of all zeros of `P_i` (`i ≥ 1`) implies all complex roots of the discriminant
`D = Q₁^2 - 4 * Q₂` are real. -/
theorem theorem5_necessity_c {Q₁ Q₂ : ℝ[X]} (hcop : IsCoprime Q₁ Q₂)
    (hnc : ∀ c : ℂ, (Q₁ ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ))
    (hreal : AllZerosReal Q₁ Q₂) :
    ∀ z : ℂ, ((discriminant Q₁ Q₂).map (algebraMap ℝ ℂ)).IsRoot z → z.im = 0 := by
  intro z hDz
  rw [discriminant_def, Polynomial.IsRoot.def, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_mul, Polynomial.map_C, map_ofNat, eval_sub, eval_pow, eval_mul,
    eval_C, sub_eq_zero] at hDz
  have hQ₂z : (Q₂.map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
    intro h0
    have h1 : (Q₁.map (algebraMap ℝ ℂ)).eval z = 0 := by
      rw [h0, mul_zero, sq_eq_zero_iff] at hDz
      exact hDz
    obtain ⟨a, b, hab⟩ := hcop.map (Polynomial.mapRingHom (algebraMap ℝ ℂ))
    have he := congrArg (Polynomial.eval z) hab
    simp [h1, h0] at he
  have hz_gamma : z ∈ gammaQReal Q₁ Q₂ := by
    have hval : ((Q₁.map (algebraMap ℝ ℂ)).eval z) ^ 2 / (Q₂.map (algebraMap ℝ ℂ)).eval z =
        ((4 : ℝ) : ℂ) := by
      rw [hDz]
      field_simp [hQ₂z]
      norm_num
    refine ⟨hQ₂z, ?_, ?_, ?_⟩
    · rw [hval, Complex.ofReal_im]
    · rw [hval, Complex.ofReal_re]; norm_num
    · rw [hval, Complex.ofReal_re]
  exact (allZerosReal_iff_gammaQReal_subset_real hcop hnc).mp hreal z hz_gamma

/-- Reality of all zeros of `P_i` (`i ≥ 1`) implies no critical value of `f = Q₁^2 / Q₂`
(real or non-real, finite or at `∞`) lies in `(0, 4)`. -/
theorem theorem5_necessity_d {Q₁ Q₂ : ℝ[X]} (hcop : IsCoprime Q₁ Q₂) (hQ₂ : Q₂ ≠ 0)
    (hnc : ∀ c : ℂ, (Q₁ ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ))
    (hreal : AllZerosReal Q₁ Q₂) :
    ∀ p : CP1, IsCriticalPoint ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) p →
      ratMapReal (Q₁ ^ 2) Q₂ p ∉ IooCP1 0 4 := by
  intro p hcrit hval
  have hpre : ratMapReal (Q₁ ^ 2) Q₂ ⁻¹' IccCP1 0 4 ⊆ RP1 :=
    (allZerosReal_iff_preimage_Icc_subset_RP1 hcop hnc).mp hreal
  have hpRP : p ∈ RP1 := hpre (IooCP1_subset_IccCP1 0 4 hval)
  have hQ₂ℂ : Q₂.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hQ₂
  obtain ⟨e_dom, e_tgt, x₀, y₀, s, U, r, φ, he_dom, he_tgt, _, _, _, hefp, hs, _, _, hr,
    _, hU_tgt, _, hsrc, htgt, _, _, hφim, hgeq⟩ :=
    exists_real_chart_normalForm_ratMapReal (hcop.pow_left (m := 2)) hQ₂ hnc hpRP
  set m := localMultiplicity
    (ratMero ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ))) p
  have hm2 : 2 ≤ m := (isCriticalPoint_iff_one_lt_localMultiplicity _ hQ₂ℂ p).mp hcrit
  obtain ⟨w_re, hw0, hw4, hfp_eq⟩ := (mem_IooCP1_iff_exists_real 0 4 _).mp hval
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t - y₀| < ε →
      (t : ℂ) ∈ e_tgt.target ∧ e_tgt.symm (t : ℂ) ∈ IooCP1 0 4 := by
    rcases he_tgt with rfl | rfl
    · have hy₀_eq : y₀ = w_re := by
        have h1 : (y₀ : ℂ) = (w_re : ℂ) := by simpa [hfp_eq] using hefp.symm
        exact Complex.ofReal_injective h1
      refine ⟨min y₀ (4 - y₀), lt_min (hy₀_eq ▸ hw0) (by linarith), fun t ht ↦ ?_⟩
      refine ⟨by simp, ?_⟩
      rw [OnePoint.affineChart_symm_apply, coe_mem_IooCP1_iff]
      have h1 : |t - y₀| < y₀ := lt_of_lt_of_le ht (min_le_left _ _)
      have h2 : |t - y₀| < 4 - y₀ := lt_of_lt_of_le ht (min_le_right _ _)
      rw [abs_lt] at h1 h2
      exact ⟨Complex.ofReal_im t, by simpa using by linarith, by simpa using by linarith⟩
    · have hy₀_eq : y₀ = w_re⁻¹ := by
        have h1 : (y₀ : ℂ) = ((w_re : ℂ))⁻¹ := by
          simpa [hfp_eq, OnePoint.invChart_coe] using hefp.symm
        rw [← Complex.ofReal_inv] at h1
        exact Complex.ofReal_injective h1
      have hy₀_gt : 1 / 4 < y₀ := by
        rw [hy₀_eq, one_div]
        exact (inv_lt_inv₀ (by linarith) hw0).mpr hw4
      refine ⟨y₀ - 1 / 4, by linarith, fun t ht ↦ ?_⟩
      have ht_gt : 1 / 4 < t := by linarith [(abs_lt.mp ht).1]
      have ht_pos : 0 < t := by linarith
      have htℂ : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
      refine ⟨by simp, ?_⟩
      rw [OnePoint.invChart_symm_of_ne_zero htℂ, ← Complex.ofReal_inv, coe_mem_IooCP1_iff]
      refine ⟨Complex.ofReal_im _, by simp [inv_pos.mpr ht_pos], ?_⟩
      simp only [Complex.ofReal_re]
      have h1 : (4 : ℝ)⁻¹ < t := by linarith
      have h2 := (inv_lt_inv₀ ht_pos (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹)).mpr h1
      simpa using h2
  obtain ⟨ε, hε_pos, hε⟩ := hex_eps
  set ρ : ℝ := min (r / 2) (min (ε / 2) (1 / 2))
  have hρ0 : 0 < ρ := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hρr : ρ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρ_pow_lt : ρ ^ m < ε := by
    have hρ1 : ρ ≤ 1 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by norm_num))
    have hρ_le_pow : ρ ^ m ≤ ρ := by
      have h1 : ρ ^ m ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ0.le hρ1 (by omega)
      simpa using h1
    have hρ_lt_ε : ρ < ε :=
      lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    exact lt_of_le_of_lt hρ_le_pow hρ_lt_ε
  obtain ⟨z, hzU, hzim, hgz⟩ :=
    exists_nonreal_realVal_of_normalForm hm2 hsrc htgt hφim hgeq 1 le_rfl (by omega) hρ0 hρr
  set t : ℝ := y₀ - s * ρ ^ m
  have ht_dist : |t - y₀| < ε := by
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have h1 : |t - y₀| = |s| * ρ ^ m := by
      simp only [t, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos (pow_pos hρ0 m)]
    rw [h1, hs_abs, one_mul]
    exact hρ_pow_lt
  have hfq_eq : ratMapReal (Q₁ ^ 2) Q₂ (e_dom.symm z) = e_tgt.symm (t : ℂ) := by
    have heval : e_tgt (ratMapReal (Q₁ ^ 2) Q₂ (e_dom.symm z)) = (t : ℂ) := by
      have h1 := eq_add_of_sub_eq' hgz
      rw [h1]
      simp only [t, pow_one]
      push_cast
      ring
    rw [← heval, e_tgt.left_inv (hU_tgt z hzU)]
  have hfq_Ioo : ratMapReal (Q₁ ^ 2) Q₂ (e_dom.symm z) ∈ IooCP1 0 4 := by
    rw [hfq_eq]
    exact (hε t ht_dist).2
  have hq_RP1 : e_dom.symm z ∈ RP1 := hpre (IooCP1_subset_IccCP1 0 4 hfq_Ioo)
  have hzc : starRingEnd ℂ z = z := by
    rcases he_dom with rfl | rfl
    · rw [OnePoint.affineChart_symm_apply, coe_mem_RP1_iff] at hq_RP1
      exact Complex.conj_eq_iff_im.mpr hq_RP1
    · by_cases hz0 : z = 0
      · subst hz0; simp
      · rw [OnePoint.invChart_symm_of_ne_zero hz0, coe_mem_RP1_iff, Complex.inv_im,
          div_eq_zero_iff, neg_eq_zero, Complex.normSq_eq_zero] at hq_RP1
        exact Complex.conj_eq_iff_im.mpr (hq_RP1.resolve_right hz0)
  exact hzim (Complex.conj_eq_iff_im.mp hzc)

/-- Reality of all zeros of `P_i` (`i ≥ 1`) implies `Q₂(x) > 0` (in particular `Q₂(x) ≥ 0`)
at every real zero `x` of `Q₁`. -/
theorem theorem5_necessity_e {Q₁ Q₂ : ℝ[X]} (hcop : IsCoprime Q₁ Q₂)
    (hnc : ∀ c : ℂ, (Q₁ ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ))
    (hreal : AllZerosReal Q₁ Q₂) :
    ∀ x : ℝ, Q₁.IsRoot x → 0 < Q₂.eval x := by
  intro x hx
  have ⟨hQ₁_ne, hQ₁_simp⟩ := theorem5_necessity_a hcop hnc hreal
  obtain ⟨_, _, U, r, e, _, _, hr, _, hsrc, htgt, _, _, heim, hQ₂ne, hgeq⟩ :=
    exists_real_local_pow_normalForm_at_Q1_root hcop hQ₁_ne hx
  have hk1 : Q₁.rootMultiplicity x = 1 := by
    rw [← rootMultiplicity_map_ofReal hQ₁_ne x]
    have hxℂ : (Q₁.map (algebraMap ℝ ℂ)).IsRoot (x : ℂ) := by
      rw [Polynomial.IsRoot.def, eval_map_ofReal, Polynomial.IsRoot.def.mp hx, Complex.ofReal_zero]
    exact (hQ₁_simp (x : ℂ) hxℂ).2
  by_contra hnotpos
  have hQ₂neg : ¬ 0 < Q₂.eval x := hnotpos
  have hgeq' : ∀ z ∈ U, ((Q₁.map (algebraMap ℝ ℂ)).eval z) ^ 2 /
      (Q₂.map (algebraMap ℝ ℂ)).eval z = ((-1 : ℝ) : ℂ) * (e z) ^ 2 := by
    intro z hz
    simpa only [hk1, mul_one, ite_eq_right (fun h ↦ (hQ₂neg h).elim)] using hgeq z hz
  set ρ : ℝ := min (r / 2) 1
  have hρ0 : 0 < ρ := lt_min (by linarith) zero_lt_one
  have hρr : ρ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρle : ρ ≤ 1 := min_le_right _ _
  obtain ⟨w, hwU, hwim, hgw⟩ :=
    exists_nonreal_realVal_of_normalForm le_rfl hsrc htgt heim hgeq' 1 le_rfl (by omega) hρ0 hρr
  have hw_gamma : w ∈ gammaQReal Q₁ Q₂ := by
    have hval : ((Q₁.map (algebraMap ℝ ℂ)).eval w) ^ 2 / (Q₂.map (algebraMap ℝ ℂ)).eval w =
        ((ρ ^ 2 : ℝ) : ℂ) := by
      rw [hgw]
      push_cast
      ring
    refine ⟨hQ₂ne w hwU, ?_, ?_, ?_⟩
    · rw [hval, Complex.ofReal_im]
    · rw [hval, Complex.ofReal_re]; positivity
    · rw [hval, Complex.ofReal_re]; nlinarith
  exact hwim ((allZerosReal_iff_gammaQReal_subset_real hcop hnc).mp hreal w hw_gamma)

/-- Reality of all zeros of `P_i` (`i ≥ 1`) forces the infinity boundary condition:
either `Q₂.natDegree ≤ 2 * Q₁.natDegree + 1`, or
`Q₂.natDegree = 2 * Q₁.natDegree + 2 ∧ 0 < Q₂.leadingCoeff`. -/
theorem theorem5_necessity_infty {Q₁ Q₂ : ℝ[X]} (hcop : IsCoprime Q₁ Q₂) (hQ₂ : Q₂ ≠ 0)
    (hnc : ∀ c : ℂ, (Q₁ ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ))
    (hreal : AllZerosReal Q₁ Q₂) :
    Q₂.natDegree ≤ 2 * Q₁.natDegree + 1 ∨
      (Q₂.natDegree = 2 * Q₁.natDegree + 2 ∧ 0 < Q₂.leadingCoeff) := by
  have hQ₁_ne : Q₁ ≠ 0 := (theorem5_necessity_a hcop hnc hreal).1
  by_cases hle : Q₂.natDegree ≤ 2 * Q₁.natDegree + 1
  · exact Or.inl hle
  · right
    have hgt : 2 * Q₁.natDegree < Q₂.natDegree := by omega
    set m := Q₂.natDegree - 2 * Q₁.natDegree
    have hm2 : 2 ≤ m := by omega
    obtain ⟨U, r, e, _, _, hr, _, hsrc, htgt, _, _, heim, hQ₂ne, hgeq⟩ :=
      exists_real_local_pow_normalForm_at_infty hQ₁_ne hQ₂ hgt
    set s : ℝ := if 0 < Q₂.leadingCoeff then 1 else -1
    have hnot_neg_or_ge3 : ¬ (3 ≤ m ∨ ¬ 0 < Q₂.leadingCoeff) := by
      intro hbad
      set kidx : ℕ := if 0 < Q₂.leadingCoeff then 2 else 1
      have hk1 : 1 ≤ kidx := by simp only [kidx]; split_ifs <;> omega
      have hkm : kidx < m := by
        simp only [kidx]
        split_ifs with hpos
        · have hm3 : 3 ≤ m := hbad.resolve_right (not_not.mpr hpos)
          omega
        · omega
      have hsign1 : (-1 : ℝ) ^ kidx * s = 1 := by
        simp only [kidx, s]
        split_ifs <;> norm_num
      set ρ : ℝ := min (r / 2) (1 / 2)
      have hρ0 : 0 < ρ := lt_min (by linarith) (by norm_num)
      have hρr : ρ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hρle : ρ ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
      let g : ℂ → ℂ := fun w ↦ (s : ℂ) * (e w) ^ m
      obtain ⟨w, hwU, hwim, hgw⟩ :=
        exists_nonreal_realVal_of_normalForm (g := g) (s := s) hm2 hsrc htgt heim
          (fun _ _ ↦ rfl) kidx hk1 hkm hρ0 hρr
      have hw0 : w ≠ 0 := fun h0 ↦ hwim (by rw [h0, Complex.zero_im])
      have hval : ((Q₁.map (algebraMap ℝ ℂ)).eval w⁻¹) ^ 2 /
          (Q₂.map (algebraMap ℝ ℂ)).eval w⁻¹ = ((ρ ^ m : ℝ) : ℂ) := by
        rw [hgeq w hwU hw0]
        change g w = _
        rw [hgw, hsign1, one_mul]
      have hw_inv_im : (w⁻¹).im ≠ 0 := by
        rw [Complex.inv_im, div_ne_zero_iff]
        exact ⟨neg_ne_zero.mpr hwim, (Complex.normSq_pos.mpr hw0).ne'⟩
      have hw_gamma : w⁻¹ ∈ gammaQReal Q₁ Q₂ := by
        refine ⟨hQ₂ne w hwU hw0, ?_, ?_, ?_⟩
        · rw [hval, Complex.ofReal_im]
        · rw [hval, Complex.ofReal_re]; positivity
        · rw [hval, Complex.ofReal_re]
          have hle1 : ρ ^ m ≤ 1 := pow_le_one₀ hρ0.le hρle
          linarith
      exact hw_inv_im ((allZerosReal_iff_gammaQReal_subset_real hcop hnc).mp hreal w⁻¹ hw_gamma)
    push Not at hnot_neg_or_ge3
    exact ⟨by omega, hnot_neg_or_ge3.2⟩

/-- Combined necessity theorem for reality of all zeros in the three-term recurrence sequence:
all five conditions (a)–(e) together with the infinity boundary condition hold. -/
theorem theorem5_necessity {Q₁ Q₂ : ℝ[X]} (hcop : IsCoprime Q₁ Q₂) (hQ₂ : Q₂ ≠ 0)
    (hnc : ∀ c : ℂ, (Q₁ ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ))
    (hreal : AllZerosReal Q₁ Q₂) :
    (Q₁ ≠ 0 ∧ ∀ z : ℂ, (Q₁.map (algebraMap ℝ ℂ)).IsRoot z →
      z.im = 0 ∧ Polynomial.rootMultiplicity z (Q₁.map (algebraMap ℝ ℂ)) = 1) ∧
    (¬ ∃ γ : Set CP1, TauCeti.IsJordanCurve γ ∧ γ ⊆ tildeGammaQ Q₁ Q₂ \ RP1) ∧
    (∀ z : ℂ, ((discriminant Q₁ Q₂).map (algebraMap ℝ ℂ)).IsRoot z → z.im = 0) ∧
    (∀ p ∈ RP1, IsCriticalPoint ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) p →
      ratMapReal (Q₁ ^ 2) Q₂ p ∉ IooCP1 0 4) ∧
    (∀ x : ℝ, Q₁.IsRoot x → 0 ≤ Q₂.eval x) ∧
    (Q₂.natDegree ≤ 2 * Q₁.natDegree + 1 ∨
      (Q₂.natDegree = 2 * Q₁.natDegree + 2 ∧ 0 < Q₂.leadingCoeff)) :=
  ⟨theorem5_necessity_a hcop hnc hreal,
   theorem5_necessity_b hcop hQ₂ hnc hreal,
   theorem5_necessity_c hcop hnc hreal,
   fun p _ hcrit ↦ theorem5_necessity_d hcop hQ₂ hnc hreal p hcrit,
   fun x hx ↦ (theorem5_necessity_e hcop hnc hreal x hx).le,
   theorem5_necessity_infty hcop hQ₂ hnc hreal⟩

end TheoremFiveNecessity

section TheoremFiveSufficiency

private theorem sq_pos_im_eq_zero {w : ℂ} (him : (w ^ 2).im = 0) (hre : 0 < (w ^ 2).re) :
    w.im = 0 := by
  have him' : 2 * w.re * w.im = 0 := by
    rw [sq, Complex.mul_im] at him
    linarith
  rcases mul_eq_zero.mp him' with h2re | hwim
  · have hre0 : w.re = 0 := (mul_eq_zero.mp h2re).resolve_left two_ne_zero
    rw [sq, Complex.mul_re, hre0, zero_mul, zero_sub] at hre
    nlinarith
  · exact hwim

/-- Sharp repaired necessary and sufficient criterion for reality of all zeros of the three-term
recurrence sequence $\{P_i\}_{i \ge 1}$ when `Q₁, Q₂` are coprime real polynomials with `Q₂ ≠ 0`
and `Q₁^2 / Q₂` non-constant: conditions (a)–(e) together with the infinity boundary condition. -/
theorem theorem5_repaired_iff {Q₁ Q₂ : ℝ[X]} (hcop : IsCoprime Q₁ Q₂) (hQ₂ : Q₂ ≠ 0)
    (hnc : ∀ c : ℂ, (Q₁ ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ)) :
    AllZerosReal Q₁ Q₂ ↔
      (Q₁ ≠ 0 ∧ ∀ z : ℂ, (Q₁.map (algebraMap ℝ ℂ)).IsRoot z →
        z.im = 0 ∧ Polynomial.rootMultiplicity z (Q₁.map (algebraMap ℝ ℂ)) = 1) ∧
      (¬ ∃ γ : Set CP1, TauCeti.IsJordanCurve γ ∧ γ ⊆ tildeGammaQ Q₁ Q₂ \ RP1) ∧
      (∀ z : ℂ, ((discriminant Q₁ Q₂).map (algebraMap ℝ ℂ)).IsRoot z → z.im = 0) ∧
      (∀ p ∈ RP1, IsCriticalPoint ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) p →
        ratMapReal (Q₁ ^ 2) Q₂ p ∉ IooCP1 0 4) ∧
      (∀ x : ℝ, Q₁.IsRoot x → 0 ≤ Q₂.eval x) ∧
      (Q₂.natDegree ≤ 2 * Q₁.natDegree + 1 ∨
        (Q₂.natDegree = 2 * Q₁.natDegree + 2 ∧ 0 < Q₂.leadingCoeff)) := by
  refine ⟨theorem5_necessity hcop hQ₂ hnc, ?_⟩
  rintro ⟨⟨hQ₁_ne, ha⟩, _, hc, hd, he, hinfty⟩
  rw [allZerosReal_iff_gammaQReal_subset_real hcop hnc]
  intro z₀ hz₀
  by_contra hzim
  have hQ₂ℂ : Q₂.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hQ₂
  have hcopℂ : IsCoprime ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) :=
    (hcop.pow_left (m := 2)).map (Polynomial.mapRingHom (algebraMap ℝ ℂ))
  let f := ratMero ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ))
  have hf_eq : ∀ p, ratMapReal (Q₁ ^ 2) Q₂ p = f p := fun p ↦ by
    rw [ratMapReal_def, ratMap_eq_ratMero _ hQ₂ℂ]
  have hex_HPlus : ∃ p₀ ∈ HPlus, ratMapReal (Q₁ ^ 2) Q₂ p₀ ∈ IooCP1 0 4 := by
    have hz_in : ∃ z₁ : ℂ, 0 < z₁.im ∧ z₁ ∈ gammaQReal Q₁ Q₂ := by
      rcases lt_or_gt_of_ne hzim with hlt | hgt
      · refine ⟨starRingEnd ℂ z₀, by simpa using hlt, ?_⟩
        rw [mem_gammaQReal_iff_ratMapReal_mem_IccCP1 hcop]
        have hmem := (mem_gammaQReal_iff_ratMapReal_mem_IccCP1 hcop z₀).mp hz₀
        rw [← conjCP1_coe, ratMapReal_conjCP1]
        rwa [(mem_RP1_iff_conjCP1_eq _).mp (IccCP1_subset_RP1 0 4 hmem)]
      · exact ⟨z₀, hgt, hz₀⟩
    obtain ⟨z₁, hz₁_pos, hz₁_g⟩ := hz_in
    refine ⟨(z₁ : CP1), (coe_mem_HPlus_iff z₁).mpr hz₁_pos, ?_⟩
    have hIcc := (mem_gammaQReal_iff_ratMapReal_mem_IccCP1 hcop z₁).mp hz₁_g
    obtain ⟨t, ht0, ht4, hfw⟩ := (mem_IccCP1_iff_exists_real 0 4 _).mp hIcc
    rw [hfw, coe_mem_IooCP1_iff]
    refine ⟨Complex.ofReal_im t, ?_, ?_⟩
    · simp only [Complex.ofReal_re]
      refine lt_of_le_of_ne ht0 fun h0 ↦ ?_
      have hQ₁_zero : ((Q₁.map (algebraMap ℝ ℂ)).eval z₁) ^ 2 /
          (Q₂.map (algebraMap ℝ ℂ)).eval z₁ = 0 := by
        have h1 : ratMapReal (Q₁ ^ 2) Q₂ (z₁ : CP1) = ((0 : ℂ) : CP1) := by
          rw [hfw, ← h0, Complex.ofReal_zero]
        rw [ratMapReal_def, ratMap_coe_of_eval_ne_zero _ _ hz₁_g.1, OnePoint.coe_eq_coe,
          Polynomial.map_pow, Polynomial.eval_pow] at h1
        exact h1
      have hQ₁r : (Q₁.map (algebraMap ℝ ℂ)).IsRoot z₁ :=
        sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hQ₁_zero).resolve_right hz₁_g.1)
      linarith [(ha z₁ hQ₁r).1]
    · simp only [Complex.ofReal_re]
      refine lt_of_le_of_ne ht4 fun h4 ↦ ?_
      have hQ₁_four : ((Q₁.map (algebraMap ℝ ℂ)).eval z₁) ^ 2 /
          (Q₂.map (algebraMap ℝ ℂ)).eval z₁ = 4 := by
        have h1 : ratMapReal (Q₁ ^ 2) Q₂ (z₁ : CP1) = ((4 : ℂ) : CP1) := by
          rw [hfw, h4]; norm_num
        rw [ratMapReal_def, ratMap_coe_of_eval_ne_zero _ _ hz₁_g.1, OnePoint.coe_eq_coe,
          Polynomial.map_pow, Polynomial.eval_pow] at h1
        exact h1
      have hDr : ((discriminant Q₁ Q₂).map (algebraMap ℝ ℂ)).IsRoot z₁ := by
        rw [discriminant_def, Polynomial.IsRoot.def, Polynomial.map_sub, Polynomial.map_pow,
          Polynomial.map_mul, Polynomial.map_C, map_ofNat, eval_sub, eval_pow, eval_mul, eval_C]
        have hmul := (div_eq_iff hz₁_g.1).mp hQ₁_four
        linear_combination hmul
      linarith [hc z₁ hDr]
  obtain ⟨p₀, hp₀H, hp₀Ioo⟩ := hex_HPlus
  let S : Set CP1 := HPlus ∩ ratMapReal (Q₁ ^ 2) Q₂ ⁻¹' IooCP1 0 4
  let K : Set CP1 := connectedComponentIn S p₀
  have hp₀S : p₀ ∈ S := ⟨hp₀H, hp₀Ioo⟩
  have hK_conn : IsConnected K := isConnected_connectedComponentIn_iff.mpr hp₀S
  have hK_sub_S : K ⊆ S := connectedComponentIn_subset S p₀
  have hclK_comp : IsCompact (closure K) := isClosed_closure.isCompact
  have hclK_ne : (closure K).Nonempty := ⟨p₀, subset_closure (mem_connectedComponentIn hp₀S)⟩
  have hclK_Icc : ∀ p ∈ closure K, ratMapReal (Q₁ ^ 2) Q₂ p ∈ IccCP1 0 4 := by
    have hclosed : IsClosed (ratMapReal (Q₁ ^ 2) Q₂ ⁻¹' IccCP1 0 4) := by
      have heq : ratMapReal (Q₁ ^ 2) Q₂ ⁻¹' IccCP1 0 4 = f ⁻¹' IccCP1 0 4 := by
        ext p; simp [hf_eq]
      rw [heq]
      exact (isClosed_IccCP1 0 4).preimage f.continuous
    exact closure_minimal
      (hK_sub_S.trans (Set.inter_subset_right.trans (Set.preimage_mono (IooCP1_subset_IccCP1 0 4))))
      hclosed
  have hclK_sub_H : closure K ⊆ HPlus ∪ RP1 :=
    closure_HPlus_eq ▸ closure_mono (hK_sub_S.trans Set.inter_subset_left)
  let u : CP1 → ℝ := fun p ↦ (OnePoint.affineChart (f p)).re
  have hu_cont : ContinuousOn u (closure K) := by
    refine Complex.continuous_re.comp_continuousOn ?_
    refine OnePoint.affineChart.continuousOn.comp f.continuous.continuousOn ?_
    intro p hp
    have hIcc := hclK_Icc p hp
    rw [hf_eq] at hIcc
    simp only [OnePoint.affineChart_source, Set.mem_compl_iff, Set.mem_singleton_iff]
    intro hinf
    exact infty_notMem_IccCP1 0 4 (hinf ▸ hIcc)
  obtain ⟨p_min, hp_min_cl, hp_min_le⟩ := hclK_comp.exists_isMinOn hclK_ne hu_cont
  have hfp_min_Icc : ratMapReal (Q₁ ^ 2) Q₂ p_min ∈ IccCP1 0 4 := hclK_Icc p_min hp_min_cl
  obtain ⟨y_min, hymin_ge, _, hfp_min_eq⟩ := (mem_IccCP1_iff_exists_real 0 4 _).mp hfp_min_Icc
  have hu_pmin : u p_min = y_min := by
    simp only [u, ← hf_eq, hfp_min_eq, OnePoint.affineChart_coe, Complex.ofReal_re]
  have hymin_lt4 : y_min < 4 := by
    obtain ⟨w₀, _, hw0_lt4, hfw₀⟩ := (mem_IooCP1_iff_exists_real 0 4 _).mp hp₀Ioo
    have hu_p0 : u p₀ = w₀ := by
      simp only [u, ← hf_eq, hfw₀, OnePoint.affineChart_coe, Complex.ofReal_re]
    have hle : u p_min ≤ u p₀ := hp_min_le (subset_closure (mem_connectedComponentIn hp₀S))
    linarith
  rcases hclK_sub_H hp_min_cl with hp_min_H | hp_min_RP
  · -- Case 1: `p_min ∈ HPlus`, contradicting minimality via local `m`-th power normal form.
    have hp_ne_inf : p_min ≠ ∞ := fun h ↦ infty_notMem_HPlus (h ▸ hp_min_H)
    obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hp_ne_inf
    have hw_im : (0 : ℝ) < w.im := (coe_mem_HPlus_iff w).mp hp_min_H
    have hQ₂w : (Q₂.map (algebraMap ℝ ℂ)).eval w ≠ 0 := by
      intro h0
      have hinf := ratMap_coe_of_isCoprime_of_eval_eq_zero hcopℂ h0
      rw [← ratMapReal_def] at hinf
      exact OnePoint.coe_ne_infty _ (hfp_min_eq.symm.trans hinf)
    have hfw_val : ((Q₁.map (algebraMap ℝ ℂ)).eval w) ^ 2 / (Q₂.map (algebraMap ℝ ℂ)).eval w =
        (y_min : ℂ) := by
      have h1 : ratMapReal (Q₁ ^ 2) Q₂ (w : CP1) = ((y_min : ℂ) : CP1) := hfp_min_eq
      rw [ratMapReal_def, ratMap_coe_of_eval_ne_zero _ _ hQ₂w, OnePoint.coe_eq_coe,
        Polynomial.map_pow, Polynomial.eval_pow] at h1
      exact h1
    have hymin_pos : 0 < y_min := by
      refine lt_of_le_of_ne hymin_ge fun h0 ↦ ?_
      rw [← h0, Complex.ofReal_zero] at hfw_val
      have hQ₁r : (Q₁.map (algebraMap ℝ ℂ)).IsRoot w :=
        sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hfw_val).resolve_right hQ₂w)
      linarith [(ha w hQ₁r).1]
    let g : ℂ → ℂ := fun z ↦
      ((Q₁.map (algebraMap ℝ ℂ)).eval z) ^ 2 / (Q₂.map (algebraMap ℝ ℂ)).eval z - (y_min : ℂ)
    have hg_ana : AnalyticAt ℂ g w :=
      (((analyticAt_eval_poly (Q₁.map (algebraMap ℝ ℂ)) w).pow 2).div
        (analyticAt_eval_poly (Q₂.map (algebraMap ℝ ℂ)) w) hQ₂w).sub analyticAt_const
    have hg0 : g w = 0 := by simp only [g, hfw_val, sub_self]
    have hg_nc : ¬ EventuallyConst g (𝓝 w) := by
      intro hc
      obtain ⟨c, hceq⟩ := eventuallyConst_iff_exists_eventuallyEq.mp hc
      have hc0 : c = 0 := (hceq.self_of_nhds).symm.trans hg0
      let R : ℂ[X] := (Q₁ ^ 2).map (algebraMap ℝ ℂ) - C (y_min : ℂ) * Q₂.map (algebraMap ℝ ℂ)
      have hR_ne : R ≠ 0 := fun h0 ↦ hnc (y_min : ℂ) (sub_eq_zero.mp h0)
      have hopenQ₂ : IsOpen {z : ℂ | (Q₂.map (algebraMap ℝ ℂ)).eval z ≠ 0} :=
        (continuous_iff_continuousAt.mpr fun z ↦
          (analyticAt_eval_poly (Q₂.map (algebraMap ℝ ℂ)) z).continuousAt).isOpen_preimage _
          isOpen_compl_singleton
      have hR_ev : ∀ᶠ z in 𝓝 w, R.eval z = 0 := by
        filter_upwards [hceq, hopenQ₂.mem_nhds hQ₂w] with z hz hQz
        have hz' : ((Q₁.map (algebraMap ℝ ℂ)).eval z) ^ 2 /
            (Q₂.map (algebraMap ℝ ℂ)).eval z = (y_min : ℂ) := sub_eq_zero.mp (hz.trans hc0)
        simp only [R, Polynomial.map_pow, eval_sub, eval_pow, eval_mul, eval_C]
        have hmul := (div_eq_iff hQz).mp hz'
        linear_combination hmul
      have hR_ana : AnalyticOnNhd ℂ (fun z ↦ R.eval z) Set.univ := fun z _ ↦
        analyticAt_eval_poly R z
      have hzero_all : ∀ z : ℂ, R.eval z = 0 := fun z ↦
        hR_ana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
          (Set.mem_univ w) hR_ev (Set.mem_univ z)
      exact hR_ne (Polynomial.eq_zero_of_infinite_isRoot R (by
        simpa [Polynomial.IsRoot, hzero_all] using Set.infinite_univ))
    obtain ⟨U, r, e, hUo, hwU, hr, hsrc, htgt, hew, hgeq⟩ :=
      exists_local_pow_normalForm hg_ana hg0 hg_nc
    set m := analyticOrderNatAt g w
    have hm_pos : 1 ≤ m := by
      have hne_top : analyticOrderAt g w ≠ ⊤ := fun htop ↦
        hg_nc (eventuallyConst_iff_exists_eventuallyEq.mpr ⟨0, analyticOrderAt_eq_top.mp htop⟩)
      have hord : analyticOrderAt g w = m := by
        simp only [m, analyticOrderNatAt]
        exact (ENat.natCast_toNat hne_top).symm
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, Nat.cast_zero] at hord
      exact (hg_ana.analyticOrderAt_eq_zero.mp hord) hg0
    have hopen_good : IsOpen (U ∩ {z : ℂ | 0 < z.im} ∩
        {z : ℂ | (Q₂.map (algebraMap ℝ ℂ)).eval z ≠ 0}) :=
      (hUo.inter (isOpen_lt continuous_const Complex.continuous_im)).inter
        ((continuous_iff_continuousAt.mpr fun z ↦
          (analyticAt_eval_poly (Q₂.map (algebraMap ℝ ℂ)) z).continuousAt).isOpen_preimage _
          isOpen_compl_singleton)
    have hw_good : w ∈ U ∩ {z : ℂ | 0 < z.im} ∩
        {z : ℂ | (Q₂.map (algebraMap ℝ ℂ)).eval z ≠ 0} := ⟨⟨hwU, hw_im⟩, hQ₂w⟩
    have htgt_nhds : e '' (U ∩ {z : ℂ | 0 < z.im} ∩
        {z : ℂ | (Q₂.map (algebraMap ℝ ℂ)).eval z ≠ 0}) ∈ 𝓝 (0 : ℂ) := by
      have h1 := e.image_mem_nhds (hsrc ▸ hwU) (hopen_good.mem_nhds hw_good)
      rwa [hew] at h1
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp htgt_nhds
    set δ : ℝ := min y_min (4 - y_min)
    have hδ_pos : 0 < δ := lt_min hymin_pos (by linarith)
    set r' : ℝ := min r (min r₁ (min (δ / 2) (1 / 2)))
    have hr'_pos : 0 < r' := lt_min hr (lt_min hr₁ (lt_min (by linarith) (by norm_num)))
    have hr'_le_r : r' ≤ r := min_le_left _ _
    have hr'_le_r₁ : r' ≤ r₁ := le_trans (min_le_right _ _) (min_le_left _ _)
    have hr'_pow_lt : r' ^ m < δ := by
      have hr'1 : r' ≤ 1 :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (by norm_num)))
      have hr'_δ : r' < δ :=
        lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt (min_le_right _ _)
          (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
      exact lt_of_le_of_lt (by simpa using pow_le_pow_of_le_one hr'_pos.le hr'1 hm_pos) hr'_δ
    let A : Set ℂ := {v : ℂ | v ∈ Metric.ball (0 : ℂ) r' ∧ (v ^ m).im = 0}
    have hA_conn : IsPreconnected A := by
      let seg : ℂ → Set ℂ := fun v ↦ (fun t : ℝ ↦ (t : ℂ) * v) '' Set.Icc (0 : ℝ) 1
      have hA_eq : A = ⋃ v ∈ A, seg v := by
        ext v
        simp only [Set.mem_iUnion, seg, Set.mem_image, Set.mem_Icc]
        constructor
        · intro hv
          exact ⟨v, hv, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩
        · rintro ⟨w, hw, t, ⟨ht0, ht1⟩, rfl⟩
          simp only [A, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right] at hw ⊢
          refine ⟨?_, ?_⟩
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
            nlinarith [norm_nonneg w]
          · rw [mul_pow, ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, hw.2, mul_zero, zero_mul, add_zero]
      rw [hA_eq, Set.biUnion_eq_iUnion]
      refine isPreconnected_iUnion (s := fun v : A ↦ seg v.1)
        ⟨(0 : ℂ), Set.mem_iInter.mpr fun v ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩⟩
        fun v ↦ isPreconnected_Icc.image _
          (Complex.continuous_ofReal.mul continuous_const).continuousOn
    let Star : Set CP1 := ((↑) : ℂ → CP1) '' (e.symm '' A)
    have hStar_conn : IsPreconnected Star := by
      have hA_sub_tgt : A ⊆ e.target := fun v hv ↦ htgt ▸ Metric.ball_subset_ball hr'_le_r hv.1
      have hcont : ContinuousOn (fun v : ℂ ↦ (e.symm v : CP1)) A :=
        OnePoint.continuous_coe.comp_continuousOn (e.continuousOn_symm.mono hA_sub_tgt)
      simpa only [Star, Set.image_image] using hA_conn.image _ hcont
    have hStar_sub_S : Star ⊆ S := by
      rintro p ⟨z, ⟨v, hvA, rfl⟩, rfl⟩
      have hv_ball1 : v ∈ Metric.ball 0 r₁ := Metric.ball_subset_ball hr'_le_r₁ hvA.1
      obtain ⟨z', ⟨⟨hz'U, hz'im⟩, hz'Q₂⟩, hz'e⟩ := hr₁_sub hv_ball1
      have hsymm_eq : e.symm v = z' := by
        rw [← hz'e, e.left_inv (hsrc ▸ hz'U)]
      rw [hsymm_eq]
      refine ⟨(coe_mem_HPlus_iff z').mpr hz'im, ?_⟩
      rw [Set.mem_preimage, ratMapReal_def, ratMap_coe_of_eval_ne_zero _ _ hz'Q₂,
        coe_mem_IooCP1_iff, Polynomial.map_pow, Polynomial.eval_pow]
      have hval : ((Q₁.map (algebraMap ℝ ℂ)).eval z') ^ 2 / (Q₂.map (algebraMap ℝ ℂ)).eval z' =
          (y_min : ℂ) + v ^ m := by
        have h1 := hgeq z' hz'U
        rw [hz'e] at h1
        exact eq_add_of_sub_eq' h1
      rw [hval, Complex.add_im, Complex.ofReal_im, zero_add, Complex.add_re, Complex.ofReal_re]
      have hnorm_lt : |(v ^ m).re| < δ := by
        have h1 : |(v ^ m).re| ≤ ‖v ^ m‖ := Complex.abs_re_le_norm _
        have h2 : ‖v ^ m‖ < r' ^ m := by
          rw [norm_pow]
          have hvlt : ‖v‖ < r' := by simpa [Metric.mem_ball, dist_zero_right] using hvA.1
          exact pow_lt_pow_left₀ hvlt (norm_nonneg v) (by omega)
        linarith [hr'_pow_lt]
      have hδ1 : δ ≤ y_min := min_le_left _ _
      have hδ2 : δ ≤ 4 - y_min := min_le_right _ _
      have habs := abs_lt.mp hnorm_lt
      exact ⟨hvA.2, by linarith, by linarith⟩
    let V : Set CP1 := ((↑) : ℂ → CP1) '' (e.symm '' Metric.ball (0 : ℂ) r')
    have hV_open : IsOpen V := by
      have hsub_tgt : Metric.ball (0 : ℂ) r' ⊆ e.target :=
        htgt ▸ Metric.ball_subset_ball hr'_le_r
      have hopen_pre : IsOpen (e.symm '' Metric.ball (0 : ℂ) r') :=
        e.isOpen_image_symm_of_subset_target Metric.isOpen_ball hsub_tgt
      exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hopen_pre
    have hw_V : (w : CP1) ∈ V :=
      ⟨w, ⟨0, Metric.mem_ball_self hr'_pos, by rw [← hew, e.left_inv (hsrc ▸ hwU)]⟩, rfl⟩
    obtain ⟨q, hqV, hqK⟩ := (mem_closure_iff.mp hp_min_cl) V hV_open hw_V
    have hq_Star : q ∈ Star := by
      obtain ⟨z, ⟨v, hv_ball, rfl⟩, rfl⟩ := hqV
      have hq_Ioo : ratMapReal (Q₁ ^ 2) Q₂ (e.symm v : CP1) ∈ IooCP1 0 4 := (hK_sub_S hqK).2
      have hv_ball1 : v ∈ Metric.ball 0 r₁ := Metric.ball_subset_ball hr'_le_r₁ hv_ball
      obtain ⟨z', ⟨⟨hz'U, _⟩, hz'Q₂⟩, hz'e⟩ := hr₁_sub hv_ball1
      have hsymm_eq : e.symm v = z' := by rw [← hz'e, e.left_inv (hsrc ▸ hz'U)]
      rw [hsymm_eq, ratMapReal_def, ratMap_coe_of_eval_ne_zero _ _ hz'Q₂, coe_mem_IooCP1_iff,
        Polynomial.map_pow, Polynomial.eval_pow] at hq_Ioo
      have hvm_im : (v ^ m).im = 0 := by
        have h1 := hgeq z' hz'U
        rw [hz'e] at h1
        rw [← h1]
        simp only [g, Complex.sub_im, Complex.ofReal_im, sub_zero]
        exact hq_Ioo.1
      exact ⟨e.symm v, ⟨v, ⟨hv_ball, hvm_im⟩, rfl⟩, rfl⟩
    have hStar_sub_K : Star ⊆ K := by
      have hunion : IsPreconnected (K ∪ Star) := hK_conn.isPreconnected.union' ⟨q, hqK, hq_Star⟩
        hStar_conn
      exact Set.subset_union_right.trans
        (hunion.subset_connectedComponentIn (Or.inl (mem_connectedComponentIn hp₀S))
          (Set.union_subset hK_sub_S hStar_sub_S))
    let v₁ : ℂ := ((r' / 2 : ℝ) : ℂ) * Complex.exp ((Real.pi / (m : ℝ) : ℝ) * Complex.I)
    have hv₁_ball : v₁ ∈ Metric.ball (0 : ℂ) r' := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < r' / 2), Complex.norm_exp_ofReal_mul_I, mul_one]
      linarith
    have hv₁_pow : v₁ ^ m = (-(((r' / 2) ^ m : ℝ) : ℂ)) := by
      simp only [v₁, mul_pow, ← Complex.exp_nat_mul]
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : (m : ℂ) * (((Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I) =
          Real.pi * Complex.I := by
        push_cast
        field_simp [hm0]
      rw [harg, Complex.exp_pi_mul_I]
      push_cast
      ring
    have hv₁_A : v₁ ∈ A := ⟨hv₁_ball, by rw [hv₁_pow, Complex.neg_im, Complex.ofReal_im, neg_zero]⟩
    let q₁ : CP1 := (e.symm v₁ : CP1)
    have hq₁_K : q₁ ∈ K := hStar_sub_K ⟨e.symm v₁, ⟨v₁, hv₁_A, rfl⟩, rfl⟩
    have hu_q₁ : u q₁ = y_min - (r' / 2) ^ m := by
      have hv₁_ball1 : v₁ ∈ Metric.ball 0 r₁ := Metric.ball_subset_ball hr'_le_r₁ hv₁_ball
      obtain ⟨z', ⟨⟨hz'U, _⟩, hz'Q₂⟩, hz'e⟩ := hr₁_sub hv₁_ball1
      have hsymm_eq : e.symm v₁ = z' := by rw [← hz'e, e.left_inv (hsrc ▸ hz'U)]
      have hfq₁ : f q₁ = (((y_min - (r' / 2) ^ m : ℝ) : ℂ) : CP1) := by
        simp only [q₁, hsymm_eq, ← hf_eq, ratMapReal_def, ratMap_coe_of_eval_ne_zero _ _ hz'Q₂,
          Polynomial.map_pow, Polynomial.eval_pow]
        congr 1
        have h1 := eq_add_of_sub_eq' (hgeq z' hz'U)
        rw [hz'e, hv₁_pow] at h1
        rw [h1]
        push_cast
        ring
      simp only [u, hfq₁, OnePoint.affineChart_coe, Complex.ofReal_re]
    have hle_min : u (w : CP1) ≤ u q₁ := hp_min_le (subset_closure hq₁_K)
    rw [hu_pmin, hu_q₁] at hle_min
    have hpos_pow : 0 < (r' / 2) ^ m := pow_pos (by linarith) m
    linarith
  · -- Case 2: `p_min ∈ RP1`. Then `p_min` is a real critical point of `f` with `f p_min = 0`.
    have hp_min_crit :
        IsCriticalPoint ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) p_min := by
      have hK_sub_diff : K ⊆ tildeGammaQ Q₁ Q₂ \ RP1 := fun q hq ↦
        ⟨(mem_tildeGammaQ_iff Q₁ Q₂ q).mpr
          (IccCP1_subset_RP1 0 4 (IooCP1_subset_IccCP1 0 4 (hK_sub_S hq).2)),
          fun hqRP ↦ by
            have hqH : q ∈ HPlus := (hK_sub_S hq).1
            have : q ∈ RP1ᶜ := HPlus_union_HMinus_eq_compl_RP1 ▸ Or.inl hqH
            exact this hqRP⟩
      have hmem : p_min ∈ closure (tildeGammaQ Q₁ Q₂ \ RP1) ∩ RP1 :=
        ⟨closure_mono hK_sub_diff hp_min_cl, hp_min_RP⟩
      rw [closure_tildeGammaQ_diff_RP1_inter_RP1_eq hcop hQ₂ hnc] at hmem
      exact hmem.2
    have hymin_zero : y_min = 0 := by
      by_contra hne0
      have hymin_pos : 0 < y_min := lt_of_le_of_ne hymin_ge (Ne.symm hne0)
      have hIoo : ratMapReal (Q₁ ^ 2) Q₂ p_min ∈ IooCP1 0 4 := by
        rw [hfp_min_eq, coe_mem_IooCP1_iff]
        exact ⟨Complex.ofReal_im _, by simpa using hymin_pos, by simpa using hymin_lt4⟩
      exact hd p_min hp_min_RP hp_min_crit hIoo
    have hfp_zero : ratMapReal (Q₁ ^ 2) Q₂ p_min = ((0 : ℂ) : CP1) := by
      rw [hfp_min_eq, hymin_zero, Complex.ofReal_zero]
    rcases (mem_RP1_iff p_min).mp hp_min_RP with rfl | ⟨x₀, rfl⟩
    · -- Subcase 2b: `p_min = ∞`.
      have hPdeg : ((Q₁ ^ 2).map (algebraMap ℝ ℂ)).natDegree = 2 * Q₁.natDegree := by
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
          Polynomial.natDegree_pow]
      have hQdeg : (Q₂.map (algebraMap ℝ ℂ)).natDegree = Q₂.natDegree :=
        Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective Q₂
      have hPne : (Q₁ ^ 2).map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero (pow_ne_zero 2 hQ₁_ne)
      have hdeg_lt : 2 * Q₁.natDegree < Q₂.natDegree := by
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · have hinf := ratMap_infty_of_natDegree_le hQ₂ℂ (by omega :
              ((Q₁ ^ 2).map (algebraMap ℝ ℂ)).natDegree ≤ (Q₂.map (algebraMap ℝ ℂ)).natDegree)
          rw [ite_eq_left (by omega)] at hinf
          rw [ratMapReal_def, hinf, OnePoint.coe_eq_coe, div_eq_zero_iff] at hfp_zero
          rcases hfp_zero with h1 | h2
          · exact Polynomial.leadingCoeff_ne_zero.mpr hPne h1
          · exact Polynomial.leadingCoeff_ne_zero.mpr hQ₂ℂ h2
        · have hinf := ratMap_infty_of_natDegree_lt hQ₂ℂ (by omega :
              (Q₂.map (algebraMap ℝ ℂ)).natDegree < ((Q₁ ^ 2).map (algebraMap ℝ ℂ)).natDegree)
          rw [ratMapReal_def, hinf] at hfp_zero
          exact OnePoint.coe_ne_infty _ hfp_zero.symm
      have hloc_inf : localMultiplicity f ∞ = Q₂.natDegree - 2 * Q₁.natDegree := by
        have h := localMultiplicity_ratMero_infty_of_natDegree_lt hPne hQ₂ℂ
          (by omega : ((Q₁ ^ 2).map (algebraMap ℝ ℂ)).natDegree <
            (Q₂.map (algebraMap ℝ ℂ)).natDegree)
        simpa only [f, hPdeg, hQdeg] using h
      have hloc2 : 2 ≤ Q₂.natDegree - 2 * Q₁.natDegree := by
        rw [← hloc_inf]
        exact (isCriticalPoint_iff_one_lt_localMultiplicity _ hQ₂ℂ ∞).mp hp_min_crit
      have hinf_case : Q₂.natDegree = 2 * Q₁.natDegree + 2 ∧ 0 < Q₂.leadingCoeff :=
        hinfty.resolve_left (by omega)
      obtain ⟨U, r, e, hUo, h0U, _, _, _, _, _, _, heim, _, hgeq⟩ :=
        exists_real_local_pow_normalForm_at_infty hQ₁_ne hQ₂ hdeg_lt
      have hm2 : Q₂.natDegree - 2 * Q₁.natDegree = 2 := by omega
      let V : Set CP1 := OnePoint.invChart.symm '' U
      have hV_open : IsOpen V :=
        OnePoint.invChart.isOpen_image_symm_of_subset_target hUo (by simp)
      have hinf_V : (∞ : CP1) ∈ V := ⟨0, h0U, OnePoint.invChart_symm_zero⟩
      obtain ⟨q, hqV, hqK⟩ := (mem_closure_iff.mp hp_min_cl) V hV_open hinf_V
      obtain ⟨w, hwU, rfl⟩ := hqV
      have hw0 : w ≠ 0 := by
        intro h0
        subst h0
        rw [OnePoint.invChart_symm_zero] at hqK
        exact infty_notMem_HPlus (hK_sub_S hqK).1
      have hwinv_pos : 0 < (w⁻¹).im := by
        have hH := (hK_sub_S hqK).1
        rw [OnePoint.invChart_symm_of_ne_zero hw0, coe_mem_HPlus_iff] at hH
        exact hH
      have hwim_ne : w.im ≠ 0 := by
        intro h0
        rw [Complex.inv_im, h0, neg_zero, zero_div] at hwinv_pos
        exact lt_irrefl 0 hwinv_pos
      have hq_Ioo := (hK_sub_S hqK).2
      rw [Set.mem_preimage, OnePoint.invChart_symm_of_ne_zero hw0] at hq_Ioo
      have hQ₂winv : (Q₂.map (algebraMap ℝ ℂ)).eval w⁻¹ ≠ 0 := by
        intro h0
        rw [ratMapReal_def, ratMap_coe_of_isCoprime_of_eval_eq_zero hcopℂ h0] at hq_Ioo
        exact infty_notMem_IooCP1 0 4 hq_Ioo
      rw [ratMapReal_def, ratMap_coe_of_eval_ne_zero _ _ hQ₂winv, coe_mem_IooCP1_iff,
        Polynomial.map_pow, Polynomial.eval_pow, hgeq w hwU hw0, hm2,
        ite_eq_left hinf_case.2, Complex.ofReal_one, one_mul] at hq_Ioo
      exact hwim_ne ((heim w hwU).mp (sq_pos_im_eq_zero hq_Ioo.1 hq_Ioo.2.1))
    · -- Subcase 2a: `p_min = (x₀ : CP1)` is finite.
      have hQ₂x₀ : (Q₂.map (algebraMap ℝ ℂ)).eval (x₀ : ℂ) ≠ 0 := by
        intro h0
        rw [ratMapReal_def, ratMap_coe_of_isCoprime_of_eval_eq_zero hcopℂ h0] at hfp_zero
        exact OnePoint.coe_ne_infty _ hfp_zero.symm
      have hx₀_root : Q₁.IsRoot x₀ := by
        rw [ratMapReal_def, ratMap_coe_of_eval_ne_zero _ _ hQ₂x₀, OnePoint.coe_eq_coe,
          Polynomial.map_pow, Polynomial.eval_pow, div_eq_zero_iff, sq_eq_zero_iff] at hfp_zero
        have h1 := hfp_zero.resolve_right hQ₂x₀
        rw [eval_map_ofReal, Complex.ofReal_eq_zero] at h1
        exact h1
      obtain ⟨_, hQ₂x₀ℝ, U, r, e, hUo, hx₀U, _, _, _, _, _, _, heim, hQ₂ne, hgeq⟩ :=
        exists_real_local_pow_normalForm_at_Q1_root hcop hQ₁_ne hx₀_root
      have hk1 : Q₁.rootMultiplicity x₀ = 1 := by
        rw [← rootMultiplicity_map_ofReal hQ₁_ne x₀]
        have hx₀ℂ : (Q₁.map (algebraMap ℝ ℂ)).IsRoot (x₀ : ℂ) := by
          rw [Polynomial.IsRoot.def, eval_map_ofReal, Polynomial.IsRoot.def.mp hx₀_root,
            Complex.ofReal_zero]
        exact (ha (x₀ : ℂ) hx₀ℂ).2
      have hQ₂_pos : 0 < Q₂.eval x₀ := lt_of_le_of_ne (he x₀ hx₀_root) (Ne.symm hQ₂x₀ℝ)
      let V : Set CP1 := ((↑) : ℂ → CP1) '' U
      have hV_open : IsOpen V := OnePoint.isOpenEmbedding_coe.isOpenMap _ hUo
      obtain ⟨q, ⟨z, hzU, rfl⟩, hqK⟩ :=
        (mem_closure_iff.mp hp_min_cl) V hV_open ⟨(x₀ : ℂ), hx₀U, rfl⟩
      have hzim_pos : 0 < z.im := (coe_mem_HPlus_iff z).mp (hK_sub_S hqK).1
      have hq_Ioo := (hK_sub_S hqK).2
      rw [Set.mem_preimage, ratMapReal_def, ratMap_coe_of_eval_ne_zero _ _ (hQ₂ne z hzU),
        coe_mem_IooCP1_iff, Polynomial.map_pow, Polynomial.eval_pow, hgeq z hzU, hk1, mul_one,
        ite_eq_left hQ₂_pos, Complex.ofReal_one, one_mul] at hq_Ioo
      have hzim0 : z.im = 0 := (heim z hzU).mp (sq_pos_im_eq_zero hq_Ioo.1 hq_Ioo.2.1)
      linarith

/-- Degree-balanced five-condition criterion: whenever `Q₂.natDegree ≤ 2 * Q₁.natDegree + 1`,
the five conditions (a)–(e) are necessary and sufficient for reality of all zeros of the
three-term recurrence sequence $\{P_i\}_{i \ge 1}$. -/
theorem theorem5_iff_of_natDegree_le {Q₁ Q₂ : ℝ[X]} (hcop : IsCoprime Q₁ Q₂) (hQ₂ : Q₂ ≠ 0)
    (hnc : ∀ c : ℂ, (Q₁ ^ 2).map (algebraMap ℝ ℂ) ≠ C c * Q₂.map (algebraMap ℝ ℂ))
    (hdeg : Q₂.natDegree ≤ 2 * Q₁.natDegree + 1) :
    AllZerosReal Q₁ Q₂ ↔
      (Q₁ ≠ 0 ∧ ∀ z : ℂ, (Q₁.map (algebraMap ℝ ℂ)).IsRoot z →
        z.im = 0 ∧ Polynomial.rootMultiplicity z (Q₁.map (algebraMap ℝ ℂ)) = 1) ∧
      (¬ ∃ γ : Set CP1, TauCeti.IsJordanCurve γ ∧ γ ⊆ tildeGammaQ Q₁ Q₂ \ RP1) ∧
      (∀ z : ℂ, ((discriminant Q₁ Q₂).map (algebraMap ℝ ℂ)).IsRoot z → z.im = 0) ∧
      (∀ p ∈ RP1, IsCriticalPoint ((Q₁ ^ 2).map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) p →
        ratMapReal (Q₁ ^ 2) Q₂ p ∉ IooCP1 0 4) ∧
      (∀ x : ℝ, Q₁.IsRoot x → 0 ≤ Q₂.eval x) := by
  rw [theorem5_repaired_iff hcop hQ₂ hnc]
  exact ⟨fun ⟨ha, hb, hc, hd, he, _⟩ ↦ ⟨ha, hb, hc, hd, he⟩,
    fun ⟨ha, hb, hc, hd, he⟩ ↦ ⟨ha, hb, hc, hd, he, Or.inl hdeg⟩⟩

/-- Constant rational map boundary remark: for `Q₁ = 2` and `Q₂ = 1`, `f = Q₁^2 / Q₂ ≡ 4` is
constant, every `P_i` equals the nonzero constant `(-1)^i (i + 1)` (so all zeros are vacuously
real), while the discriminant `D = Q₁^2 - 4 * Q₂` vanishes identically. -/
theorem constant_case_allZerosReal_discriminant_zero :
    let Q₁ : ℝ[X] := C 2
    let Q₂ : ℝ[X] := 1
    IsCoprime Q₁ Q₂ ∧
    AllZerosReal Q₁ Q₂ ∧
    discriminant Q₁ Q₂ = 0 := by
  intro Q₁ Q₂
  have hcop : IsCoprime Q₁ Q₂ := isCoprime_one_right
  have hD : discriminant Q₁ Q₂ = 0 := by
    rw [discriminant_def]
    simp only [Q₁, Q₂, mul_one, ← Polynomial.C_pow]
    norm_num
  have hPi : ∀ n : ℕ, threeTermPoly Q₁ Q₂ n = C ((-1 : ℝ) ^ n * ((n : ℝ) + 1)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | n
      · simp [threeTermPoly_zero]
      · rw [zero_add, threeTermPoly_one]
        simp only [Q₁, Nat.cast_one, pow_one, neg_mul, one_mul, ← map_neg]
        congr 1
        norm_num
      · have hrec := threeTermPoly_add_two Q₁ Q₂ n
        have h1 := ih (n + 1) (by omega)
        have h2 := ih n (by omega)
        have hadd : threeTermPoly Q₁ Q₂ (n + 2) =
            -(Q₁ * threeTermPoly Q₁ Q₂ (n + 1) + Q₂ * threeTermPoly Q₁ Q₂ n) := by
          linear_combination hrec
        rw [hadd, h1, h2]
        simp only [Q₁, Q₂, one_mul, ← map_mul, ← map_add, ← map_neg]
        congr 1
        push_cast
        ring
  refine ⟨hcop, (allZerosReal_iff Q₁ Q₂).mpr fun i _ z hz ↦ ?_, hD⟩
  rw [hPi i, Polynomial.map_C, Polynomial.IsRoot.def, eval_C] at hz
  have hne : ((-1 : ℝ) ^ i * ((i : ℝ) + 1) : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero i (by norm_num)) (by positivity)
  exact (Complex.ofReal_ne_zero.mpr hne (by simpa using hz)).elim

end TheoremFiveSufficiency

end

end Papers.arxiv_1812_08601

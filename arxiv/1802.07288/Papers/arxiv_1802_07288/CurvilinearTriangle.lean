module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroshi Okumura, "A note on a problem
   invoving a square in a curvilinear triangle", arXiv:1802.07288 (v1),
   https://arxiv.org/abs/1802.07288v1. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1802_07288.Defs

/-!
# Problem 1 and Theorem 1: Square and Congruent Circles in a Curvilinear Triangle

Complete formalization of Problem 1 and Theorem 1 from Hiroshi Okumura's note
*A note on a problem invoving a square in a curvilinear triangle* (`arXiv:1802.07288v1`),
including the intermediate radius-ratio, internal-division, and right-triangle steps of Okumura's
proof as well as the incircle specialization (`n = 1`):

* **Canonical curvilinear-triangle frame**: `exists_curvilinearTriangle_frame`, placing the
  external common tangent line `t` along the first coordinate axis and the centers of `α₁` and
  `α₂` at `(-a, a)` and `(a, a)` in `EuclideanSpace ℝ (Fin 2)`.
* **Intermediate proof steps for Theorem 1**:
  - `curvilinearTriangle_radius_eq`: `a = (Real.sqrt n + 1) ^ 2 * b`.
  - `curvilinearTriangle_height_sub_radius_div`: `(dist A B - b) / b = (a - b) / (a + b)`.
  - `curvilinearTriangle_right_triangle`: `(a - dist B C / 2) ^ 2 + (a - dist A B) ^ 2 = a ^ 2`.
* **Theorem 1**: `theorem_1_i` (`(n : ℝ) * dist A B = dist B C`),
  `theorem_1_ii` (`2 * a = ((Real.sqrt n + 1) ^ 2 + 1) * dist A B`), and `theorem_1`.
* **Problem 1 and incircle**: `problem_1` (`2 * a = 5 * dist A B`) and
  `incircle_curvilinearTriangle_radius` (`β.radius = a / 4`).

## Main declarations

* `Papers.arxiv_1802_07288.exists_curvilinearTriangle_frame`.
* `Papers.arxiv_1802_07288.curvilinearTriangle_radius_eq`,
  `Papers.arxiv_1802_07288.curvilinearTriangle_height_sub_radius_div`,
  `Papers.arxiv_1802_07288.curvilinearTriangle_right_triangle`.
* `Papers.arxiv_1802_07288.theorem_1_i`, `Papers.arxiv_1802_07288.theorem_1_ii`,
  `Papers.arxiv_1802_07288.theorem_1`.
* `Papers.arxiv_1802_07288.problem_1`,
  `Papers.arxiv_1802_07288.incircle_curvilinearTriangle_radius`.

## Source correspondence

* `arxiv_square.tex` (`arXiv:1802.07288v1`):
  - Problem 1 (lines 161–165, Figure 1): `problem_1`.
  - Incircle remark (lines 188–190, 233–234): `incircle_curvilinearTriangle_radius`.
  - Theorem 1 (lines 193–200, Figure 2): `theorem_1_i`, `theorem_1_ii`, `theorem_1`.
  - Equation (1) (lines 204–206): `curvilinearTriangle_radius_eq`.
  - Equation (2) (lines 210–212): `curvilinearTriangle_height_sub_radius_div`.
  - Right-triangle identity (lines 217–220): `curvilinearTriangle_right_triangle`.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_1802_07288

section CurvilinearTriangleFrame

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Canonical Euclidean coordinate frame for a curvilinear triangle configuration `(t, α₁, α₂)` of
radius `a > 0`, placing `t` along the first coordinate axis, `α₁.center` at `(-a, a)`, and
`α₂.center` at `(a, a)`. -/
theorem exists_curvilinearTriangle_frame (hdim : Module.finrank ℝ V = 2)
    {t : AffineSubspace ℝ P} {ht : IsLine t}
    [FiniteDimensional ℝ t.direction] {α₁ α₂ : EuclideanGeometry.Sphere P} {a : ℝ}
    (hcfg : IsCurvilinearTriangleConfig t ht α₁ α₂ a) :
    ∃ e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2),
      e α₁.center = WithLp.toLp 2 ![-a, a] ∧
      e α₂.center = WithLp.toLp 2 ![a, a] ∧
      (∀ q : P, q ∈ t ↔ (e q) 1 = 0) ∧
      (∀ q : P, OnSameSideOfLine t ht α₁.center q ↔ 0 < (e q) 1) ∧
      (∀ q : P, (e (footOfPerp t ht.nonempty q)) 0 = (e q) 0 ∧
        (e (footOfPerp t ht.nonempty q)) 1 = 0) ∧
      (∀ q : P, InCurvilinearTriangle t ht α₁ α₂ q ↔
        -a ≤ (e q) 0 ∧ (e q) 0 ≤ a ∧ 0 ≤ (e q) 1 ∧ (e q) 1 ≤ a ∧
        a ^ 2 ≤ ((e q) 0 + a) ^ 2 + ((e q) 1 - a) ^ 2 ∧
        a ^ 2 ≤ ((e q) 0 - a) ^ 2 + ((e q) 1 - a) ^ 2) := by
  have : Fact (Module.finrank ℝ V = 2) := ⟨hdim⟩
  have ha_pos : 0 < a := hcfg.radius_pos
  have hα₁_notMem : α₁.center ∉ t := by
    intro hmem
    have hd := hcfg.tangent_left.dist_center_foot
    rw [footOfPerp_eq_self_of_mem ht.nonempty hmem, dist_self, hcfg.radius_left] at hd
    linarith
  obtain ⟨e₀, he₀_T₁, he₀_c₁, hmem₀, hside₀, hfoot₀⟩ :=
    exists_affineIsometryEquiv_line_xAxis V ht hα₁_notMem
  have hd₁ : dist α₁.center (footOfPerp t ht.nonempty α₁.center) = a := by
    rw [hcfg.tangent_left.dist_center_foot, hcfg.radius_left]
  rw [hd₁] at he₀_c₁
  have hc₂_pos : 0 < (e₀ α₂.center) 1 := (hside₀ α₂.center).mp hcfg.same_side
  have hc₂_y : (e₀ α₂.center) 1 = a := by
    have hd₂ : dist (e₀ α₂.center) (e₀ (footOfPerp t ht.nonempty α₂.center)) = a := by
      rw [e₀.dist_map, hcfg.tangent_right.dist_center_foot, hcfg.radius_right]
    obtain ⟨hf0, hf1⟩ := hfoot₀ α₂.center
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, hf0, hf1, Real.dist_eq, Real.dist_eq, sq_abs,
      sq_abs, sub_self, zero_pow two_ne_zero, zero_add, sub_zero, Real.sqrt_sq hc₂_pos.le] at hd₂
    exact hd₂
  have hc₂_x_sq : ((e₀ α₂.center) 0) ^ 2 = (2 * a) ^ 2 := by
    have hd₁₂ : dist (e₀ α₁.center) (e₀ α₂.center) = 2 * a := by
      rw [e₀.dist_map, hcfg.circles_tangent.dist_centers, hcfg.radius_left, hcfg.radius_right]
      ring
    have hc₁0 : (e₀ α₁.center) 0 = 0 := by rw [he₀_c₁]; rfl
    have hc₁1 : (e₀ α₁.center) 1 = a := by rw [he₀_c₁]; rfl
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, hc₁0, hc₁1, hc₂_y, Real.dist_eq, Real.dist_eq,
      sq_abs, sq_abs, sub_self, zero_pow two_ne_zero, add_zero, zero_sub, neg_sq] at hd₁₂
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hd₁₂
    dsimp only at hsq
    rw [Real.sq_sqrt (sq_nonneg _)] at hsq
    exact hsq
  have hc₂_x_cases : (e₀ α₂.center) 0 = 2 * a ∨ (e₀ α₂.center) 0 = -(2 * a) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hc₂_x_sq
  let e₁ : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    if h : (e₀ α₂.center) 0 = 2 * a then e₀ else e₀.trans reflectX
  have he₁_c₁ : e₁ α₁.center = WithLp.toLp 2 ![0, a] := by
    dsimp [e₁]
    split_ifs
    · exact he₀_c₁
    · simp [he₀_c₁, reflectX_apply]
  have he₁_c₂ : e₁ α₂.center = WithLp.toLp 2 ![2 * a, a] := by
    dsimp [e₁]
    split_ifs with h
    · ext i
      fin_cases i
      · exact h
      · exact hc₂_y
    · have hneg : (e₀ α₂.center) 0 = -(2 * a) := hc₂_x_cases.resolve_left h
      ext i
      fin_cases i
      · simp [reflectX_apply, hneg]
      · simp [reflectX_apply, hc₂_y]
  have hmem₁ : ∀ q : P, q ∈ t ↔ (e₁ q) 1 = 0 := by
    intro q
    dsimp [e₁]
    split_ifs
    · exact hmem₀ q
    · simpa [reflectX_apply] using hmem₀ q
  have hside₁ : ∀ q : P, OnSameSideOfLine t ht α₁.center q ↔ 0 < (e₁ q) 1 := by
    intro q
    dsimp [e₁]
    split_ifs
    · exact hside₀ q
    · simpa [reflectX_apply] using hside₀ q
  have hfoot₁ : ∀ q : P,
      (e₁ (footOfPerp t ht.nonempty q)) 0 = (e₁ q) 0 ∧
      (e₁ (footOfPerp t ht.nonempty q)) 1 = 0 := by
    intro q
    dsimp [e₁]
    split_ifs
    · exact hfoot₀ q
    · obtain ⟨h0, h1⟩ := hfoot₀ q
      simp [reflectX_apply, h0, h1]
  let shift : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (AffineIsometryEquiv.vaddConst ℝ (WithLp.toLp 2 ![a, 0])).symm
  let e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) := e₁.trans shift
  have he_apply : ∀ q : P, e q = WithLp.toLp 2 ![(e₁ q) 0 - a, (e₁ q) 1] := by
    intro q
    ext i
    fin_cases i <;> simp [e, shift]
  have he_c₁ : e α₁.center = WithLp.toLp 2 ![-a, a] := by
    ext i
    rw [he_apply, he₁_c₁]
    fin_cases i <;> simp
  have he_c₂ : e α₂.center = WithLp.toLp 2 ![a, a] := by
    ext i
    rw [he_apply, he₁_c₂]
    fin_cases i
    · simp; ring
    · simp
  have hmem_e : ∀ q : P, q ∈ t ↔ (e q) 1 = 0 := by
    intro q
    rw [he_apply]
    simpa using hmem₁ q
  have hside_e : ∀ q : P, OnSameSideOfLine t ht α₁.center q ↔ 0 < (e q) 1 := by
    intro q
    rw [he_apply]
    simpa using hside₁ q
  have hfoot_e : ∀ q : P,
      (e (footOfPerp t ht.nonempty q)) 0 = (e q) 0 ∧
      (e (footOfPerp t ht.nonempty q)) 1 = 0 := by
    intro q
    obtain ⟨h0, h1⟩ := hfoot₁ q
    rw [he_apply, he_apply]
    simp [h0, h1]
  have htri_e : ∀ q : P, InCurvilinearTriangle t ht α₁ α₂ q ↔
      -a ≤ (e q) 0 ∧ (e q) 0 ≤ a ∧ 0 ≤ (e q) 1 ∧ (e q) 1 ≤ a ∧
      a ^ 2 ≤ ((e q) 0 + a) ^ 2 + ((e q) 1 - a) ^ 2 ∧
      a ^ 2 ≤ ((e q) 0 - a) ^ 2 + ((e q) 1 - a) ^ 2 := by
    intro q
    set T₁ := footOfPerp t ht.nonempty α₁.center
    obtain ⟨hT₁0, hT₁1⟩ := hfoot_e α₁.center
    have hc₁_0 : (e α₁.center) 0 = -a := by rw [he_c₁]; rfl
    have hc₁_1 : (e α₁.center) 1 = a := by rw [he_c₁]; rfl
    have hc₂_0 : (e α₂.center) 0 = a := by rw [he_c₂]; rfl
    have hc₂_1 : (e α₂.center) 1 = a := by rw [he_c₂]; rfl
    have hT₁_0 : (e T₁) 0 = -a := by rw [hT₁0, hc₁_0]
    have hT₁_1 : (e T₁) 1 = 0 := hT₁1
    have hinner_base :
        ⟪q -ᵥ T₁, α₁.center -ᵥ T₁⟫ = a * (e q) 1 := by
      have hmap : ⟪e q -ᵥ e T₁, e α₁.center -ᵥ e T₁⟫ = ⟪q -ᵥ T₁, α₁.center -ᵥ T₁⟫ := by
        rw [← e.map_vsub, ← e.map_vsub, LinearIsometryEquiv.inner_map_map]
      rw [← hmap, PiLp.inner_apply, Fin.sum_univ_two]
      simp [hT₁_0, hT₁_1, hc₁_0, hc₁_1]
    have hinner_left :
        ⟪q -ᵥ α₁.center, α₂.center -ᵥ α₁.center⟫ = 2 * a * ((e q) 0 + a) := by
      have hmap :
          ⟪e q -ᵥ e α₁.center, e α₂.center -ᵥ e α₁.center⟫ =
            ⟪q -ᵥ α₁.center, α₂.center -ᵥ α₁.center⟫ := by
        rw [← e.map_vsub, ← e.map_vsub, LinearIsometryEquiv.inner_map_map]
      rw [← hmap, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [vsub_eq_sub, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, hc₁_0, hc₁_1,
        hc₂_0, hc₂_1]
      ring
    have hinner_right :
        ⟪q -ᵥ α₂.center, α₁.center -ᵥ α₂.center⟫ = 2 * a * (a - (e q) 0) := by
      have hmap :
          ⟪e q -ᵥ e α₂.center, e α₁.center -ᵥ e α₂.center⟫ =
            ⟪q -ᵥ α₂.center, α₁.center -ᵥ α₂.center⟫ := by
        rw [← e.map_vsub, ← e.map_vsub, LinearIsometryEquiv.inner_map_map]
      rw [← hmap, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [vsub_eq_sub, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, hc₁_0, hc₁_1,
        hc₂_0, hc₂_1]
      ring
    have hdist_left :
        a ≤ dist q α₁.center ↔ a ^ 2 ≤ ((e q) 0 + a) ^ 2 + ((e q) 1 - a) ^ 2 := by
      rw [← e.dist_map, EuclideanSpace.dist_eq, Fin.sum_univ_two, hc₁_0, hc₁_1, Real.dist_eq,
        Real.dist_eq, sq_abs, sq_abs, sub_neg_eq_add]
      constructor
      · intro hd
        have hsq := pow_le_pow_left₀ ha_pos.le hd 2
        rwa [Real.sq_sqrt (by positivity)] at hsq
      · intro hsq
        have hroot := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq ha_pos.le] at hroot
    have hdist_right :
        a ≤ dist q α₂.center ↔ a ^ 2 ≤ ((e q) 0 - a) ^ 2 + ((e q) 1 - a) ^ 2 := by
      rw [← e.dist_map, EuclideanSpace.dist_eq, Fin.sum_univ_two, hc₂_0, hc₂_1, Real.dist_eq,
        Real.dist_eq, sq_abs, sq_abs]
      constructor
      · intro hd
        have hsq := pow_le_pow_left₀ ha_pos.le hd 2
        rwa [Real.sq_sqrt (by positivity)] at hsq
      · intro hsq
        have hroot := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq ha_pos.le] at hroot
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      rw [hinner_base] at h1 h2
      rw [hinner_left] at h3
      rw [hinner_right] at h4
      rw [hcfg.radius_left] at h2 h5
      rw [hcfg.radius_right] at h6
      refine ⟨?_, ?_, ?_, ?_, hdist_left.mp h5, hdist_right.mp h6⟩
      · have h0 := nonneg_of_mul_nonneg_right h3 (by positivity : (0 : ℝ) < 2 * a)
        linarith
      · have h0 := nonneg_of_mul_nonneg_right h4 (by positivity : (0 : ℝ) < 2 * a)
        linarith
      · exact nonneg_of_mul_nonneg_right h1 ha_pos
      · have h2' : a * (e q) 1 ≤ a * a := by linarith
        exact le_of_mul_le_mul_left h2' ha_pos
    · rintro ⟨hx0, hxa, hy0, hya, hdL, hdR⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hinner_base]; exact mul_nonneg ha_pos.le hy0
      · rw [hinner_base, hcfg.radius_left]
        have hmul := mul_le_mul_of_nonneg_left hya ha_pos.le
        linarith
      · rw [hinner_left]
        exact mul_nonneg (by positivity) (by linarith)
      · rw [hinner_right]
        exact mul_nonneg (by positivity) (by linarith)
      · rw [hcfg.radius_left]; exact hdist_left.mpr hdL
      · rw [hcfg.radius_right]; exact hdist_right.mpr hdR
  exact ⟨e, he_c₁, he_c₂, hmem_e, hside_e, hfoot_e, htri_e⟩

end CurvilinearTriangleFrame

section Problem1

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- **Problem 1** (`arxiv_square.tex`, lines 161–165): Let `α₁` and `α₂` be externally tangent
circles of radius `a > 0` with external common tangent `t`. If `ABCD` is a square lying in the
curvilinear triangle `Δ` bounded by `α₁`, `α₂`, and `t` such that side `DA` lies on `t` and `C ∈ α₁`
and `B ∈ α₂`, then `2 * a = 5 * dist A B`. -/
theorem problem_1 (hdim : Module.finrank ℝ V = 2)
    {t : AffineSubspace ℝ P} {ht : IsLine t} [FiniteDimensional ℝ t.direction]
    {α₁ α₂ : EuclideanGeometry.Sphere P} {a : ℝ}
    (hcfg : IsCurvilinearTriangleConfig t ht α₁ α₂ a)
    {A B C D : P} (hsq : IsSquare A B C D)
    (hD_line : D ∈ t) (hA_line : A ∈ t)
    (hC_circle : C ∈ α₁) (hB_circle : B ∈ α₂)
    (hB_tri : InCurvilinearTriangle t ht α₁ α₂ B) :
    2 * a = 5 * dist A B := by
  have ha_pos : 0 < a := hcfg.radius_pos
  obtain ⟨e, he_c₁, he_c₂, hmem_e, _, _, htri_e⟩ := exists_curvilinearTriangle_frame hdim hcfg
  set s := dist A B
  have hs_pos : 0 < s := dist_pos.mpr hsq.ne_ab
  have hD1 : (e D) 1 = 0 := (hmem_e D).mp hD_line
  have hA1 : (e A) 1 = 0 := (hmem_e A).mp hA_line
  have horth_prod : ((e B) 0 - (e A) 0) * ((e D) 0 - (e A) 0) = 0 := by
    have h1 : ⟪e B -ᵥ e A, e D -ᵥ e A⟫ = 0 := by
      rw [← e.map_vsub, ← e.map_vsub, LinearIsometryEquiv.inner_map_map]
      exact hsq.orth_ab_ad
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h1
    simp only [vsub_eq_sub, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, hD1, hA1,
      sub_self] at h1
    linarith
  have hDA_eq : dist (e D) (e A) = s := by
    rw [e.dist_map, dist_comm, ← hsq.side_ab_ad]
  have hDA_ne : (e D) 0 - (e A) 0 ≠ 0 := by
    intro h0
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
      h0, hD1, hA1, sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_zero] at hDA_eq
    linarith
  have hBA0 : (e B) 0 = (e A) 0 := by
    rcases mul_eq_zero.mp horth_prod with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 hDA_ne
  obtain ⟨_, _, hB_y0, hB_ya, _, _⟩ := (htri_e B).mp hB_tri
  have hB1 : (e B) 1 = s := by
    have hAB_eq : dist (e A) (e B) = s := e.dist_map A B
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, hBA0, Real.dist_eq, Real.dist_eq, sq_abs,
      sq_abs, sub_self, zero_pow two_ne_zero, zero_add, hA1, zero_sub, neg_sq,
      Real.sqrt_sq hB_y0] at hAB_eq
    exact hAB_eq
  have hc_vec : e C -ᵥ e A = (e B -ᵥ e A) + (e D -ᵥ e A) := by
    rw [← e.map_vsub, ← e.map_vsub, ← e.map_vsub, hsq.c_vsub_a_eq, map_add]
  have hC0 : (e C) 0 = (e D) 0 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc_vec
    simp [hBA0] at h0
    linarith
  have hC1 : (e C) 1 = s := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc_vec
    simp [hB1, hA1, hD1] at h1
    linarith
  have hDA_abs : |(e A) 0 - (e D) 0| = s := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, hD1, hA1, Real.dist_eq, Real.dist_eq, sq_abs,
      sq_abs, sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_sub_comm] at hDA_eq
    exact hDA_eq
  have hc₁_0 : (e α₁.center) 0 = -a := by rw [he_c₁]; rfl
  have hc₁_1 : (e α₁.center) 1 = a := by rw [he_c₁]; rfl
  have hc₂_0 : (e α₂.center) 0 = a := by rw [he_c₂]; rfl
  have hc₂_1 : (e α₂.center) 1 = a := by rw [he_c₂]; rfl
  have hC_eq : ((e D) 0 + a) ^ 2 + (s - a) ^ 2 = a ^ 2 := by
    have hdC : dist (e C) (e α₁.center) = a := by
      rw [e.dist_map, EuclideanGeometry.mem_sphere.mp hC_circle, hcfg.radius_left]
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, hC0, hC1, hc₁_0, hc₁_1, Real.dist_eq,
      Real.dist_eq, sq_abs, sq_abs, sub_neg_eq_add] at hdC
    have hsq' := congrArg (fun x : ℝ ↦ x ^ 2) hdC
    dsimp only at hsq'
    rwa [Real.sq_sqrt (by positivity)] at hsq'
  have hB_eq : ((e A) 0 - a) ^ 2 + (s - a) ^ 2 = a ^ 2 := by
    have hdB : dist (e B) (e α₂.center) = a := by
      rw [e.dist_map, EuclideanGeometry.mem_sphere.mp hB_circle, hcfg.radius_right]
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, hBA0, hB1, hc₂_0, hc₂_1, Real.dist_eq,
      Real.dist_eq, sq_abs, sq_abs] at hdB
    have hsq' := congrArg (fun x : ℝ ↦ x ^ 2) hdB
    dsimp only at hsq'
    rwa [Real.sq_sqrt (by positivity)] at hsq'
  have hsq_eq : ((e D) 0 + a) ^ 2 = ((e A) 0 - a) ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hsame | hopp
  · have hdiff : (e A) 0 - (e D) 0 = 2 * a := by linarith
    rw [hdiff, abs_of_pos (by positivity)] at hDA_abs
    rw [hB1] at hB_ya
    linarith
  · have hsymm : (e D) 0 = -(e A) 0 := by linarith
    rw [hsymm, sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos two_pos] at hDA_abs
    rcases le_or_gt 0 ((e A) 0) with hA_nonneg | hA_neg
    · rw [abs_of_nonneg hA_nonneg] at hDA_abs
      have hA_val : (e A) 0 = s / 2 := by linarith
      rw [hA_val] at hB_eq
      have hfac : (5 * s - 2 * a) * (s - 2 * a) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h5 | h2
      · linarith
      · rw [hB1] at hB_ya
        linarith
    · rw [abs_of_neg hA_neg] at hDA_abs
      have hA_val : (e A) 0 = -(s / 2) := by linarith
      rw [hA_val] at hB_eq
      nlinarith [sq_nonneg (5 * s - 2 * a)]

end Problem1

section Theorem1

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Coordinate characterization of a chain `β : Fin n → Sphere P` of `n ≥ 1` congruent circles on
`t` lying in `Δ` with `β 0` touching `α₁` and `β (n - 1)` touching `α₂`. -/
private lemma curvilinearTriangle_chain_coords (hdim : Module.finrank ℝ V = 2)
    {t : AffineSubspace ℝ P} {ht : IsLine t}
    [FiniteDimensional ℝ t.direction] {α₁ α₂ : EuclideanGeometry.Sphere P} {a : ℝ}
    (hcfg : IsCurvilinearTriangleConfig t ht α₁ α₂ a)
    {n : ℕ} (hn : 1 ≤ n) {β : Fin n → EuclideanGeometry.Sphere P}
    (hchain : CongruentCirclesOnLine t ht β)
    (hin : ∀ i : Fin n, CircleInCurvilinearTriangle t ht α₁ α₂ (β i))
    (hleft : ExternallyTangentCircles α₁ (β ⟨0, hn⟩))
    (hright : ExternallyTangentCircles α₂ (β ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) :
    ∃ (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (b : ℝ),
      0 < b ∧
      (∀ i : Fin n, (β i).radius = b) ∧
      e α₁.center = WithLp.toLp 2 ![-a, a] ∧
      e α₂.center = WithLp.toLp 2 ![a, a] ∧
      (∀ q : P, q ∈ t ↔ (e q) 1 = 0) ∧
      (∀ q : P, (e (footOfPerp t ht.nonempty q)) 0 = (e q) 0 ∧
        (e (footOfPerp t ht.nonempty q)) 1 = 0) ∧
      (∀ i : Fin n, (e (β i).center) 1 = b) ∧
      (e (β ⟨0, hn⟩).center) 0 = -a + 2 * Real.sqrt (a * b) ∧
      (e (β ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).center) 0 = a - 2 * Real.sqrt (a * b) ∧
      (e (β ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).center) 0 - (e (β ⟨0, hn⟩).center) 0 =
        2 * ((n : ℝ) - 1) * b ∧
      a = (Real.sqrt n + 1) ^ 2 * b := by
  have ha_pos : 0 < a := hcfg.radius_pos
  obtain ⟨e, he_c₁, he_c₂, hmem_e, hside_e, hfoot_e, htri_e⟩ :=
    exists_curvilinearTriangle_frame hdim hcfg
  obtain ⟨b, hb_pos, hrad⟩ := hchain.same_radius
  have hβ_y : ∀ i : Fin n, (e (β i).center) 1 = b := by
    intro i
    have htan := hchain.tangent_line i
    have hr_i : (β i).radius = b := hrad i
    have hbot_mem : e.symm (WithLp.toLp 2 ![(e (β i).center) 0, (e (β i).center) 1 - b]) ∈ β i := by
      rw [EuclideanGeometry.mem_sphere, ← e.dist_map, e.apply_symm_apply, EuclideanSpace.dist_eq,
        Fin.sum_univ_two, hr_i]
      simp [Real.sqrt_sq hb_pos.le]
    obtain ⟨_, _, hy0_bot, _, _, _⟩ := (htri_e _).mp ((hin i).subset_triangle _ hbot_mem)
    rw [e.apply_symm_apply] at hy0_bot
    have hd_i : dist (e (β i).center) (e (footOfPerp t ht.nonempty (β i).center)) = b := by
      rw [e.dist_map, htan.dist_center_foot, hr_i]
    obtain ⟨hf0, hf1⟩ := hfoot_e (β i).center
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, hf0, hf1, Real.dist_eq, Real.dist_eq, sq_abs,
      sq_abs, sub_self, zero_pow two_ne_zero, zero_add, sub_zero, Real.sqrt_sq_eq_abs] at hd_i
    rcases abs_cases ((e (β i).center) 1) with ⟨hpos, _⟩ | ⟨hneg, hle⟩
    · linarith
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hy0_bot
      linarith
  have hβ_x_bounds : ∀ i : Fin n,
      -a + b ≤ (e (β i).center) 0 ∧ (e (β i).center) 0 ≤ a - b ∧ 2 * b ≤ a := by
    intro i
    have hr_i : (β i).radius = b := hrad i
    have hL_mem : e.symm (WithLp.toLp 2 ![(e (β i).center) 0 - b, b]) ∈ β i := by
      rw [EuclideanGeometry.mem_sphere, ← e.dist_map, e.apply_symm_apply, EuclideanSpace.dist_eq,
        Fin.sum_univ_two, hβ_y i, hr_i]
      simp [Real.sqrt_sq hb_pos.le]
    have hR_mem : e.symm (WithLp.toLp 2 ![(e (β i).center) 0 + b, b]) ∈ β i := by
      rw [EuclideanGeometry.mem_sphere, ← e.dist_map, e.apply_symm_apply, EuclideanSpace.dist_eq,
        Fin.sum_univ_two, hβ_y i, hr_i]
      simp [Real.sqrt_sq hb_pos.le]
    have hT_mem : e.symm (WithLp.toLp 2 ![(e (β i).center) 0, 2 * b]) ∈ β i := by
      rw [EuclideanGeometry.mem_sphere, ← e.dist_map, e.apply_symm_apply, EuclideanSpace.dist_eq,
        Fin.sum_univ_two, hβ_y i, hr_i, Real.dist_eq, Real.dist_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self,
        abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      have h2b : |2 * b - b| = b := by rw [abs_of_pos (by linarith)]; ring
      rw [h2b, Real.sqrt_sq hb_pos.le]
    obtain ⟨hxL, _, _, _, _, _⟩ := (htri_e _).mp ((hin i).subset_triangle _ hL_mem)
    obtain ⟨_, hxR, _, _, _, _⟩ := (htri_e _).mp ((hin i).subset_triangle _ hR_mem)
    obtain ⟨_, _, _, hyT, _, _⟩ := (htri_e _).mp ((hin i).subset_triangle _ hT_mem)
    rw [e.apply_symm_apply] at hxL hxR hyT
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hxL hxR hyT
    exact ⟨by linarith, by linarith, hyT⟩
  have hx0_eq : (e (β ⟨0, hn⟩).center) 0 = -a + 2 * Real.sqrt (a * b) := by
    have hd0 : dist (e α₁.center) (e (β ⟨0, hn⟩).center) = a + b := by
      rw [e.dist_map, hleft.dist_centers, hcfg.radius_left, hrad]
    have hc₁0 : (e α₁.center) 0 = -a := by rw [he_c₁]; rfl
    have hc₁1 : (e α₁.center) 1 = a := by rw [he_c₁]; rfl
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, hc₁0, hc₁1, hβ_y, Real.dist_eq, Real.dist_eq,
      sq_abs, sq_abs] at hd0
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hd0
    dsimp only at hsq
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hdiff_sq : ((e (β ⟨0, hn⟩).center) 0 + a) ^ 2 = (2 * Real.sqrt (a * b)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    obtain ⟨hx0_lo, _, _⟩ := hβ_x_bounds ⟨0, hn⟩
    have hnonneg : 0 ≤ (e (β ⟨0, hn⟩).center) 0 + a := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdiff_sq with hpos | hneg
    · linarith
    · have hsqrt_pos : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (by positivity)
      linarith
  have hxn_eq :
      (e (β ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).center) 0 = a - 2 * Real.sqrt (a * b) := by
    let idx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    have hdn : dist (e α₂.center) (e (β idx).center) = a + b := by
      rw [e.dist_map, hright.dist_centers, hcfg.radius_right, hrad]
    have hc₂0 : (e α₂.center) 0 = a := by rw [he_c₂]; rfl
    have hc₂1 : (e α₂.center) 1 = a := by rw [he_c₂]; rfl
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, hc₂0, hc₂1, hβ_y, Real.dist_eq, Real.dist_eq,
      sq_abs, sq_abs] at hdn
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hdn
    dsimp only at hsq
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hdiff_sq : (a - (e (β idx).center) 0) ^ 2 = (2 * Real.sqrt (a * b)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    obtain ⟨_, hxn_hi, _⟩ := hβ_x_bounds idx
    have hnonneg : 0 ≤ a - (e (β idx).center) 0 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdiff_sq with hpos | hneg
    · linarith
    · have hsqrt_pos : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (by positivity)
      linarith
  have hstep_sq : ∀ (i : ℕ) (hi : i + 1 < n),
      ((e (β ⟨i + 1, hi⟩).center) 0 - (e (β ⟨i, Nat.lt_of_succ_lt hi⟩).center) 0) ^ 2 =
        (2 * b) ^ 2 := by
    intro i hi
    have htan := hchain.chain_tangent i hi
    have hd : dist (e (β ⟨i, Nat.lt_of_succ_lt hi⟩).center) (e (β ⟨i + 1, hi⟩).center) = 2 * b := by
      rw [e.dist_map, htan.dist_centers, hrad, hrad]
      ring
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, hβ_y, hβ_y, Real.dist_eq, Real.dist_eq,
      sq_abs, sq_abs, sub_self, zero_pow two_ne_zero, add_zero] at hd
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hd
    dsimp only at hsq
    rw [Real.sq_sqrt (sq_nonneg _)] at hsq
    linarith
  have hdiff_xn_x0 :
      (e (β ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).center) 0 - (e (β ⟨0, hn⟩).center) 0 =
        2 * ((n : ℝ) - 1) * b := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp
    · have hstep_const : ∀ (k : ℕ) (hk : k < n),
          (e (β ⟨k, hk⟩).center) 0 - (e (β ⟨0, hn⟩).center) 0 =
            (k : ℝ) * ((e (β ⟨1, hn2⟩).center) 0 - (e (β ⟨0, hn⟩).center) 0) := by
        intro k
        induction k using Nat.twoStepInduction with
        | zero => intro hk; simp
        | one => intro hk; simp
        | more m ih0 ih1 =>
          intro hk
          have hk1 : m + 1 < n := Nat.lt_of_succ_lt hk
          have hk0 : m < n := Nat.lt_of_succ_lt hk1
          have h0 := ih0 hk0
          have h1 := ih1 hk1
          have hstep_m := sq_eq_sq_iff_eq_or_eq_neg.mp (hstep_sq m hk1)
          have hstep_m1 := sq_eq_sq_iff_eq_or_eq_neg.mp (hstep_sq (m + 1) hk)
          have hnb := hchain.no_backtrack m hk
          have hx_ne :
              (e (β ⟨m + 2, hk⟩).center) 0 ≠ (e (β ⟨m, hk0⟩).center) 0 := by
            intro heq
            apply hnb
            apply e.injective
            ext j
            fin_cases j
            · exact heq
            · simp only [Fin.mk_one, hβ_y]
          have hsame_step :
              (e (β ⟨m + 2, hk⟩).center) 0 - (e (β ⟨m + 1, hk1⟩).center) 0 =
                (e (β ⟨m + 1, hk1⟩).center) 0 - (e (β ⟨m, hk0⟩).center) 0 := by
            have hm2 :
                (e (β ⟨m + 1 + 1, hk⟩).center) 0 = (e (β ⟨m + 2, hk⟩).center) 0 := rfl
            rcases hstep_m with ha | ha <;> rcases hstep_m1 with hb | hb
            · linarith
            · exfalso
              apply hnb
              apply e.injective
              ext j
              fin_cases j
              · simp only [Fin.zero_eta]
                linarith
              · simp only [Fin.mk_one, hβ_y]
            · exfalso
              apply hnb
              apply e.injective
              ext j
              fin_cases j
              · simp only [Fin.zero_eta]
                linarith
              · simp only [Fin.mk_one, hβ_y]
            · linarith
          push_cast at h0 h1 ⊢
          have hlin :
              ((m : ℝ) + 2) *
                  ((e (β ⟨1, hn2⟩).center) 0 - (e (β ⟨0, hn⟩).center) 0) =
                ((m : ℝ) + 1) *
                  ((e (β ⟨1, hn2⟩).center) 0 - (e (β ⟨0, hn⟩).center) 0) +
                (((m : ℝ) + 1) *
                  ((e (β ⟨1, hn2⟩).center) 0 - (e (β ⟨0, hn⟩).center) 0) -
                  (m : ℝ) *
                    ((e (β ⟨1, hn2⟩).center) 0 - (e (β ⟨0, hn⟩).center) 0)) := by ring
          linarith
      have hlast := hstep_const (n - 1) (Nat.sub_lt hn Nat.one_pos)
      rw [Nat.cast_sub hn, Nat.cast_one] at hlast
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hstep_sq 0 hn2) with hplus | hminus
      · rw [hlast, hplus]
        ring
      · exfalso
        have hneg_diff :
            (e (β ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).center) 0 - (e (β ⟨0, hn⟩).center) 0 =
              -2 * ((n : ℝ) - 1) * b := by
          rw [hlast, hminus]
          ring
        rw [hxn_eq, hx0_eq] at hneg_diff
        obtain ⟨_, _, h2ba⟩ := hβ_x_bounds ⟨0, hn⟩
        have hsqrt_sq : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (by positivity)
        have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b),
          Real.sq_sqrt ha_pos.le, Real.sq_sqrt hb_pos.le,
          Real.sqrt_mul ha_pos.le b]
  have hrad_eq : a = (Real.sqrt n + 1) ^ 2 * b := by
    have hcomb := hdiff_xn_x0
    rw [hxn_eq, hx0_eq] at hcomb
    have hsqrt_ab : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha_pos.le b
    rw [hsqrt_ab] at hcomb
    have hsq_a : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha_pos.le
    have hsq_b : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb_pos.le
    have hsq_n : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hquad : (Real.sqrt a - (Real.sqrt n + 1) * Real.sqrt b) *
        (Real.sqrt a + (Real.sqrt n - 1) * Real.sqrt b) = 0 := by
      have h1 : a - 2 * (Real.sqrt a * Real.sqrt b) + b = (n : ℝ) * b := by linarith
      nlinarith
    rcases mul_eq_zero.mp hquad with h1 | h2
    · have hrt : Real.sqrt a = (Real.sqrt n + 1) * Real.sqrt b := sub_eq_zero.mp h1
      calc
        a = Real.sqrt a ^ 2 := hsq_a.symm
        _ = ((Real.sqrt n + 1) * Real.sqrt b) ^ 2 := by rw [hrt]
        _ = (Real.sqrt n + 1) ^ 2 * Real.sqrt b ^ 2 := by ring
        _ = (Real.sqrt n + 1) ^ 2 * b := by rw [hsq_b]
    · exfalso
      obtain ⟨_, _, h2ba⟩ := hβ_x_bounds ⟨0, hn⟩
      have hrt_a : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
      have hrt_b : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
      have hn1 : (1 : ℝ) ≤ Real.sqrt n := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
      nlinarith
  exact ⟨e, b, hb_pos, hrad, he_c₁, he_c₂, hmem_e, hfoot_e, hβ_y, hx0_eq, hxn_eq,
    hdiff_xn_x0, hrad_eq⟩

/-- **Equation (1)** (`arxiv_square.tex`, lines 204–206): If `β₁, …, βₙ` (`n ≥ 1`) are congruent
circles of radius `b` on `t` lying in the curvilinear triangle `Δ` of radius `a`, with `β₁` touching
`α₁` and `βₙ` touching `α₂`, then `a = (√n + 1)^2 * b`. -/
theorem curvilinearTriangle_radius_eq (hdim : Module.finrank ℝ V = 2)
    {t : AffineSubspace ℝ P} {ht : IsLine t}
    [FiniteDimensional ℝ t.direction] {α₁ α₂ : EuclideanGeometry.Sphere P} {a : ℝ}
    (hcfg : IsCurvilinearTriangleConfig t ht α₁ α₂ a)
    {n : ℕ} (hn : 1 ≤ n) {β : Fin n → EuclideanGeometry.Sphere P}
    (hchain : CongruentCirclesOnLine t ht β)
    (hin : ∀ i : Fin n, CircleInCurvilinearTriangle t ht α₁ α₂ (β i))
    (hleft : ExternallyTangentCircles α₁ (β ⟨0, hn⟩))
    (hright : ExternallyTangentCircles α₂ (β ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) :
    a = (Real.sqrt n + 1) ^ 2 * (β ⟨0, hn⟩).radius := by
  obtain ⟨_, b, _, hrad, _, _, _, _, _, _, _, _, hrad_eq⟩ :=
    curvilinearTriangle_chain_coords hdim hcfg hn hchain hin hleft hright
  rw [hrad ⟨0, hn⟩]
  exact hrad_eq

/-- Exact coordinate expressions for the tangency points `C`, `B` and foot of perpendicular `A` in
Theorem 1. -/
private lemma curvilinearTriangle_lengths_formula (hdim : Module.finrank ℝ V = 2)
    {t : AffineSubspace ℝ P} {ht : IsLine t}
    [FiniteDimensional ℝ t.direction] {α₁ α₂ : EuclideanGeometry.Sphere P} {a : ℝ}
    (hcfg : IsCurvilinearTriangleConfig t ht α₁ α₂ a)
    {n : ℕ} (hn : 1 ≤ n) {β : Fin n → EuclideanGeometry.Sphere P}
    (hchain : CongruentCirclesOnLine t ht β)
    (hin : ∀ i : Fin n, CircleInCurvilinearTriangle t ht α₁ α₂ (β i))
    {B C : P}
    (hC : ExternallyTangentCirclesAt α₁ (β ⟨0, hn⟩) C)
    (hB : ExternallyTangentCirclesAt α₂ (β ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) B) :
    let b := (β ⟨0, hn⟩).radius
    let A := footOfPerp t ht.nonempty B
    0 < b ∧
    a = (Real.sqrt n + 1) ^ 2 * b ∧
    dist A B = 2 * a * b / (a + b) ∧
    dist B C = 2 * (n : ℝ) * a * b / (a + b) := by
  have ha_pos : 0 < a := hcfg.radius_pos
  obtain ⟨e, b, hb_pos, hrad, he_c₁, he_c₂, _, hfoot_e, hβ_y, hx0_eq, hxn_eq,
    hdiff_xn_x0, hrad_eq⟩ :=
    curvilinearTriangle_chain_coords hdim hcfg hn hchain hin hC.tangent hB.tangent
  have hsum_pos : 0 < a + b := add_pos ha_pos hb_pos
  have hC_map := hC.eq_lineMap
  have hB_map := hB.eq_lineMap
  have heC : e C = AffineMap.lineMap (e α₁.center) (e (β ⟨0, hn⟩).center) (a / (a + b)) := by
    rw [hC_map, AffineMap.lineMap_apply, AffineMap.lineMap_apply, e.map_vadd, map_smul,
      e.map_vsub, hcfg.radius_left, hrad]
  have heB :
      e B = AffineMap.lineMap
        (e α₂.center) (e (β ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).center) (a / (a + b)) := by
    rw [hB_map, AffineMap.lineMap_apply, AffineMap.lineMap_apply, e.map_vadd, map_smul,
      e.map_vsub, hcfg.radius_right, hrad]
  have hc₁0 : (e α₁.center) 0 = -a := by rw [he_c₁]; rfl
  have hc₁1 : (e α₁.center) 1 = a := by rw [he_c₁]; rfl
  have hc₂0 : (e α₂.center) 0 = a := by rw [he_c₂]; rfl
  have hc₂1 : (e α₂.center) 1 = a := by rw [he_c₂]; rfl
  have heC0 : (e C) 0 = (-a * b + a * (e (β ⟨0, hn⟩).center) 0) / (a + b) := by
    rw [heC]
    simp [AffineMap.lineMap_apply, hc₁0]
    field_simp [hsum_pos.ne']
    ring
  have heC1 : (e C) 1 = 2 * a * b / (a + b) := by
    rw [heC]
    simp [AffineMap.lineMap_apply, hc₁1, hβ_y]
    field_simp [hsum_pos.ne']
    ring
  have heB0 :
      (e B) 0 =
        (a * b + a * (e (β ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).center) 0) / (a + b) := by
    rw [heB]
    simp [AffineMap.lineMap_apply, hc₂0]
    field_simp [hsum_pos.ne']
    ring
  have heB1 : (e B) 1 = 2 * a * b / (a + b) := by
    rw [heB]
    simp [AffineMap.lineMap_apply, hc₂1, hβ_y]
    field_simp [hsum_pos.ne']
    ring
  obtain ⟨hfB0, hfB1⟩ := hfoot_e B
  have hdAB : dist (footOfPerp t ht.nonempty B) B = 2 * a * b / (a + b) := by
    rw [← e.dist_map, EuclideanSpace.dist_eq, Fin.sum_univ_two, hfB0, hfB1, heB1, Real.dist_eq,
      Real.dist_eq, sq_abs, sq_abs, sub_self, zero_pow two_ne_zero, zero_add, zero_sub, neg_sq,
      Real.sqrt_sq (by positivity)]
  have hdBC : dist B C = 2 * (n : ℝ) * a * b / (a + b) := by
    have hBC0 : (e B) 0 - (e C) 0 = 2 * (n : ℝ) * a * b / (a + b) := by
      rw [heB0, heC0]
      have hnum :
          (a * b + a * (e (β ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).center) 0) -
            (-a * b + a * (e (β ⟨0, hn⟩).center) 0) =
              a * (2 * b + ((e (β ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).center) 0 -
                (e (β ⟨0, hn⟩).center) 0)) := by ring
      rw [← sub_div, hnum, hdiff_xn_x0]
      ring
    rw [← e.dist_map, EuclideanSpace.dist_eq, Fin.sum_univ_two, heB1, heC1, Real.dist_eq,
      Real.dist_eq, sq_abs, sq_abs, sub_self, zero_pow two_ne_zero, add_zero, hBC0,
      Real.sqrt_sq (by positivity)]
  dsimp only
  rw [hrad ⟨0, hn⟩]
  exact ⟨hb_pos, hrad_eq, hdAB, hdBC⟩

/-- **Equation (2)** (`arxiv_square.tex`, lines 210–212): Internal-division ratio identity
`(dist A B - b) / b = (a - b) / (a + b)` in the proof of Theorem 1. -/
theorem curvilinearTriangle_height_sub_radius_div (hdim : Module.finrank ℝ V = 2)
    {t : AffineSubspace ℝ P} {ht : IsLine t}
    [FiniteDimensional ℝ t.direction] {α₁ α₂ : EuclideanGeometry.Sphere P} {a : ℝ}
    (hcfg : IsCurvilinearTriangleConfig t ht α₁ α₂ a)
    {n : ℕ} (hn : 1 ≤ n) {β : Fin n → EuclideanGeometry.Sphere P}
    (hchain : CongruentCirclesOnLine t ht β)
    (hin : ∀ i : Fin n, CircleInCurvilinearTriangle t ht α₁ α₂ (β i))
    {B C : P}
    (hC : ExternallyTangentCirclesAt α₁ (β ⟨0, hn⟩) C)
    (hB : ExternallyTangentCirclesAt α₂ (β ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) B) :
    let b := (β ⟨0, hn⟩).radius
    let A := footOfPerp t ht.nonempty B
    (dist A B - b) / b = (a - b) / (a + b) := by
  obtain ⟨hb_pos, _, hdAB, _⟩ := curvilinearTriangle_lengths_formula hdim hcfg hn hchain hin hC hB
  dsimp only at hdAB ⊢
  have ha_pos : 0 < a := hcfg.radius_pos
  have hsum_pos : 0 < a + (β ⟨0, hn⟩).radius := add_pos ha_pos hb_pos
  rw [hdAB]
  field_simp [hb_pos.ne', hsum_pos.ne']
  ring

/-- **Right-triangle chord relation** (proof of Theorem 1, lines 217–220 of `arxiv_square.tex`):
with `d = dist A B` and `h = dist B C / 2`, `(a - h) ^ 2 + (a - d) ^ 2 = a ^ 2`. -/
theorem curvilinearTriangle_right_triangle (hdim : Module.finrank ℝ V = 2)
    {t : AffineSubspace ℝ P} {ht : IsLine t}
    [FiniteDimensional ℝ t.direction] {α₁ α₂ : EuclideanGeometry.Sphere P} {a : ℝ}
    (hcfg : IsCurvilinearTriangleConfig t ht α₁ α₂ a)
    {n : ℕ} (hn : 1 ≤ n) {β : Fin n → EuclideanGeometry.Sphere P}
    (hchain : CongruentCirclesOnLine t ht β)
    (hin : ∀ i : Fin n, CircleInCurvilinearTriangle t ht α₁ α₂ (β i))
    {B C : P}
    (hC : ExternallyTangentCirclesAt α₁ (β ⟨0, hn⟩) C)
    (hB : ExternallyTangentCirclesAt α₂ (β ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) B) :
    let A := footOfPerp t ht.nonempty B
    (a - dist B C / 2) ^ 2 + (a - dist A B) ^ 2 = a ^ 2 := by
  obtain ⟨hb_pos, hrad_eq, hdAB, hdBC⟩ :=
    curvilinearTriangle_lengths_formula hdim hcfg hn hchain hin hC hB
  dsimp only at hrad_eq hdAB hdBC ⊢
  set b := (β ⟨0, hn⟩).radius
  have ha_pos : 0 < a := hcfg.radius_pos
  have hsum_pos : 0 < a + b := add_pos ha_pos hb_pos
  have hsq_n : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  rw [hdBC, hdAB]
  field_simp [hsum_pos.ne']
  rw [hrad_eq]
  linear_combination ((4 * Real.sqrt n + 4 + Real.sqrt n ^ 2 - (n : ℝ)) * b ^ 2) * hsq_n

/-- **Theorem 1(i)** (`arxiv_square.tex`, lines 193–200): For `n ≥ 1` congruent circles
`β₁, …, βₙ` on `t` lying in `Δ` with `β₁` touching `α₁` at `C`, `βₙ` touching `α₂` at `B`, and
`A` the foot of the perpendicular from `B` to `t`, we have `n * dist A B = dist B C`. -/
theorem theorem_1_i (hdim : Module.finrank ℝ V = 2)
    {t : AffineSubspace ℝ P} {ht : IsLine t} [FiniteDimensional ℝ t.direction]
    {α₁ α₂ : EuclideanGeometry.Sphere P} {a : ℝ}
    (hcfg : IsCurvilinearTriangleConfig t ht α₁ α₂ a)
    {n : ℕ} (hn : 1 ≤ n) {β : Fin n → EuclideanGeometry.Sphere P}
    (hchain : CongruentCirclesOnLine t ht β)
    (hin : ∀ i : Fin n, CircleInCurvilinearTriangle t ht α₁ α₂ (β i))
    {B C : P}
    (hC : ExternallyTangentCirclesAt α₁ (β ⟨0, hn⟩) C)
    (hB : ExternallyTangentCirclesAt α₂ (β ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) B) :
    let A := footOfPerp t ht.nonempty B
    (n : ℝ) * dist A B = dist B C := by
  obtain ⟨_, _, hdAB, hdBC⟩ := curvilinearTriangle_lengths_formula hdim hcfg hn hchain hin hC hB
  dsimp only at hdAB hdBC ⊢
  rw [hdAB, hdBC]
  ring

/-- **Theorem 1(ii)** (`arxiv_square.tex`, lines 193–200): Under the hypotheses of Theorem 1,
`2 * a = ((Real.sqrt n + 1) ^ 2 + 1) * dist A B`. -/
theorem theorem_1_ii (hdim : Module.finrank ℝ V = 2)
    {t : AffineSubspace ℝ P} {ht : IsLine t} [FiniteDimensional ℝ t.direction]
    {α₁ α₂ : EuclideanGeometry.Sphere P} {a : ℝ}
    (hcfg : IsCurvilinearTriangleConfig t ht α₁ α₂ a)
    {n : ℕ} (hn : 1 ≤ n) {β : Fin n → EuclideanGeometry.Sphere P}
    (hchain : CongruentCirclesOnLine t ht β)
    (hin : ∀ i : Fin n, CircleInCurvilinearTriangle t ht α₁ α₂ (β i))
    {B C : P}
    (hC : ExternallyTangentCirclesAt α₁ (β ⟨0, hn⟩) C)
    (hB : ExternallyTangentCirclesAt α₂ (β ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) B) :
    let A := footOfPerp t ht.nonempty B
    2 * a = ((Real.sqrt n + 1) ^ 2 + 1) * dist A B := by
  obtain ⟨hb_pos, hrad_eq, hdAB, _⟩ :=
    curvilinearTriangle_lengths_formula hdim hcfg hn hchain hin hC hB
  dsimp only at hrad_eq hdAB ⊢
  set b := (β ⟨0, hn⟩).radius
  have ha_pos : 0 < a := hcfg.radius_pos
  have hsum_pos : 0 < a + b := add_pos ha_pos hb_pos
  rw [hdAB, hrad_eq]
  field_simp [hb_pos.ne', hsum_pos.ne']

/-- **Theorem 1** (`arxiv_square.tex`, lines 193–200): Joint statement of parts `(i)` and `(ii)`
for `n ≥ 1` congruent circles on `t` in the curvilinear triangle `Δ`. -/
theorem theorem_1 (hdim : Module.finrank ℝ V = 2)
    {t : AffineSubspace ℝ P} {ht : IsLine t} [FiniteDimensional ℝ t.direction]
    {α₁ α₂ : EuclideanGeometry.Sphere P} {a : ℝ}
    (hcfg : IsCurvilinearTriangleConfig t ht α₁ α₂ a)
    {n : ℕ} (hn : 1 ≤ n) {β : Fin n → EuclideanGeometry.Sphere P}
    (hchain : CongruentCirclesOnLine t ht β)
    (hin : ∀ i : Fin n, CircleInCurvilinearTriangle t ht α₁ α₂ (β i))
    {B C : P}
    (hC : ExternallyTangentCirclesAt α₁ (β ⟨0, hn⟩) C)
    (hB : ExternallyTangentCirclesAt α₂ (β ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) B) :
    let A := footOfPerp t ht.nonempty B
    (n : ℝ) * dist A B = dist B C ∧ 2 * a = ((Real.sqrt n + 1) ^ 2 + 1) * dist A B :=
  ⟨theorem_1_i hdim hcfg hn hchain hin hC hB, theorem_1_ii hdim hcfg hn hchain hin hC hB⟩

/-- **Incircle specialization** (`n = 1` of Theorem 1, lines 188–190 and 233–234 of
`arxiv_square.tex`): The incircle `β₀` of the curvilinear triangle `Δ` has radius `a / 4` and
satisfies `2 * a = 5 * dist A B`. -/
theorem incircle_curvilinearTriangle_radius (hdim : Module.finrank ℝ V = 2)
    {t : AffineSubspace ℝ P} {ht : IsLine t}
    [FiniteDimensional ℝ t.direction] {α₁ α₂ β₀ : EuclideanGeometry.Sphere P} {a : ℝ}
    (hcfg : IsCurvilinearTriangleConfig t ht α₁ α₂ a)
    (htan : LineTangentToCircle t ht β₀)
    (hin : CircleInCurvilinearTriangle t ht α₁ α₂ β₀)
    {B C : P}
    (hC : ExternallyTangentCirclesAt α₁ β₀ C)
    (hB : ExternallyTangentCirclesAt α₂ β₀ B) :
    let A := footOfPerp t ht.nonempty B
    β₀.radius = a / 4 ∧ 2 * a = 5 * dist A B := by
  let β : Fin 1 → EuclideanGeometry.Sphere P := fun _ ↦ β₀
  have hchain : CongruentCirclesOnLine t ht β :=
    { same_radius := ⟨β₀.radius, htan.radius_pos, fun _ ↦ rfl⟩
      tangent_line := fun _ ↦ htan
      same_side := fun i j ↦ by
        fin_cases i; fin_cases j
        exact onSameSideOfLine_self (fun hmem ↦ by
          have hd := htan.dist_center_foot
          rw [footOfPerp_eq_self_of_mem ht.nonempty hmem, dist_self] at hd
          linarith [htan.radius_pos])
      chain_tangent := fun _ hi ↦ absurd hi (by omega)
      no_backtrack := fun _ hi ↦ absurd hi (by omega) }
  have hrad := curvilinearTriangle_radius_eq hdim hcfg (le_refl 1) hchain (fun _ ↦ hin) hC.tangent
    hB.tangent
  have h2 := theorem_1_ii hdim hcfg (le_refl 1) hchain (fun _ ↦ hin) hC hB
  dsimp only [β] at hrad h2 ⊢
  norm_num at hrad h2
  exact ⟨by linarith, h2⟩

end Theorem1

end Papers.arxiv_1802_07288

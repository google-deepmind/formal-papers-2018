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

public import Papers.arxiv_1802_07288.CurvilinearTriangle

/-!
# Theorem 2: A Circle Touching a Line and the End Circles of a Congruent Chain

Complete formalization of Theorem 2 from Hiroshi Okumura's note
*A note on a problem invoving a square in a curvilinear triangle* (`arXiv:1802.07288v1`),
including the radius-ratio identity `4 * a = (n - 1)^2 * b` and concrete planar non-vacuity
witnesses on `EuclideanSpace ℝ (Fin 2)` matching Figures 1, 2, and 3:

* **Canonical chain-on-a-line frame**: `exists_congruentCirclesOnLine_frame`, placing `s` along
  the first coordinate axis and the centers of `β₀, …, β_{n-1}` at `(2 * i * b, b)`.
* **Radius-ratio identity**: `four_mul_radius_eq_sq_mul` (`4 * a = ((n : ℝ) - 1) ^ 2 * b`).
* **Theorem 2**: `theorem_2_i` (`((n : ℝ) - 1) * dist A B = dist B C`),
  `theorem_2_ii` (`2 * a = (((n : ℝ) - 1) ^ 2 + 4) * dist A B / 4`), and `theorem_2`.
* **Planar intended-domain witnesses**: `exists_problem_1_witness` (Figure 1),
  `exists_theorem_1_witness_n5` (Figure 2, `n = 5`), and `exists_theorem_2_witness_n4`
  (Figure 3, `n = 4`).

## Main declarations

* `Papers.arxiv_1802_07288.four_mul_radius_eq_sq_mul`.
* `Papers.arxiv_1802_07288.theorem_2_i`, `Papers.arxiv_1802_07288.theorem_2_ii`,
  `Papers.arxiv_1802_07288.theorem_2`.
* `Papers.arxiv_1802_07288.exists_problem_1_witness`,
  `Papers.arxiv_1802_07288.exists_theorem_1_witness_n5`,
  `Papers.arxiv_1802_07288.exists_theorem_2_witness_n4`.

## Source correspondence

* `arxiv_square.tex` (`arXiv:1802.07288v1`):
  - Theorem 2 (lines 237–244, Figure 3): `theorem_2_i`, `theorem_2_ii`, `theorem_2`.
  - Radius ratio `(n - 1)^2 : 4` (lines 254–256): `four_mul_radius_eq_sq_mul`.
  - Figure 1, Figure 2 (`n = 5`), Figure 3 (`n = 4`):
    `exists_problem_1_witness`, `exists_theorem_1_witness_n5`, `exists_theorem_2_witness_n4`.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_1802_07288

section Theorem2

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Canonical coordinate frame for a chain `β : Fin n → Sphere P` of `n ≥ 2` congruent circles of
radius `b > 0` on a line `s`, placing `s` along the first coordinate axis and the centers at
`(2 * i * b, b)`. -/
private lemma exists_congruentCirclesOnLine_frame (hdim : Module.finrank ℝ V = 2)
    {s : AffineSubspace ℝ P} {hs : IsLine s}
    [FiniteDimensional ℝ s.direction] {n : ℕ} (hn : 2 ≤ n)
    {β : Fin n → EuclideanGeometry.Sphere P} (hchain : CongruentCirclesOnLine s hs β) :
    ∃ (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (b : ℝ),
      0 < b ∧
      (∀ i : Fin n, (β i).radius = b) ∧
      (∀ q : P, q ∈ s ↔ (e q) 1 = 0) ∧
      (∀ q : P, OnSameSideOfLine s hs (β ⟨0, by omega⟩).center q ↔ 0 < (e q) 1) ∧
      (∀ q : P, (e (footOfPerp s hs.nonempty q)) 0 = (e q) 0 ∧
        (e (footOfPerp s hs.nonempty q)) 1 = 0) ∧
      (∀ i : Fin n, e (β i).center = WithLp.toLp 2 ![2 * (i : ℝ) * b, b]) := by
  have : Fact (Module.finrank ℝ V = 2) := ⟨hdim⟩
  obtain ⟨b, hb_pos, hrad⟩ := hchain.same_radius
  have hn0 : 0 < n := by omega
  have hn1 : 1 < n := by omega
  have hβ0_notMem : (β ⟨0, hn0⟩).center ∉ s := (hchain.same_side ⟨0, hn0⟩ ⟨0, hn0⟩).left_notMem
  obtain ⟨e₀, _, he₀_c0, hmem₀, hside₀, hfoot₀⟩ :=
    exists_affineIsometryEquiv_line_xAxis V hs hβ0_notMem
  have hd₀ : dist (β ⟨0, hn0⟩).center (footOfPerp s hs.nonempty (β ⟨0, hn0⟩).center) = b := by
    rw [(hchain.tangent_line ⟨0, hn0⟩).dist_center_foot, hrad]
  rw [hd₀] at he₀_c0
  have hc_y : ∀ i : Fin n, (e₀ (β i).center) 1 = b := by
    intro i
    have hpos : 0 < (e₀ (β i).center) 1 := (hside₀ (β i).center).mp (hchain.same_side _ _)
    have hdi : dist (e₀ (β i).center) (e₀ (footOfPerp s hs.nonempty (β i).center)) = b := by
      rw [e₀.dist_map, (hchain.tangent_line i).dist_center_foot, hrad]
    obtain ⟨hf0, hf1⟩ := hfoot₀ (β i).center
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, hf0, hf1, Real.dist_eq, Real.dist_eq, sq_abs,
      sq_abs, sub_self, zero_pow two_ne_zero, zero_add, sub_zero, Real.sqrt_sq hpos.le] at hdi
    exact hdi
  have hstep_sq : ∀ (i : ℕ) (hi : i + 1 < n),
      ((e₀ (β ⟨i + 1, hi⟩).center) 0 - (e₀ (β ⟨i, Nat.lt_of_succ_lt hi⟩).center) 0) ^ 2 =
        (2 * b) ^ 2 := by
    intro i hi
    have htan := hchain.chain_tangent i hi
    have hd :
        dist (e₀ (β ⟨i, Nat.lt_of_succ_lt hi⟩).center) (e₀ (β ⟨i + 1, hi⟩).center) = 2 * b := by
      rw [e₀.dist_map, htan.dist_centers, hrad, hrad]
      ring
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, hc_y, hc_y, Real.dist_eq, Real.dist_eq, sq_abs,
      sq_abs, sub_self, zero_pow two_ne_zero, add_zero] at hd
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hd
    dsimp only at hsq
    rw [Real.sq_sqrt (sq_nonneg _)] at hsq
    linarith
  have h1_cases :
      (e₀ (β ⟨1, hn1⟩).center) 0 = 2 * b ∨ (e₀ (β ⟨1, hn1⟩).center) 0 = -(2 * b) := by
    have h0 := hstep_sq 0 hn1
    have hc00 : (e₀ (β ⟨0, hn0⟩).center) 0 = 0 := by rw [he₀_c0]; rfl
    rw [hc00, sub_zero] at h0
    exact sq_eq_sq_iff_eq_or_eq_neg.mp h0
  let e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    if h : (e₀ (β ⟨1, hn1⟩).center) 0 = 2 * b then e₀ else e₀.trans reflectX
  have he_c0 : e (β ⟨0, hn0⟩).center = WithLp.toLp 2 ![0, b] := by
    dsimp [e]
    split_ifs
    · exact he₀_c0
    · simp [he₀_c0, reflectX_apply]
  have he_c1 : e (β ⟨1, hn1⟩).center = WithLp.toLp 2 ![2 * b, b] := by
    dsimp [e]
    split_ifs with h
    · ext j; fin_cases j
      · exact h
      · exact hc_y ⟨1, hn1⟩
    · have hneg : (e₀ (β ⟨1, hn1⟩).center) 0 = -(2 * b) := h1_cases.resolve_left h
      ext j; fin_cases j
      · simp [reflectX_apply, hneg]
      · simp [reflectX_apply, hc_y ⟨1, hn1⟩]
  have hmem_e : ∀ q : P, q ∈ s ↔ (e q) 1 = 0 := by
    intro q; dsimp [e]; split_ifs
    · exact hmem₀ q
    · simpa [reflectX_apply] using hmem₀ q
  have hside_e : ∀ q : P, OnSameSideOfLine s hs (β ⟨0, hn0⟩).center q ↔ 0 < (e q) 1 := by
    intro q; dsimp [e]; split_ifs
    · exact hside₀ q
    · simpa [reflectX_apply] using hside₀ q
  have hfoot_e : ∀ q : P,
      (e (footOfPerp s hs.nonempty q)) 0 = (e q) 0 ∧
      (e (footOfPerp s hs.nonempty q)) 1 = 0 := by
    intro q; dsimp [e]; split_ifs
    · exact hfoot₀ q
    · obtain ⟨h0, h1⟩ := hfoot₀ q; simp [reflectX_apply, h0, h1]
  have he_cy : ∀ i : Fin n, (e (β i).center) 1 = b := by
    intro i; dsimp [e]; split_ifs
    · exact hc_y i
    · simp [reflectX_apply, hc_y i]
  have he_step_sq : ∀ (i : ℕ) (hi : i + 1 < n),
      ((e (β ⟨i + 1, hi⟩).center) 0 - (e (β ⟨i, Nat.lt_of_succ_lt hi⟩).center) 0) ^ 2 =
        (2 * b) ^ 2 := by
    intro i hi; dsimp [e]; split_ifs
    · exact hstep_sq i hi
    · simp only [AffineIsometryEquiv.coe_trans, Function.comp_apply, reflectX_apply,
        Matrix.cons_val_zero]
      have h := hstep_sq i hi
      linarith
  have he_coords : ∀ i : Fin n, e (β i).center = WithLp.toLp 2 ![2 * (i : ℝ) * b, b] := by
    rintro ⟨k, hk⟩
    induction k using Nat.twoStepInduction with
    | zero => simpa using he_c0
    | one => simpa using he_c1
    | more m ih0 ih1 =>
      have hk1 : m + 1 < n := Nat.lt_of_succ_lt hk
      have hm0 : m < n := Nat.lt_of_succ_lt hk1
      have hstep_m1 := sq_eq_sq_iff_eq_or_eq_neg.mp (he_step_sq (m + 1) hk)
      have hnb := hchain.no_backtrack m hk
      have hx_m : (e (β ⟨m, hm0⟩).center) 0 = 2 * (m : ℝ) * b := by
        rw [ih0 hm0]; rfl
      have hx_m1 : (e (β ⟨m + 1, hk1⟩).center) 0 = 2 * ((m + 1 : ℕ) : ℝ) * b := by
        rw [ih1 hk1]; rfl
      have hdiff_m :
          (e (β ⟨m + 1, hk1⟩).center) 0 - (e (β ⟨m, hm0⟩).center) 0 = 2 * b := by
        rw [hx_m1, hx_m]
        push_cast
        ring
      have hdiff_m1 :
          (e (β ⟨m + 1 + 1, hk⟩).center) 0 - (e (β ⟨m + 1, hk1⟩).center) 0 = 2 * b := by
        rcases hstep_m1 with hplus | hminus
        · exact hplus
        · exfalso
          apply hnb
          apply e.injective
          ext j
          fin_cases j
          · exact (show (e (β ⟨m + 2, hk⟩).center) 0 = (e (β ⟨m, hm0⟩).center) 0 by linarith)
          · exact (he_cy ⟨m + 2, hk⟩).trans (he_cy ⟨m, hm0⟩).symm
      ext j
      fin_cases j
      · change (e (β ⟨m + 1 + 1, hk⟩).center) 0 = 2 * ((m + 1 + 1 : ℕ) : ℝ) * b
        push_cast at hx_m1 ⊢
        linarith
      · exact he_cy ⟨m + 1 + 1, hk⟩
  exact ⟨e, b, hb_pos, hrad, hmem_e, hside_e, hfoot_e, he_coords⟩

/-- **Radius-ratio formula for Theorem 2** (lines 254–256 of `arxiv_square.tex`): If `β₁, …, βₙ`
(`n ≥ 2`) are congruent circles of radius `b` on a line `s` and a circle `α` of radius `a` touches
`s` and touches `β₁` and `βₙ` externally, then `4 * a = (n - 1)^2 * b`
(so `a : b = (n - 1)^2 : 4`). -/
theorem four_mul_radius_eq_sq_mul (hdim : Module.finrank ℝ V = 2)
    {s : AffineSubspace ℝ P} {hs : IsLine s}
    [FiniteDimensional ℝ s.direction] {n : ℕ} (hn : 2 ≤ n)
    {β : Fin n → EuclideanGeometry.Sphere P} (hchain : CongruentCirclesOnLine s hs β)
    {α : EuclideanGeometry.Sphere P} {a : ℝ} (ha : α.radius = a)
    (htan_s : LineTangentToCircle s hs α)
    (htan_left : ExternallyTangentCircles α (β ⟨0, by omega⟩))
    (htan_right : ExternallyTangentCircles α (β ⟨n - 1, by omega⟩)) :
    4 * a = ((n : ℝ) - 1) ^ 2 * (β ⟨0, by omega⟩).radius := by
  have ha_pos : 0 < a := ha ▸ htan_s.radius_pos
  obtain ⟨e, b, hb_pos, hrad, _, _, hfoot_e, he_coords⟩ :=
    exists_congruentCirclesOnLine_frame hdim hn hchain
  have hα_y_abs : |(e α.center) 1| = a := by
    have hd : dist (e α.center) (e (footOfPerp s hs.nonempty α.center)) = a := by
      rw [e.dist_map, htan_s.dist_center_foot, ha]
    obtain ⟨hf0, hf1⟩ := hfoot_e α.center
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, hf0, hf1, Real.dist_eq, Real.dist_eq, sq_abs,
      sq_abs, sub_self, zero_pow two_ne_zero, zero_add, sub_zero, Real.sqrt_sq_eq_abs] at hd
    exact hd
  have hc0_0 : (e (β ⟨0, by omega⟩).center) 0 = 0 := by rw [he_coords]; simp
  have hc0_1 : (e (β ⟨0, by omega⟩).center) 1 = b := by rw [he_coords]; rfl
  have hcn_0 : (e (β ⟨n - 1, by omega⟩).center) 0 = 2 * ((n : ℝ) - 1) * b := by
    rw [he_coords]
    simp [Nat.cast_sub (by omega : 1 ≤ n)]
  have hcn_1 : (e (β ⟨n - 1, by omega⟩).center) 1 = b := by rw [he_coords]; rfl
  have hsq0 : ((e α.center) 0) ^ 2 + ((e α.center) 1 - b) ^ 2 = (a + b) ^ 2 := by
    have hd0 : dist (e α.center) (e (β ⟨0, by omega⟩).center) = a + b := by
      rw [e.dist_map, htan_left.dist_centers, ha, hrad]
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, hc0_0, hc0_1, Real.dist_eq, Real.dist_eq,
      sq_abs, sq_abs, sub_zero] at hd0
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hd0
    dsimp only at hsq
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hsqn :
      ((e α.center) 0 - 2 * ((n : ℝ) - 1) * b) ^ 2 + ((e α.center) 1 - b) ^ 2 = (a + b) ^ 2 := by
    have hdn : dist (e α.center) (e (β ⟨n - 1, by omega⟩).center) = a + b := by
      rw [e.dist_map, htan_right.dist_centers, ha, hrad]
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, hcn_0, hcn_1, Real.dist_eq, Real.dist_eq,
      sq_abs, sq_abs] at hdn
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hdn
    dsimp only at hsq
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hα_y : (e α.center) 1 = a := by
    rcases abs_cases ((e α.center) 1) with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · linarith
    · exfalso
      have hα_y_neg : (e α.center) 1 = -a := by linarith
      rw [hα_y_neg] at hsq0 hsqn
      have hx0 : ((e α.center) 0) ^ 2 = 0 := by nlinarith
      have hxn : ((e α.center) 0 - 2 * ((n : ℝ) - 1) * b) ^ 2 = 0 := by nlinarith
      have h0 : (e α.center) 0 = 0 := sq_eq_zero_iff.mp hx0
      have hn' : (e α.center) 0 - 2 * ((n : ℝ) - 1) * b = 0 := sq_eq_zero_iff.mp hxn
      have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
  rw [hα_y] at hsq0 hsqn
  have hx_diff_sq : ((e α.center) 0) ^ 2 = ((e α.center) 0 - 2 * ((n : ℝ) - 1) * b) ^ 2 := by
    linarith
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hspan_pos : 0 < 2 * ((n : ℝ) - 1) * b := by nlinarith
  have hα_x : (e α.center) 0 = ((n : ℝ) - 1) * b := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx_diff_sq with hsame | hopp
    · linarith
    · linarith
  rw [hα_x] at hsq0
  rw [hrad ⟨0, by omega⟩]
  nlinarith

/-- Exact coordinate distance formulas for Theorem 2. -/
private lemma theorem_2_lengths_formula (hdim : Module.finrank ℝ V = 2)
    {s : AffineSubspace ℝ P} {hs : IsLine s}
    [FiniteDimensional ℝ s.direction] {n : ℕ} (hn : 2 ≤ n)
    {β : Fin n → EuclideanGeometry.Sphere P} (hchain : CongruentCirclesOnLine s hs β)
    {α : EuclideanGeometry.Sphere P} {a : ℝ} (ha : α.radius = a)
    (htan_s : LineTangentToCircle s hs α)
    {B C : P}
    (hC : ExternallyTangentCirclesAt α (β ⟨0, by omega⟩) C)
    (hB : ExternallyTangentCirclesAt α (β ⟨n - 1, by omega⟩) B) :
    let b := (β ⟨0, by omega⟩).radius
    let A := footOfPerp s hs.nonempty B
    0 < b ∧
    4 * a = ((n : ℝ) - 1) ^ 2 * b ∧
    dist A B = 2 * a * b / (a + b) ∧
    dist B C = 2 * ((n : ℝ) - 1) * a * b / (a + b) := by
  have ha_pos : 0 < a := ha ▸ htan_s.radius_pos
  have hratio := four_mul_radius_eq_sq_mul hdim hn hchain ha htan_s hC.tangent hB.tangent
  obtain ⟨e, b, hb_pos, hrad, _, _, hfoot_e, he_coords⟩ :=
    exists_congruentCirclesOnLine_frame hdim hn hchain
  rw [hrad ⟨0, by omega⟩] at hratio
  have hsum_pos : 0 < a + b := add_pos ha_pos hb_pos
  have hα_y_abs : |(e α.center) 1| = a := by
    have hd : dist (e α.center) (e (footOfPerp s hs.nonempty α.center)) = a := by
      rw [e.dist_map, htan_s.dist_center_foot, ha]
    obtain ⟨hf0, hf1⟩ := hfoot_e α.center
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, hf0, hf1, Real.dist_eq, Real.dist_eq, sq_abs,
      sq_abs, sub_self, zero_pow two_ne_zero, zero_add, sub_zero, Real.sqrt_sq_eq_abs] at hd
    exact hd
  have hc0_0 : (e (β ⟨0, by omega⟩).center) 0 = 0 := by rw [he_coords]; simp
  have hc0_1 : (e (β ⟨0, by omega⟩).center) 1 = b := by rw [he_coords]; rfl
  have hcn_0 : (e (β ⟨n - 1, by omega⟩).center) 0 = 2 * ((n : ℝ) - 1) * b := by
    rw [he_coords]
    simp [Nat.cast_sub (by omega : 1 ≤ n)]
  have hcn_1 : (e (β ⟨n - 1, by omega⟩).center) 1 = b := by rw [he_coords]; rfl
  have hsq0 : ((e α.center) 0) ^ 2 + ((e α.center) 1 - b) ^ 2 = (a + b) ^ 2 := by
    have hd0 : dist (e α.center) (e (β ⟨0, by omega⟩).center) = a + b := by
      rw [e.dist_map, hC.tangent.dist_centers, ha, hrad]
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, hc0_0, hc0_1, Real.dist_eq, Real.dist_eq,
      sq_abs, sq_abs, sub_zero] at hd0
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hd0
    dsimp only at hsq
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hsqn :
      ((e α.center) 0 - 2 * ((n : ℝ) - 1) * b) ^ 2 + ((e α.center) 1 - b) ^ 2 = (a + b) ^ 2 := by
    have hdn : dist (e α.center) (e (β ⟨n - 1, by omega⟩).center) = a + b := by
      rw [e.dist_map, hB.tangent.dist_centers, ha, hrad]
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, hcn_0, hcn_1, Real.dist_eq, Real.dist_eq,
      sq_abs, sq_abs] at hdn
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hdn
    dsimp only at hsq
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hα_y : (e α.center) 1 = a := by
    rcases abs_cases ((e α.center) 1) with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · linarith
    · exfalso
      have hα_y_neg : (e α.center) 1 = -a := by linarith
      rw [hα_y_neg] at hsq0 hsqn
      have hx0 : ((e α.center) 0) ^ 2 = 0 := by nlinarith
      have hxn : ((e α.center) 0 - 2 * ((n : ℝ) - 1) * b) ^ 2 = 0 := by nlinarith
      have h0 : (e α.center) 0 = 0 := sq_eq_zero_iff.mp hx0
      have hn' : (e α.center) 0 - 2 * ((n : ℝ) - 1) * b = 0 := sq_eq_zero_iff.mp hxn
      nlinarith
  rw [hα_y] at hsq0 hsqn
  have hα_x : (e α.center) 0 = ((n : ℝ) - 1) * b := by
    have hx_diff_sq : ((e α.center) 0) ^ 2 = ((e α.center) 0 - 2 * ((n : ℝ) - 1) * b) ^ 2 := by
      linarith
    have hspan_pos : 0 < 2 * ((n : ℝ) - 1) * b := by nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx_diff_sq with hsame | hopp
    · linarith
    · linarith
  have heC : e C = AffineMap.lineMap (e α.center) (e (β ⟨0, by omega⟩).center) (a / (a + b)) := by
    rw [hC.eq_lineMap, AffineMap.lineMap_apply, AffineMap.lineMap_apply, e.map_vadd, map_smul,
      e.map_vsub, ha, hrad]
  have heB :
      e B = AffineMap.lineMap (e α.center) (e (β ⟨n - 1, by omega⟩).center) (a / (a + b)) := by
    rw [hB.eq_lineMap, AffineMap.lineMap_apply, AffineMap.lineMap_apply, e.map_vadd, map_smul,
      e.map_vsub, ha, hrad]
  have heC0 : (e C) 0 = (b * (e α.center) 0 + a * (e (β ⟨0, by omega⟩).center) 0) / (a + b) := by
    rw [heC, AffineMap.lineMap_apply]
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, vsub_eq_sub, PiLp.sub_apply,
      smul_eq_mul]
    field_simp [hsum_pos.ne']
    ring
  have heC1 : (e C) 1 = 2 * a * b / (a + b) := by
    rw [heC, AffineMap.lineMap_apply]
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, vsub_eq_sub, PiLp.sub_apply, hα_y,
      hc0_1, smul_eq_mul]
    field_simp [hsum_pos.ne']
    ring
  have heB0 :
      (e B) 0 = (b * (e α.center) 0 + a * (e (β ⟨n - 1, by omega⟩).center) 0) / (a + b) := by
    rw [heB, AffineMap.lineMap_apply]
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, vsub_eq_sub, PiLp.sub_apply,
      smul_eq_mul]
    field_simp [hsum_pos.ne']
    ring
  have heB1 : (e B) 1 = 2 * a * b / (a + b) := by
    rw [heB, AffineMap.lineMap_apply]
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, vsub_eq_sub, PiLp.sub_apply, hα_y,
      hcn_1, smul_eq_mul]
    field_simp [hsum_pos.ne']
    ring
  obtain ⟨hfB0, hfB1⟩ := hfoot_e B
  have hdAB : dist (footOfPerp s hs.nonempty B) B = 2 * a * b / (a + b) := by
    rw [← e.dist_map, EuclideanSpace.dist_eq, Fin.sum_univ_two, hfB0, hfB1, heB1, Real.dist_eq,
      Real.dist_eq, sq_abs, sq_abs, sub_self, zero_pow two_ne_zero, zero_add, zero_sub, neg_sq,
      Real.sqrt_sq (by positivity)]
  have hdBC : dist B C = 2 * ((n : ℝ) - 1) * a * b / (a + b) := by
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hBC0 : (e B) 0 - (e C) 0 = 2 * ((n : ℝ) - 1) * a * b / (a + b) := by
      rw [heB0, heC0, hcn_0, hc0_0]
      field_simp [hsum_pos.ne']
      ring
    rw [← e.dist_map, EuclideanSpace.dist_eq, Fin.sum_univ_two, heB1, heC1, Real.dist_eq,
      Real.dist_eq, sq_abs, sq_abs, sub_self, zero_pow two_ne_zero, add_zero, hBC0,
      Real.sqrt_sq (by positivity)]
  dsimp only
  rw [hrad ⟨0, by omega⟩]
  exact ⟨hb_pos, hratio, hdAB, hdBC⟩

/-- **Theorem 2(i)** (`arxiv_square.tex`, lines 237–244): Let `β₁, …, βₙ` (`n ≥ 2`) be congruent
circles on a line `s`. If a circle `α` of radius `a` touches `s` and touches `β₁` and `βₙ`
externally at `C` and `B`, respectively, and `A` is the foot of the perpendicular from `B` to `s`,
then `(n - 1) * dist A B = dist B C`. -/
theorem theorem_2_i (hdim : Module.finrank ℝ V = 2)
    {s : AffineSubspace ℝ P} {hs : IsLine s} [FiniteDimensional ℝ s.direction]
    {n : ℕ} (hn : 2 ≤ n) {β : Fin n → EuclideanGeometry.Sphere P}
    (hchain : CongruentCirclesOnLine s hs β)
    {α : EuclideanGeometry.Sphere P} {a : ℝ} (ha : α.radius = a)
    (htan_s : LineTangentToCircle s hs α)
    {B C : P}
    (hC : ExternallyTangentCirclesAt α (β ⟨0, by omega⟩) C)
    (hB : ExternallyTangentCirclesAt α (β ⟨n - 1, by omega⟩) B) :
    let A := footOfPerp s hs.nonempty B
    ((n : ℝ) - 1) * dist A B = dist B C := by
  obtain ⟨_, _, hdAB, hdBC⟩ := theorem_2_lengths_formula hdim hn hchain ha htan_s hC hB
  dsimp only at hdAB hdBC ⊢
  rw [hdAB, hdBC]
  ring

/-- **Theorem 2(ii)** (`arxiv_square.tex`, lines 237–244): Under the hypotheses of Theorem 2,
`2 * a = ((n - 1)^2 + 4) * dist A B / 4`. -/
theorem theorem_2_ii (hdim : Module.finrank ℝ V = 2)
    {s : AffineSubspace ℝ P} {hs : IsLine s} [FiniteDimensional ℝ s.direction]
    {n : ℕ} (hn : 2 ≤ n) {β : Fin n → EuclideanGeometry.Sphere P}
    (hchain : CongruentCirclesOnLine s hs β)
    {α : EuclideanGeometry.Sphere P} {a : ℝ} (ha : α.radius = a)
    (htan_s : LineTangentToCircle s hs α)
    {B C : P}
    (hC : ExternallyTangentCirclesAt α (β ⟨0, by omega⟩) C)
    (hB : ExternallyTangentCirclesAt α (β ⟨n - 1, by omega⟩) B) :
    let A := footOfPerp s hs.nonempty B
    2 * a = (((n : ℝ) - 1) ^ 2 + 4) * dist A B / 4 := by
  obtain ⟨hb_pos, hratio, hdAB, _⟩ := theorem_2_lengths_formula hdim hn hchain ha htan_s hC hB
  dsimp only at hratio hdAB ⊢
  set b := (β ⟨0, by omega⟩).radius
  have ha_pos : 0 < a := ha ▸ htan_s.radius_pos
  have hsum_pos : 0 < a + b := add_pos ha_pos hb_pos
  rw [hdAB]
  field_simp [hsum_pos.ne']
  nlinarith

/-- **Theorem 2** (`arxiv_square.tex`, lines 237–244): Joint statement of parts `(i)` and `(ii)`
for a circle `α` touching `s` and touching the end circles `β₁` and `βₙ` externally. -/
theorem theorem_2 (hdim : Module.finrank ℝ V = 2)
    {s : AffineSubspace ℝ P} {hs : IsLine s} [FiniteDimensional ℝ s.direction]
    {n : ℕ} (hn : 2 ≤ n) {β : Fin n → EuclideanGeometry.Sphere P}
    (hchain : CongruentCirclesOnLine s hs β)
    {α : EuclideanGeometry.Sphere P} {a : ℝ} (ha : α.radius = a)
    (htan_s : LineTangentToCircle s hs α)
    {B C : P}
    (hC : ExternallyTangentCirclesAt α (β ⟨0, by omega⟩) C)
    (hB : ExternallyTangentCirclesAt α (β ⟨n - 1, by omega⟩) B) :
    let A := footOfPerp s hs.nonempty B
    ((n : ℝ) - 1) * dist A B = dist B C ∧ 2 * a = (((n : ℝ) - 1) ^ 2 + 4) * dist A B / 4 :=
  ⟨theorem_2_i hdim hn hchain ha htan_s hC hB, theorem_2_ii hdim hn hchain ha htan_s hC hB⟩

end Theorem2

section NonVacuityWitnesses

private lemma dist_euclid2 (x₁ y₁ x₂ y₂ r : ℝ) (hr : 0 ≤ r)
    (h : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = r ^ 2) :
    dist (WithLp.toLp 2 ![x₁, y₁]) (WithLp.toLp 2 ![x₂, y₂]) = r := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [h, Real.sqrt_sq hr]

/-- The first coordinate axis `y = 0` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def xAxisLine : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  AffineSubspace.mk' (WithLp.toLp 2 ![0, 0])
    (Submodule.span ℝ {WithLp.toLp 2 ![1, 0]})

/-- `xAxisLine` is a one-dimensional affine line in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isLine_xAxisLine : IsLine xAxisLine := by
  refine ⟨⟨WithLp.toLp 2 ![0, 0], AffineSubspace.self_mem_mk' _ _⟩, ?_⟩
  rw [xAxisLine, AffineSubspace.direction_mk']
  exact finrank_span_singleton (by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp at h0)

/-- Characterization of membership in `xAxisLine`. -/
@[simp]
theorem mem_xAxisLine_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ xAxisLine ↔ p 1 = 0 := by
  rw [xAxisLine, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    simp at h1
    linarith
  · intro hp1
    refine ⟨p 0, ?_⟩
    ext i
    fin_cases i <;> simp [hp1]

/-- Foot of the perpendicular from `p` onto `xAxisLine`. -/
@[simp]
theorem footOfPerp_xAxisLine (p : EuclideanSpace ℝ (Fin 2)) :
    footOfPerp xAxisLine isLine_xAxisLine.nonempty p = WithLp.toLp 2 ![p 0, 0] := by
  symm
  rw [eq_footOfPerp_iff isLine_xAxisLine.nonempty]
  refine ⟨(mem_xAxisLine_iff _).mpr rfl, ?_⟩
  rw [xAxisLine, AffineSubspace.direction_mk', Submodule.mem_orthogonal]
  intro u hu
  rw [Submodule.mem_span_singleton] at hu
  rcases hu with ⟨c, rfl⟩
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp

/-- **Joint non-vacuity witness for Problem 1** (Figure 1): Two unit circles centered
at `(-1, 1)` and `(1, 1)` above the `x`-axis `xAxisLine` admit the inscribed square with vertices
`A = (1/5, 0)`, `B = (1/5, 2/5)`, `C = (-1/5, 2/5)`, `D = (-1/5, 0)`, satisfying
`2 * 1 = 5 * (2/5)`. -/
theorem exists_problem_1_witness :
    ∃ (α₁ α₂ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
      (A B C D : EuclideanSpace ℝ (Fin 2)),
      IsCurvilinearTriangleConfig xAxisLine isLine_xAxisLine α₁ α₂ 1 ∧
      IsSquare A B C D ∧
      D ∈ xAxisLine ∧ A ∈ xAxisLine ∧
      C ∈ α₁ ∧ B ∈ α₂ ∧
      InCurvilinearTriangle xAxisLine isLine_xAxisLine α₁ α₂ B ∧
      2 * (1 : ℝ) = 5 * dist A B := by
  let α₁ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) :=
    ⟨WithLp.toLp 2 ![-1, 1], 1⟩
  let α₂ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) :=
    ⟨WithLp.toLp 2 ![1, 1], 1⟩
  let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 5, 0]
  let B : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 5, 2 / 5]
  let C : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 / 5), 2 / 5]
  let D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 / 5), 0]
  have hcfg : IsCurvilinearTriangleConfig xAxisLine isLine_xAxisLine α₁ α₂ 1 :=
    { radius_pos := zero_lt_one
      radius_left := rfl
      radius_right := rfl
      circles_tangent := ⟨zero_lt_one, zero_lt_one, by
        have hd := dist_euclid2 (-1) 1 1 1 2 (by norm_num) (by norm_num)
        dsimp only [α₁, α₂]
        linarith⟩
      tangent_left := ⟨zero_lt_one, by
        rw [footOfPerp_xAxisLine]
        exact dist_euclid2 (-1) 1 (-1) 0 1 (by norm_num) (by norm_num)⟩
      tangent_right := ⟨zero_lt_one, by
        rw [footOfPerp_xAxisLine]
        exact dist_euclid2 1 1 1 0 1 (by norm_num) (by norm_num)⟩
      same_side := by
        rw [onSameSideOfLine_iff, mem_xAxisLine_iff, mem_xAxisLine_iff, footOfPerp_xAxisLine,
          footOfPerp_xAxisLine, PiLp.inner_apply, Fin.sum_univ_two]
        norm_num [α₁, α₂] }
  have hsq : IsSquare A B C D :=
    { ne_ab := by
        intro h
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
        norm_num [A, B] at h1
      side_ab_ad := by
        rw [dist_euclid2 (1 / 5) 0 (1 / 5) (2 / 5) (2 / 5) (by norm_num) (by norm_num),
          dist_euclid2 (1 / 5) 0 (-(1 / 5)) 0 (2 / 5) (by norm_num) (by norm_num)]
      orth_ab_ad := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        norm_num [A, B, D]
      c_vsub_a_eq := by
        ext i
        fin_cases i <;> norm_num [A, B, C, D] }
  have hD : D ∈ xAxisLine := (mem_xAxisLine_iff D).mpr (by norm_num [D])
  have hA : A ∈ xAxisLine := (mem_xAxisLine_iff A).mpr (by norm_num [A])
  have hC : C ∈ α₁ := by
    rw [EuclideanGeometry.mem_sphere]
    exact dist_euclid2 (-(1 / 5)) (2 / 5) (-1) 1 1 (by norm_num) (by norm_num)
  have hB : B ∈ α₂ := by
    rw [EuclideanGeometry.mem_sphere]
    exact dist_euclid2 (1 / 5) (2 / 5) 1 1 1 (by norm_num) (by norm_num)
  have hB_tri : InCurvilinearTriangle xAxisLine isLine_xAxisLine α₁ α₂ B :=
    { above_base := by
        rw [footOfPerp_xAxisLine, PiLp.inner_apply, Fin.sum_univ_two]
        norm_num [B, α₁]
      below_centers := by
        rw [footOfPerp_xAxisLine, PiLp.inner_apply, Fin.sum_univ_two]
        norm_num [B, α₁]
      right_of_left_center := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        norm_num [B, α₁, α₂]
      left_of_right_center := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        norm_num [B, α₁, α₂]
      outside_left_disk := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
        have h : (1 : ℝ) ≤ Real.sqrt ((1 / 5 - -1) ^ 2 + (2 / 5 - 1) ^ 2) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by norm_num)
        simpa [B, α₁] using h
      outside_right_disk := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
        have h : (1 : ℝ) ≤ Real.sqrt ((1 / 5 - 1) ^ 2 + (2 / 5 - 1) ^ 2) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by norm_num)
        simpa [B, α₂] using h }
  exact ⟨α₁, α₂, A, B, C, D, hcfg, hsq, hD, hA, hC, hB, hB_tri,
    problem_1 (by simp) hcfg hsq hD hA hC hB hB_tri⟩

/-- **Joint non-vacuity witness for Theorem 1 (`n = 5`, Figure 2)**: Five unit circles centered at
`(-4, 1), (-2, 1), (0, 1), (2, 1), (4, 1)` along `xAxisLine` lie inside the curvilinear triangle
formed by circles `α₁, α₂` of radius `a = (√5 + 1)^2` and satisfy all hypotheses and conclusions of
Theorem 1. -/
theorem exists_theorem_1_witness_n5 :
    ∃ (α₁ α₂ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
      (β : Fin 5 → EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
      (B C : EuclideanSpace ℝ (Fin 2)),
      let a : ℝ := (Real.sqrt 5 + 1) ^ 2
      IsCurvilinearTriangleConfig xAxisLine isLine_xAxisLine α₁ α₂ a ∧
      CongruentCirclesOnLine xAxisLine isLine_xAxisLine β ∧
      (∀ i : Fin 5, CircleInCurvilinearTriangle xAxisLine isLine_xAxisLine α₁ α₂ (β i)) ∧
      ExternallyTangentCirclesAt α₁ (β 0) C ∧
      ExternallyTangentCirclesAt α₂ (β 4) B ∧
      let A := footOfPerp xAxisLine isLine_xAxisLine.nonempty B
      (5 : ℝ) * dist A B = dist B C ∧ 2 * a = ((Real.sqrt 5 + 1) ^ 2 + 1) * dist A B := by
  let a : ℝ := (Real.sqrt 5 + 1) ^ 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have ha_val : a = 6 + 2 * Real.sqrt 5 := by
    dsimp [a]
    linear_combination hsq5
  have ha_pos : 0 < a := by positivity
  have ha_gt6 : 6 < a := by linarith
  let α₁ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![-a, a], a⟩
  let α₂ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![a, a], a⟩
  let β : Fin 5 → EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ ⟨WithLp.toLp 2 ![2 * (i : ℝ) - 4, 1], 1⟩
  let C : EuclideanSpace ℝ (Fin 2) :=
    AffineMap.lineMap α₁.center (β 0).center (a / (a + 1))
  let B : EuclideanSpace ℝ (Fin 2) :=
    AffineMap.lineMap α₂.center (β 4).center (a / (a + 1))
  have hcfg : IsCurvilinearTriangleConfig xAxisLine isLine_xAxisLine α₁ α₂ a :=
    { radius_pos := ha_pos
      radius_left := rfl
      radius_right := rfl
      circles_tangent := ⟨ha_pos, ha_pos,
        dist_euclid2 (-a) a a a (a + a) (by positivity) (by ring)⟩
      tangent_left := ⟨ha_pos, by
        rw [footOfPerp_xAxisLine]
        exact dist_euclid2 (-a) a (-a) 0 a ha_pos.le (by ring)⟩
      tangent_right := ⟨ha_pos, by
        rw [footOfPerp_xAxisLine]
        exact dist_euclid2 a a a 0 a ha_pos.le (by ring)⟩
      same_side := by
        rw [onSameSideOfLine_iff, mem_xAxisLine_iff, mem_xAxisLine_iff, footOfPerp_xAxisLine,
          footOfPerp_xAxisLine, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [α₁, α₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          vsub_eq_sub, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, sub_self, sub_zero]
        exact ⟨ha_pos.ne', ha_pos.ne', by nlinarith⟩ }
  have hchain : CongruentCirclesOnLine xAxisLine isLine_xAxisLine β :=
    { same_radius := ⟨1, zero_lt_one, fun _ ↦ rfl⟩
      tangent_line := fun i ↦ ⟨zero_lt_one, by
        rw [footOfPerp_xAxisLine]
        exact dist_euclid2 (2 * (i : ℝ) - 4) 1 (2 * (i : ℝ) - 4) 0 1 zero_le_one (by ring)⟩
      same_side := fun i j ↦ by
        rw [onSameSideOfLine_iff, mem_xAxisLine_iff, mem_xAxisLine_iff, footOfPerp_xAxisLine,
          footOfPerp_xAxisLine, PiLp.inner_apply, Fin.sum_univ_two]
        norm_num [β]
      chain_tangent := fun i hi ↦ ⟨zero_lt_one, zero_lt_one,
        dist_euclid2 (2 * (i : ℝ) - 4) 1 (2 * ((i + 1 : ℕ) : ℝ) - 4) 1 (1 + 1)
          (by norm_num) (by push_cast; ring)⟩
      no_backtrack := fun i hi heq ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
        simp only [β, Matrix.cons_val_zero, Nat.cast_add, Nat.cast_ofNat] at h0
        linarith }
  have hbase_sq : (a - 4) ^ 2 + (a - 1) ^ 2 = (a + 1) ^ 2 := by
    rw [ha_val]
    linear_combination 4 * hsq5
  have hin : ∀ i : Fin 5, CircleInCurvilinearTriangle xAxisLine isLine_xAxisLine α₁ α₂ (β i) := by
    intro i
    refine ⟨zero_lt_one, fun p hp ↦ ?_⟩
    have hp_dist : dist p (β i).center = 1 := EuclideanGeometry.mem_sphere.mp hp
    have hp' := hp_dist
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two] at hp'
    have hsq1 := congrArg (fun x : ℝ ↦ x ^ 2) hp'
    dsimp only at hsq1
    rw [Real.sq_sqrt (by positivity), Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at hsq1
    simp only [β, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsq1
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    have hi4 : (i : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hx_diff_sq : (p 0 - (2 * (i : ℝ) - 4)) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 1 - 1)]
    have hy_diff_sq : (p 1 - 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 0 - (2 * (i : ℝ) - 4))]
    have hp0_lo : -5 ≤ p 0 := by nlinarith
    have hp0_hi : p 0 ≤ 5 := by nlinarith
    have hp1_lo : 0 ≤ p 1 := by nlinarith
    have hp1_hi : p 1 ≤ 2 := by nlinarith
    have hc_left : a + 1 ≤ dist α₁.center (β i).center := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
      simp only [α₁, β, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hsq_ge : (a + 1) ^ 2 ≤ (-a - (2 * (i : ℝ) - 4)) ^ 2 + (a - 1) ^ 2 := by
        nlinarith [sq_nonneg (2 * (i : ℝ))]
      have hroot := Real.sqrt_le_sqrt hsq_ge
      rwa [Real.sqrt_sq (by positivity)] at hroot
    have hc_right : a + 1 ≤ dist α₂.center (β i).center := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
      simp only [α₂, β, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hsq_ge : (a + 1) ^ 2 ≤ (a - (2 * (i : ℝ) - 4)) ^ 2 + (a - 1) ^ 2 := by
        nlinarith [sq_nonneg (8 - 2 * (i : ℝ))]
      have hroot := Real.sqrt_le_sqrt hsq_ge
      rwa [Real.sqrt_sq (by positivity)] at hroot
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [footOfPerp_xAxisLine, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [α₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        vsub_eq_sub, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, sub_self, sub_zero]
      have hprod : 0 ≤ a * p 1 := mul_nonneg ha_pos.le hp1_lo
      linarith
    · rw [footOfPerp_xAxisLine, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [α₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        vsub_eq_sub, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, sub_self, sub_zero]
      have hmul : a * p 1 ≤ a * a := mul_le_mul_of_nonneg_left (by linarith) ha_pos.le
      linarith
    · rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [α₁, α₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        vsub_eq_sub, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, sub_self]
      have hprod : 0 ≤ (a - -a) * (p 0 - -a) := mul_nonneg (by linarith) (by linarith)
      linarith
    · rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [α₁, α₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        vsub_eq_sub, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, sub_self]
      have hprod : 0 ≤ (-a - a) * (p 0 - a) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      linarith
    · have htri := dist_triangle α₁.center p (β i).center
      rw [dist_comm α₁.center p, hp_dist] at htri
      linarith
    · have htri := dist_triangle α₂.center p (β i).center
      rw [dist_comm α₂.center p, hp_dist] at htri
      linarith
  have hd_left : dist α₁.center (β 0).center = a + 1 := by
    refine dist_euclid2 (-a) a (2 * ((0 : Fin 5) : ℝ) - 4) 1 (a + 1) (by positivity) ?_
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, mul_zero, zero_sub]
    rw [ha_val]
    linear_combination 4 * hsq5
  have hd_right : dist α₂.center (β 4).center = a + 1 := by
    refine dist_euclid2 a a (2 * ((4 : Fin 5) : ℝ) - 4) 1 (a + 1) (by positivity) ?_
    simp only [Fin.coe_ofNat_eq_mod, Nat.mod_succ, Nat.cast_ofNat]
    rw [ha_val]
    linear_combination 4 * hsq5
  have hsum_pos : 0 < a + 1 := by positivity
  have hscale : a / (a + 1) - 1 = -(1 / (a + 1)) := by
    field_simp [hsum_pos.ne']
    ring
  have hC : ExternallyTangentCirclesAt α₁ (β 0) C :=
    { tangent := ⟨ha_pos, zero_lt_one, hd_left⟩
      mem_left := by
        rw [EuclideanGeometry.mem_sphere, dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2))]
        dsimp only [C]
        rw [AffineMap.lineMap_apply, vadd_vsub, norm_smul,
          Real.norm_of_nonneg (div_nonneg ha_pos.le hsum_pos.le),
          ← dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)), dist_comm, hd_left]
        dsimp only [α₁]
        field_simp [hsum_pos.ne']
      mem_right := by
        rw [EuclideanGeometry.mem_sphere, dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2))]
        have hv : C -ᵥ (β 0).center = (-(1 / (a + 1))) • ((β 0).center -ᵥ α₁.center) := by
          dsimp only [C]
          rw [AffineMap.lineMap_apply, ← vsub_sub_vsub_cancel_right _ (β 0).center α₁.center,
            vadd_vsub]
          nth_rw 2 [← one_smul ℝ ((β 0).center -ᵥ α₁.center)]
          rw [← sub_smul, hscale]
        rw [hv, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (one_div_pos.mpr hsum_pos),
          ← dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)), dist_comm, hd_left]
        dsimp only [β]
        field_simp [hsum_pos.ne'] }
  have hB : ExternallyTangentCirclesAt α₂ (β 4) B :=
    { tangent := ⟨ha_pos, zero_lt_one, hd_right⟩
      mem_left := by
        rw [EuclideanGeometry.mem_sphere, dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2))]
        dsimp only [B]
        rw [AffineMap.lineMap_apply, vadd_vsub, norm_smul,
          Real.norm_of_nonneg (div_nonneg ha_pos.le hsum_pos.le),
          ← dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)), dist_comm, hd_right]
        dsimp only [α₂]
        field_simp [hsum_pos.ne']
      mem_right := by
        rw [EuclideanGeometry.mem_sphere, dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2))]
        have hv : B -ᵥ (β 4).center = (-(1 / (a + 1))) • ((β 4).center -ᵥ α₂.center) := by
          dsimp only [B]
          rw [AffineMap.lineMap_apply, ← vsub_sub_vsub_cancel_right _ (β 4).center α₂.center,
            vadd_vsub]
          nth_rw 2 [← one_smul ℝ ((β 4).center -ᵥ α₂.center)]
          rw [← sub_smul, hscale]
        rw [hv, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (one_div_pos.mpr hsum_pos),
          ← dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)), dist_comm, hd_right]
        dsimp only [β]
        field_simp [hsum_pos.ne'] }
  have hthm := theorem_1 (by simp) hcfg (by omega : 1 ≤ 5) hchain hin hC hB
  refine ⟨α₁, α₂, β, B, C, hcfg, hchain, hin, hC, hB, ?_⟩
  dsimp only [a] at hthm ⊢
  norm_num at hthm ⊢
  exact hthm

/-- **Joint non-vacuity witness for Theorem 2 (`n = 4`, Figure 3)**: Four congruent circles of
radius `b = 4` centered at `(0, 4), (8, 4), (16, 4), (24, 4)` along the `x`-axis `xAxisLine` and
the circle `α` of radius `a = 9` centered at `(12, 9)` satisfy all hypotheses and conclusions of
Theorem 2 (`3 * |AB| = |BC|` and `18 = 13 * |AB| / 4`). -/
theorem exists_theorem_2_witness_n4 :
    ∃ (β : Fin 4 → EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
      (α : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
      (B C : EuclideanSpace ℝ (Fin 2)),
      CongruentCirclesOnLine xAxisLine isLine_xAxisLine β ∧
      α.radius = 9 ∧
      LineTangentToCircle xAxisLine isLine_xAxisLine α ∧
      ExternallyTangentCirclesAt α (β 0) C ∧
      ExternallyTangentCirclesAt α (β 3) B ∧
      let A := footOfPerp xAxisLine isLine_xAxisLine.nonempty B
      ((4 : ℝ) - 1) * dist A B = dist B C ∧
      2 * (9 : ℝ) = (((4 : ℝ) - 1) ^ 2 + 4) * dist A B / 4 := by
  let β : Fin 4 → EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ ⟨WithLp.toLp 2 ![8 * (i : ℝ), 4], 4⟩
  let α : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) :=
    ⟨WithLp.toLp 2 ![12, 9], 9⟩
  let C : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![48 / 13, 72 / 13]
  let B : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![264 / 13, 72 / 13]
  have hβ0_c : (β 0).center = WithLp.toLp 2 ![0, 4] := by
    ext j; fin_cases j <;> norm_num [β]
  have hβ3_c : (β 3).center = WithLp.toLp 2 ![24, 4] := by
    ext j; fin_cases j <;> norm_num [β]
  have hchain : CongruentCirclesOnLine xAxisLine isLine_xAxisLine β :=
    { same_radius := ⟨4, by norm_num, fun _ ↦ rfl⟩
      tangent_line := fun i ↦ ⟨by norm_num, by
        rw [footOfPerp_xAxisLine]
        exact dist_euclid2 (8 * (i : ℝ)) 4 (8 * (i : ℝ)) 0 4 (by norm_num) (by ring)⟩
      same_side := fun i j ↦ by
        rw [onSameSideOfLine_iff, mem_xAxisLine_iff, mem_xAxisLine_iff, footOfPerp_xAxisLine,
          footOfPerp_xAxisLine, PiLp.inner_apply, Fin.sum_univ_two]
        norm_num [β]
      chain_tangent := fun i hi ↦ ⟨by norm_num, by norm_num, by
        have hd := dist_euclid2 (8 * (i : ℝ)) 4 (8 * ((i + 1 : ℕ) : ℝ)) 4 8
          (by norm_num) (by push_cast; ring)
        dsimp only [β]
        linarith⟩
      no_backtrack := fun i hi heq ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
        simp only [β, Matrix.cons_val_zero, Nat.cast_add, Nat.cast_ofNat] at h0
        linarith }
  have htan_s : LineTangentToCircle xAxisLine isLine_xAxisLine α :=
    ⟨by norm_num, by
      rw [footOfPerp_xAxisLine]
      exact dist_euclid2 12 9 12 0 9 (by norm_num) (by norm_num)⟩
  have hC : ExternallyTangentCirclesAt α (β 0) C :=
    { tangent := ⟨by norm_num, by norm_num, by
        rw [hβ0_c]
        have hd := dist_euclid2 12 9 0 4 13 (by norm_num) (by norm_num)
        dsimp only [α, β]
        linarith⟩
      mem_left := by
        rw [EuclideanGeometry.mem_sphere]
        dsimp only [C, α]
        have h : (48 / 13 - 12 : ℝ) ^ 2 + (72 / 13 - 9) ^ 2 = 9 ^ 2 := by norm_num
        exact dist_euclid2 (48 / 13) (72 / 13) 12 9 9 (by norm_num) h
      mem_right := by
        rw [EuclideanGeometry.mem_sphere, hβ0_c]
        dsimp only [C, β]
        have h : (48 / 13 - 0 : ℝ) ^ 2 + (72 / 13 - 4) ^ 2 = 4 ^ 2 := by norm_num
        exact dist_euclid2 (48 / 13) (72 / 13) 0 4 4 (by norm_num) h }
  have hB : ExternallyTangentCirclesAt α (β 3) B :=
    { tangent := ⟨by norm_num, by norm_num, by
        rw [hβ3_c]
        have hd := dist_euclid2 12 9 24 4 13 (by norm_num) (by norm_num)
        dsimp only [α, β]
        linarith⟩
      mem_left := by
        rw [EuclideanGeometry.mem_sphere]
        dsimp only [B, α]
        have h : (264 / 13 - 12 : ℝ) ^ 2 + (72 / 13 - 9) ^ 2 = 9 ^ 2 := by norm_num
        exact dist_euclid2 (264 / 13) (72 / 13) 12 9 9 (by norm_num) h
      mem_right := by
        rw [EuclideanGeometry.mem_sphere, hβ3_c]
        dsimp only [B, β]
        have h : (264 / 13 - 24 : ℝ) ^ 2 + (72 / 13 - 4) ^ 2 = 4 ^ 2 := by norm_num
        exact dist_euclid2 (264 / 13) (72 / 13) 24 4 4 (by norm_num) h }
  exact ⟨β, α, B, C, hchain, rfl, htan_s, hC, hB,
    theorem_2 (by simp) (by omega : 2 ≤ 4) hchain rfl htan_s hC hB⟩

end NonVacuityWitnesses

end Papers.arxiv_1802_07288

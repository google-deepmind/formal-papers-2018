module

public import Papers.arxiv_1802_05560.Hypersurface
public import Papers.arxiv_1802_05560.ProperExtension
public import Papers.arxiv_1802_05560.TubularUniqueness

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Order.Interval.Set.Basic

/-!
# Compactness Sharpness Counterexample for Theorem 1 (`arXiv:1802.05560v1`)

Genuine-carrier formal counterexample showing that the compactness hypothesis `IsCompact S` cannot
be omitted from global Theorem 1 in R. Duduchava, E. Shargorodsky, and G. Tephnadze,
*Extension of the unit normal vector field from a hypersurface*, `arXiv:1802.05560v1`:

- **Connected non-compact $C^\infty$ hypersurface without a global normal tube
  (`cubicLoopSurface`)**: the smooth cubic loop
  $\{x \in \Omega \mid x_2^2 - x_1^2(1 - x_1) = 0\}$ on the bounded
  connected punctured rectangle $\Omega = ((0, 2) \times (-2, 2)) \setminus \{(2/3, 0)\}$ is a
  connected, bounded, $C^\infty$ (`⊤`) non-compact implicit hypersurface
  (`cubicLoopSurface_isImplicitHypersurface`). Yet for every uniform radius $\varepsilon > 0$,
  normal rays from the upper and lower branches intersect inside `normalTube cubicLoopSurface ν ε`
  (`cubicLoopSurface_normalTube_collision`), so `cubicLoopSurface` admits no proper extension
  (`cubicLoopSurface_no_properExtension_on_normalTube`) and no eikonal boundary value solution
  (`cubicLoopSurface_no_eikonalBVP_on_normalTube`) on any open neighborhood $W \supseteq
  \mathrm{normalTube}\,\mathrm{cubicLoopSurface}\,\nu\,\varepsilon$.

Adapted from the public-domain (CC0 1.0) preprint: R. Duduchava, E. Shargorodsky, and
G. Tephnadze, *Extension of the unit normal vector field from a hypersurface*, arXiv:1802.05560v1
(2018), https://arxiv.org/abs/1802.05560.

## Main declarations

- `Papers.arxiv_1802_05560.cubicLoopPsi`, `Papers.arxiv_1802_05560.cubicLoopPsi_def`,
  `Papers.arxiv_1802_05560.cubicLoopOmega`, `Papers.arxiv_1802_05560.cubicLoopOmega_def`,
  `Papers.arxiv_1802_05560.cubicLoopSurface`, `Papers.arxiv_1802_05560.cubicLoopSurface_def`:
  defining polynomial, bounded punctured open domain, and connected non-compact $C^\infty$
  implicit hypersurface.
- `Papers.arxiv_1802_05560.cubicLoopSurface_isImplicitHypersurface`: proves
  `IsImplicitHypersurface 2 ⊤ cubicLoopSurface ∧ IsConnected cubicLoopSurface ∧
  ¬ IsCompact cubicLoopSurface`.
- `Papers.arxiv_1802_05560.cubicLoopSurface_normalTube_collision`,
  `Papers.arxiv_1802_05560.cubicLoopSurface_no_properExtension_on_normalTube`,
  `Papers.arxiv_1802_05560.cubicLoopSurface_no_eikonalBVP_on_normalTube`: proves that for
  every $\varepsilon > 0$ no open $W \supseteq \mathrm{normalTube}\,S\,\nu\,\varepsilon$ supports
  a proper extension or eikonal BVP solution.

## Source correspondence

- Theorem 1 compactness sharpness ($C^\infty$ non-compact counterexample):
  `Papers.arxiv_1802_05560.cubicLoopSurface_isImplicitHypersurface`,
  `Papers.arxiv_1802_05560.cubicLoopSurface_normalTube_collision`,
  `Papers.arxiv_1802_05560.cubicLoopSurface_no_properExtension_on_normalTube`,
  `Papers.arxiv_1802_05560.cubicLoopSurface_no_eikonalBVP_on_normalTube`.
-/

@[expose] public section

namespace Papers.arxiv_1802_05560

open EuclideanGeometry Filter Function Module Set
open scoped ContDiff RealInnerProductSpace Topology

/-! ### Non-compactness counterexample for global Theorem 1 -/

section NoncompactnessSharpness

/-- Polynomial defining function $\Psi(x_1, x_2) = x_2^2 - x_1^2 (1 - x_1)$ on $\mathbb{R}^2$. -/
noncomputable def cubicLoopPsi (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 1 ^ 2 - x 0 ^ 2 * (1 - x 0)

/-- Unfolding lemma for `cubicLoopPsi`. -/
lemma cubicLoopPsi_def (x : EuclideanSpace ℝ (Fin 2)) :
    cubicLoopPsi x = x 1 ^ 2 - x 0 ^ 2 * (1 - x 0) := rfl

/-- Bounded connected punctured rectangle
$\Omega = ((0, 2) \times (-2, 2)) \setminus \{(2/3, 0)\} \subset \mathbb{R}^2$. -/
def cubicLoopOmega : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Ioo (0 : ℝ) 2 ∧ x 1 ∈ Ioo (-2 : ℝ) 2 ∧ x ≠ WithLp.toLp 2 ![2 / 3, 0]}

/-- Unfolding lemma for `cubicLoopOmega`. -/
lemma cubicLoopOmega_def :
    cubicLoopOmega =
      {x : EuclideanSpace ℝ (Fin 2) |
        x 0 ∈ Ioo (0 : ℝ) 2 ∧ x 1 ∈ Ioo (-2 : ℝ) 2 ∧ x ≠ WithLp.toLp 2 ![2 / 3, 0]} :=
  rfl

/-- Connected, bounded, non-compact $C^\infty$ implicit hypersurface
$\mathcal{S} = \{x \in \Omega \mid x_2^2 - x_1^2(1 - x_1) = 0\} \subset \mathbb{R}^2$. -/
def cubicLoopSurface : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ cubicLoopOmega | cubicLoopPsi x = 0}

/-- Unfolding lemma for `cubicLoopSurface`. -/
lemma cubicLoopSurface_def :
    cubicLoopSurface = {x ∈ cubicLoopOmega | cubicLoopPsi x = 0} := rfl

private lemma contDiff_cubicLoopPsi : ContDiff ℝ ⊤ cubicLoopPsi := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact (p₁.contDiff.pow 2).sub ((p₀.contDiff.pow 2).mul (contDiff_const.sub p₀.contDiff))

private lemma hasGradientAt_cubicLoopPsi (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt cubicLoopPsi
      (WithLp.toLp 2 ![x 0 * (3 * x 0 - 2), 2 * x 1]) x := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hp₁ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2) ((2 * x 1) • p₁) x := by
    refine ((p₁.hasFDerivAt (x := x)).pow 2).congr_fderiv ?_
    ext v; simp [p₁]
  have hp₀_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2) ((2 * x 0) • p₀) x := by
    refine ((p₀.hasFDerivAt (x := x)).pow 2).congr_fderiv ?_
    ext v; simp [p₀]
  have hp₀_cu :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 3) ((3 * x 0 ^ 2) • p₀) x := by
    refine ((p₀.hasFDerivAt (x := x)).pow 3).congr_fderiv ?_
    ext v; simp [p₀]
  have hfd : HasFDerivAt cubicLoopPsi
      (((2 * x 1) • p₁ - (2 * x 0) • p₀) + (3 * x 0 ^ 2) • p₀) x := by
    refine ((hp₁.fun_sub hp₀_sq).fun_add hp₀_cu).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [cubicLoopPsi_def]; ring
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hfd.congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, p₀, p₁, PiLp.proj_apply,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma gradient_cubicLoopPsi (x : EuclideanSpace ℝ (Fin 2)) :
    gradient cubicLoopPsi x = WithLp.toLp 2 ![x 0 * (3 * x 0 - 2), 2 * x 1] :=
  (hasGradientAt_cubicLoopPsi x).gradient

private lemma segment_preconnected (a b : EuclideanSpace ℝ (Fin 2)) :
    IsPreconnected ((fun t : ℝ ↦ (1 - t) • a + t • b) '' Icc (0 : ℝ) 1) :=
  isPreconnected_Icc.image _
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn

private lemma segment_mem_cubicLoopOmega {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ cubicLoopOmega) (hb : b ∈ cubicLoopOmega)
    (havoid : (∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * a 0 + t * b 0 ≠ 2 / 3) ∨
      (∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * a 1 + t * b 1 ≠ 0)) :
    (fun t : ℝ ↦ (1 - t) • a + t • b) '' Icc (0 : ℝ) 1 ⊆ cubicLoopOmega := by
  rintro _ ⟨t, ht, rfl⟩
  have h1t : 0 ≤ 1 - t := by linarith [ht.2]
  have h0_lo : 0 < (1 - t) * a 0 + t * b 0 :=
    lt_of_lt_of_le (lt_min ha.1.1 hb.1.1)
      (by nlinarith [ht.1, h1t, min_le_left (a 0) (b 0), min_le_right (a 0) (b 0)])
  have h0_hi : (1 - t) * a 0 + t * b 0 < 2 :=
    lt_of_le_of_lt
      (by nlinarith [ht.1, h1t, le_max_left (a 0) (b 0), le_max_right (a 0) (b 0)])
      (max_lt ha.1.2 hb.1.2)
  have h1_lo : -2 < (1 - t) * a 1 + t * b 1 :=
    lt_of_lt_of_le (lt_min ha.2.1.1 hb.2.1.1)
      (by nlinarith [ht.1, h1t, min_le_left (a 1) (b 1), min_le_right (a 1) (b 1)])
  have h1_hi : (1 - t) * a 1 + t * b 1 < 2 :=
    lt_of_le_of_lt
      (by nlinarith [ht.1, h1t, le_max_left (a 1) (b 1), le_max_right (a 1) (b 1)])
      (max_lt ha.2.1.2 hb.2.1.2)
  refine ⟨⟨h0_lo, h0_hi⟩, ⟨h1_lo, h1_hi⟩, fun hpt ↦ ?_⟩
  rcases havoid with hne0 | hne1
  · exact hne0 t ht (by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hpt)
  · exact hne1 t ht (by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hpt)

private noncomputable def cubicLoopParam (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 - t ^ 2, t * (1 - t ^ 2)]

private lemma cubicLoopSurface_eq_image :
    cubicLoopSurface = cubicLoopParam '' Ioo (-1 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨⟨⟨hx0_pos, _⟩, _, _⟩, hpsi⟩
    have hx0_pos' : 0 < x 0 := hx0_pos
    have hpsi' : x 1 ^ 2 - x 0 ^ 2 * (1 - x 0) = 0 := hpsi
    have hx0_le : x 0 ≤ 1 := by
      have hsq : x 0 ^ 2 * (1 - x 0) = x 1 ^ 2 := by linarith
      have hx0_sq : 0 < x 0 ^ 2 := sq_pos_of_pos hx0_pos'
      nlinarith [sq_nonneg (x 1)]
    let t : ℝ := x 1 / x 0
    have ht_sq : t ^ 2 = 1 - x 0 := by
      have hsq : x 1 ^ 2 = x 0 ^ 2 * (1 - x 0) := by linarith
      dsimp only [t]
      rw [div_pow, hsq]
      field_simp [hx0_pos'.ne']
    have ht_abs_sq : |t| ^ 2 < 1 := by rw [sq_abs, ht_sq]; linarith
    have ht_lt1 : |t| < 1 := by nlinarith [abs_nonneg t]
    obtain ⟨ht_lo, ht_hi⟩ := abs_lt.mp ht_lt1
    refine ⟨t, ⟨ht_lo, ht_hi⟩, ?_⟩
    have h0 : cubicLoopParam t 0 = x 0 := by
      change 1 - t ^ 2 = x 0
      linarith [ht_sq]
    have h1 : cubicLoopParam t 1 = x 1 := by
      change t * (1 - t ^ 2) = x 1
      rw [ht_sq]
      dsimp only [t]
      have hx0_sub : 1 - (1 - x 0) = x 0 := by ring
      rw [hx0_sub, div_mul_cancel₀ _ hx0_pos'.ne']
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · rintro ⟨t, ⟨ht_lo, ht_hi⟩, rfl⟩
    have ht_sq : t ^ 2 < 1 := by nlinarith
    have hx0_pos : 0 < 1 - t ^ 2 := by linarith
    have hx0_le : 1 - t ^ 2 ≤ 1 := by linarith [sq_nonneg t]
    have hx1_abs : |t * (1 - t ^ 2)| < 1 := by
      rw [abs_mul, abs_of_pos hx0_pos]
      have ht_abs : |t| < 1 := abs_lt.mpr ⟨ht_lo, ht_hi⟩
      nlinarith [abs_nonneg t]
    obtain ⟨hx1_lo, hx1_hi⟩ := abs_lt.mp hx1_abs
    have hp0 : cubicLoopParam t 0 = 1 - t ^ 2 := rfl
    have hp1 : cubicLoopParam t 1 = t * (1 - t ^ 2) := rfl
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun hpt ↦ ?_⟩, ?_⟩
    · rw [hp0]; exact hx0_pos
    · rw [hp0]; linarith
    · rw [hp1]; linarith
    · rw [hp1]; linarith
    · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hpt
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hpt
      rw [hp0] at h0
      rw [hp1] at h1
      have h1' : t * (1 - t ^ 2) = 0 := h1
      have h0' : 1 - t ^ 2 = 2 / 3 := h0
      have ht0 : t = 0 := (mul_eq_zero.mp h1').resolve_right hx0_pos.ne'
      rw [ht0] at h0'
      norm_num at h0'
    · rw [cubicLoopPsi_def, hp0, hp1]
      ring

/-- `cubicLoopSurface` is a connected, non-compact, $C^\infty$ (`⊤`) implicit hypersurface in
$\mathbb{R}^2$. -/
theorem cubicLoopSurface_isImplicitHypersurface :
    IsImplicitHypersurface 2 ⊤ cubicLoopSurface ∧
      IsConnected cubicLoopSurface ∧ ¬ IsCompact cubicLoopSurface := by
  let base : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1]
  have hbase0 : base 0 = 1 / 2 := rfl
  have hbase1 : base 1 = 1 := rfl
  have hbase : base ∈ cubicLoopOmega := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun h ↦ ?_⟩
    · rw [hbase0]; norm_num
    · rw [hbase0]; norm_num
    · rw [hbase1]; norm_num
    · rw [hbase1]; norm_num
    · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
      rw [hbase0] at h0
      norm_num at h0
  have hΩ_open : IsOpen cubicLoopOmega := by
    let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
    let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
    have heq : cubicLoopOmega =
        ((p₀ ⁻¹' Ioo (0 : ℝ) 2) ∩ (p₁ ⁻¹' Ioo (-2 : ℝ) 2)) ∩
          ({(WithLp.toLp 2 ![2 / 3, 0] : EuclideanSpace ℝ (Fin 2))}ᶜ) := by
      ext x
      simp only [cubicLoopOmega_def, mem_inter_iff, mem_preimage, mem_compl_iff,
        mem_singleton_iff, mem_ofPred_eq, p₀, p₁, PiLp.proj_apply, and_assoc]
    rw [heq]
    exact ((isOpen_Ioo.preimage p₀.continuous).inter
      (isOpen_Ioo.preimage p₁.continuous)).inter isClosed_singleton.isOpen_compl
  have hΩ_pre : IsPreconnected cubicLoopOmega := by
    refine isPreconnected_of_forall base fun x hx ↦ ?_
    by_cases hx0 : x 0 = 2 / 3
    · have hx1_ne : x 1 ≠ 0 := by
        intro h1
        apply hx.2.2
        ext i; fin_cases i
        · exact hx0
        · exact h1
      let mid : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, x 1]
      have hmid0 : mid 0 = 1 / 2 := rfl
      have hmid1 : mid 1 = x 1 := rfl
      have hmid : mid ∈ cubicLoopOmega := by
        refine ⟨⟨?_, ?_⟩, ?_, fun h ↦ ?_⟩
        · rw [hmid0]; norm_num
        · rw [hmid0]; norm_num
        · rw [hmid1]; exact hx.2.1
        · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
          rw [hmid0] at h0
          norm_num at h0
      let seg1 := (fun t : ℝ ↦ (1 - t) • x + t • mid) '' Icc (0 : ℝ) 1
      let seg2 := (fun t : ℝ ↦ (1 - t) • mid + t • base) '' Icc (0 : ℝ) 1
      have hseg1_sub : seg1 ⊆ cubicLoopOmega :=
        segment_mem_cubicLoopOmega hx hmid (Or.inr fun t _ h ↦ by
          have : (1 - t) * x 1 + t * mid 1 = x 1 := by rw [hmid1]; ring
          exact hx1_ne (this ▸ h))
      have hseg2_sub : seg2 ⊆ cubicLoopOmega :=
        segment_mem_cubicLoopOmega hmid hbase (Or.inl fun t _ h ↦ by
          have : (1 - t) * mid 0 + t * base 0 = 1 / 2 := by rw [hmid0, hbase0]; ring
          rw [this] at h; norm_num at h)
      refine ⟨seg1 ∪ seg2, union_subset hseg1_sub hseg2_sub,
        Or.inr ⟨1, right_mem_Icc.mpr zero_le_one, by simp⟩,
        Or.inl ⟨0, left_mem_Icc.mpr zero_le_one, by simp⟩, ?_⟩
      exact (segment_preconnected x mid).union'
        ⟨mid, ⟨1, right_mem_Icc.mpr zero_le_one, by simp⟩,
          ⟨0, left_mem_Icc.mpr zero_le_one, by simp⟩⟩
        (segment_preconnected mid base)
    · let mid : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0, 1]
      have hmid0 : mid 0 = x 0 := rfl
      have hmid1 : mid 1 = 1 := rfl
      have hmid : mid ∈ cubicLoopOmega := by
        refine ⟨?_, ⟨?_, ?_⟩, fun h ↦ ?_⟩
        · rw [hmid0]; exact hx.1
        · rw [hmid1]; norm_num
        · rw [hmid1]; norm_num
        · have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
          rw [hmid1] at h1
          norm_num at h1
      let seg1 := (fun t : ℝ ↦ (1 - t) • x + t • mid) '' Icc (0 : ℝ) 1
      let seg2 := (fun t : ℝ ↦ (1 - t) • mid + t • base) '' Icc (0 : ℝ) 1
      have hseg1_sub : seg1 ⊆ cubicLoopOmega :=
        segment_mem_cubicLoopOmega hx hmid (Or.inl fun t _ h ↦ by
          have : (1 - t) * x 0 + t * mid 0 = x 0 := by rw [hmid0]; ring
          exact hx0 (this ▸ h))
      have hseg2_sub : seg2 ⊆ cubicLoopOmega :=
        segment_mem_cubicLoopOmega hmid hbase (Or.inr fun t _ h ↦ by
          have : (1 - t) * mid 1 + t * base 1 = 1 := by rw [hmid1, hbase1]; ring
          rw [this] at h; norm_num at h)
      refine ⟨seg1 ∪ seg2, union_subset hseg1_sub hseg2_sub,
        Or.inr ⟨1, right_mem_Icc.mpr zero_le_one, by simp⟩,
        Or.inl ⟨0, left_mem_Icc.mpr zero_le_one, by simp⟩, ?_⟩
      exact (segment_preconnected x mid).union'
        ⟨mid, ⟨1, right_mem_Icc.mpr zero_le_one, by simp⟩,
          ⟨0, left_mem_Icc.mpr zero_le_one, by simp⟩⟩
        (segment_preconnected mid base)
  have hΩ_ne : cubicLoopOmega.Nonempty := ⟨base, hbase⟩
  have hΩ_bdd : Bornology.IsBounded cubicLoopOmega := by
    refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 3)).subset ?_
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    have hx0_sq : x 0 ^ 2 < 4 := by nlinarith [hx.1.1, hx.1.2]
    have hx1_sq : x 1 ^ 2 < 4 := by nlinarith [hx.2.1.1, hx.2.1.2]
    have hsq : ‖x‖ ^ 2 < 9 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      linarith
    nlinarith [norm_nonneg x]
  have hgrad : ∀ t ∈ cubicLoopOmega, gradient cubicLoopPsi t ≠ 0 := by
    intro t ht h0
    have hg0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    have hg1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h0
    rw [gradient_cubicLoopPsi] at hg0 hg1
    change t 0 * (3 * t 0 - 2) = 0 at hg0
    change 2 * t 1 = 0 at hg1
    have ht1 : t 1 = 0 := by linarith
    have ht0_eq : t 0 = 2 / 3 := by
      have hfac := (mul_eq_zero.mp hg0).resolve_left ht.1.1.ne'
      linarith
    apply ht.2.2
    ext i; fin_cases i
    · exact ht0_eq
    · exact ht1
  have hconn : IsConnected cubicLoopSurface := by
    have hcont : Continuous cubicLoopParam :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_const.sub (continuous_pow 2)
        · exact continuous_id.mul (continuous_const.sub (continuous_pow 2)))
    rw [cubicLoopSurface_eq_image]
    exact (isConnected_Ioo (by norm_num : (-1 : ℝ) < 1)).image _ hcont.continuousOn
  have hnot_comp : ¬ IsCompact cubicLoopSurface := by
    intro hcomp
    have hclosed : IsClosed cubicLoopSurface := hcomp.isClosed
    have h0_not_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∉ cubicLoopSurface := by
      intro h0
      have h00 : (0 : EuclideanSpace ℝ (Fin 2)) 0 ∈ Ioo (0 : ℝ) 2 := h0.1.1
      norm_num at h00
    obtain ⟨r, hr_pos, hr_ball⟩ :=
      Metric.isOpen_iff.mp hclosed.isOpen_compl 0 h0_not_mem
    let δ : ℝ := min (1 / 2) (r / 4)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le1 : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_ler : δ ≤ r / 4 := min_le_right _ _
    let t : ℝ := 1 - δ
    have ht_mem : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hx_mem : cubicLoopParam t ∈ cubicLoopSurface := by
      rw [cubicLoopSurface_eq_image]
      exact ⟨t, ht_mem, rfl⟩
    have hx0_val : (cubicLoopParam t) 0 = 1 - t ^ 2 := rfl
    have hx1_val : (cubicLoopParam t) 1 = t * (1 - t ^ 2) := rfl
    have hx0_eq : (cubicLoopParam t) 0 = δ * (2 - δ) := by
      rw [hx0_val]; dsimp only [t]; ring
    have hx0_pos : 0 < (cubicLoopParam t) 0 := by rw [hx0_eq]; nlinarith
    have hx0_le : (cubicLoopParam t) 0 ≤ r / 2 := by rw [hx0_eq]; nlinarith
    have hx1_abs : |(cubicLoopParam t) 1| ≤ r / 2 := by
      have ht_abs : |t| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
      rw [hx1_val, abs_mul, ← hx0_val, abs_of_pos hx0_pos]
      nlinarith
    have hball : cubicLoopParam t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖cubicLoopParam t‖ ^ 2 ≤ r ^ 2 / 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        have h0_sq : (cubicLoopParam t) 0 ^ 2 ≤ (r / 2) ^ 2 := by nlinarith
        have h1_sq : (cubicLoopParam t) 1 ^ 2 ≤ (r / 2) ^ 2 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg ((cubicLoopParam t) 1)]
        linarith
      have hlt_sq : ‖cubicLoopParam t‖ ^ 2 < r ^ 2 := by nlinarith [sq_pos_of_pos hr_pos]
      nlinarith [norm_nonneg (cubicLoopParam t)]
    exact hr_ball hball hx_mem
  refine ⟨⟨cubicLoopOmega, cubicLoopPsi, hΩ_open, hΩ_pre, hΩ_ne, hΩ_bdd,
    contDiff_cubicLoopPsi.contDiffOn, hgrad, rfl⟩, hconn, hnot_comp⟩

/-- For every $\varepsilon > 0$, normal rays from distinct points of `cubicLoopSurface` collide
inside `normalTube cubicLoopSurface (implicitNormal cubicLoopPsi) ε`, with distinct normal
vectors at the two basepoints. -/
theorem cubicLoopSurface_normalTube_collision {ε : ℝ} (hε : 0 < ε) :
    let ν := implicitNormal cubicLoopPsi
    ∃ x y : EuclideanSpace ℝ (Fin 2), ∃ t : ℝ,
      x ∈ cubicLoopSurface ∧ y ∈ cubicLoopSurface ∧ |t| < ε ∧
      x + t • ν x = y + t • ν y ∧ ν x ≠ ν y := by
  intro ν
  let s : ℝ := min (1 / 4) (ε / 4)
  have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
  have hs_le4 : s ≤ 1 / 4 := min_le_left _ _
  have hs_leε : s ≤ ε / 4 := min_le_right _ _
  let u : ℝ := √(1 - s)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
  have hu_le : u ≤ 1 := by nlinarith
  let xPlus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s, s * u]
  let xMinus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s, -(s * u)]
  have hxp0 : xPlus 0 = s := rfl
  have hxp1 : xPlus 1 = s * u := rfl
  have hxm0 : xMinus 0 = s := rfl
  have hxm1 : xMinus 1 = -(s * u) := rfl
  have hxPlus : xPlus ∈ cubicLoopSurface := by
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun h ↦ ?_⟩, ?_⟩
    · rw [hxp0]; exact hs_pos
    · rw [hxp0]; linarith
    · rw [hxp1]; nlinarith
    · rw [hxp1]; nlinarith
    · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
      rw [hxp0] at h0
      have h0' : s = 2 / 3 := h0
      linarith
    · rw [cubicLoopPsi_def, hxp0, hxp1, mul_pow, hu_sq]
      ring
  have hxMinus : xMinus ∈ cubicLoopSurface := by
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun h ↦ ?_⟩, ?_⟩
    · rw [hxm0]; exact hs_pos
    · rw [hxm0]; linarith
    · rw [hxm1]; nlinarith
    · rw [hxm1]; nlinarith
    · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
      rw [hxm0] at h0
      have h0' : s = 2 / 3 := h0
      linarith
    · rw [cubicLoopPsi_def, hxm0, hxm1, neg_pow_two, mul_pow, hu_sq]
      ring
  let D : ℝ := √((3 * s - 2) ^ 2 + 4 * (1 - s))
  have hD_sq : D ^ 2 = (3 * s - 2) ^ 2 + 4 * (1 - s) := Real.sq_sqrt (by nlinarith)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by nlinarith)
  have hD_lt3 : D < 3 := by
    have : D ^ 2 < 9 := by rw [hD_sq]; nlinarith
    nlinarith
  have hsD_nn : 0 ≤ s * D := mul_nonneg hs_pos.le hD_pos.le
  have hg_plus0 : (gradient cubicLoopPsi xPlus) 0 = s * (3 * s - 2) := by
    rw [gradient_cubicLoopPsi]; exact congrArg (fun a ↦ a * (3 * a - 2)) hxp0
  have hg_plus1 : (gradient cubicLoopPsi xPlus) 1 = 2 * (s * u) := by
    rw [gradient_cubicLoopPsi]; exact congrArg (2 * ·) hxp1
  have hg_minus0 : (gradient cubicLoopPsi xMinus) 0 = s * (3 * s - 2) := by
    rw [gradient_cubicLoopPsi]; exact congrArg (fun a ↦ a * (3 * a - 2)) hxm0
  have hg_minus1 : (gradient cubicLoopPsi xMinus) 1 = -(2 * (s * u)) := by
    rw [gradient_cubicLoopPsi]
    change 2 * xMinus 1 = -(2 * (s * u))
    rw [hxm1]; ring
  have hnorm_plus : ‖gradient cubicLoopPsi xPlus‖ = s * D := by
    have hsq : ‖gradient cubicLoopPsi xPlus‖ ^ 2 = (s * D) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [hg_plus0, hg_plus1, show (s * D) ^ 2 = s ^ 2 * D ^ 2 by ring, hD_sq]
      calc (s * (3 * s - 2)) ^ 2 + (2 * (s * u)) ^ 2
          = s ^ 2 * ((3 * s - 2) ^ 2 + 4 * u ^ 2) := by ring
        _ = s ^ 2 * ((3 * s - 2) ^ 2 + 4 * (1 - s)) := by rw [hu_sq]
    nlinarith [norm_nonneg (gradient cubicLoopPsi xPlus)]
  have hnorm_minus : ‖gradient cubicLoopPsi xMinus‖ = s * D := by
    have hsq : ‖gradient cubicLoopPsi xMinus‖ ^ 2 = (s * D) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [hg_minus0, hg_minus1, show (s * D) ^ 2 = s ^ 2 * D ^ 2 by ring, hD_sq]
      calc (s * (3 * s - 2)) ^ 2 + (-(2 * (s * u))) ^ 2
          = s ^ 2 * ((3 * s - 2) ^ 2 + 4 * u ^ 2) := by ring
        _ = s ^ 2 * ((3 * s - 2) ^ 2 + 4 * (1 - s)) := by rw [hu_sq]
    nlinarith [norm_nonneg (gradient cubicLoopPsi xMinus)]
  have hνp0 : ν xPlus 0 = (3 * s - 2) / D := by
    dsimp only [ν]
    rw [implicitNormal_def, hnorm_plus, PiLp.smul_apply, smul_eq_mul, hg_plus0]
    field_simp [hs_pos.ne', hD_pos.ne']
  have hνp1 : ν xPlus 1 = (2 * u) / D := by
    dsimp only [ν]
    rw [implicitNormal_def, hnorm_plus, PiLp.smul_apply, smul_eq_mul, hg_plus1]
    field_simp [hs_pos.ne', hD_pos.ne']
  have hνm0 : ν xMinus 0 = (3 * s - 2) / D := by
    dsimp only [ν]
    rw [implicitNormal_def, hnorm_minus, PiLp.smul_apply, smul_eq_mul, hg_minus0]
    field_simp [hs_pos.ne', hD_pos.ne']
  have hνm1 : ν xMinus 1 = -(2 * u) / D := by
    dsimp only [ν]
    rw [implicitNormal_def, hnorm_minus, PiLp.smul_apply, smul_eq_mul, hg_minus1]
    field_simp [hs_pos.ne', hD_pos.ne']
  let t : ℝ := -(D * s / 2)
  have ht_abs : |t| < ε := by
    have ht_neg : t < 0 := neg_lt_zero.mpr (by positivity)
    rw [abs_of_neg ht_neg]
    dsimp only [t]
    nlinarith
  have hcoll : xPlus + t • ν xPlus = xMinus + t • ν xMinus := by
    have hc0 : (xPlus + t • ν xPlus) 0 = (xMinus + t • ν xMinus) 0 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hxp0, hxm0, hνp0, hνm0]
    have hc1 : (xPlus + t • ν xPlus) 1 = (xMinus + t • ν xMinus) 1 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hxp1, hxm1, hνp1, hνm1]
      dsimp only [t]
      field_simp [hD_pos.ne']
      ring
    ext i
    fin_cases i
    · exact hc0
    · exact hc1
  have hν_ne : ν xPlus ≠ ν xMinus := by
    intro h
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
    rw [hνp1, hνm1] at h1
    have hpos_frac : 0 < (2 * u) / D := div_pos (by linarith) hD_pos
    have hneg_frac : -(2 * u) / D < 0 := by
      rw [neg_div]
      linarith
    linarith
  exact ⟨xPlus, xMinus, t, hxPlus, hxMinus, ht_abs, hcoll, hν_ne⟩

/-- `cubicLoopSurface` admits **no** proper extension on any open neighborhood $W \supseteq
\mathrm{normalTube}\,\mathrm{cubicLoopSurface}\,(\mathrm{implicitNormal}\,\mathrm{cubicLoopPsi})\,
\varepsilon$ for any $\varepsilon > 0$, proving that compactness cannot be omitted from global
Theorem 1. -/
theorem cubicLoopSurface_no_properExtension_on_normalTube :
    ∀ ε : ℝ, 0 < ε → ∀ W : Set (EuclideanSpace ℝ (Fin 2)),
      ∀ N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        normalTube cubicLoopSurface (implicitNormal cubicLoopPsi) ε ⊆ W →
          ¬ IsProperExtensionOn cubicLoopSurface W (implicitNormal cubicLoopPsi) N := by
  intro ε hε W N hNW hprop
  obtain ⟨x, y, t, hx, hy, ht, hcoll, hν_ne⟩ := cubicLoopSurface_normalTube_collision hε
  have hNx := properExtension_eq_on_normalTube hε hNW hprop hx ht
  have hNy := properExtension_eq_on_normalTube hε hNW hprop hy ht
  rw [hcoll, hNy] at hNx
  exact hν_ne hNx.symm

/-- `cubicLoopSurface` admits **no** solution to the eikonal boundary value problem on any open
neighborhood $W \supseteq \mathrm{normalTube}\,\mathrm{cubicLoopSurface}\,
(\mathrm{implicitNormal}\,\mathrm{cubicLoopPsi})\,\varepsilon$ for any $\varepsilon > 0$. -/
theorem cubicLoopSurface_no_eikonalBVP_on_normalTube :
    ∀ ε : ℝ, 0 < ε → ∀ W : Set (EuclideanSpace ℝ (Fin 2)),
      ∀ Φ : EuclideanSpace ℝ (Fin 2) → ℝ,
        normalTube cubicLoopSurface (implicitNormal cubicLoopPsi) ε ⊆ W →
          ¬ IsEikonalBVP cubicLoopSurface W (implicitNormal cubicLoopPsi) Φ := by
  intro ε hε W Φ hNW heik
  exact cubicLoopSurface_no_properExtension_on_normalTube ε hε W (gradient Φ) hNW
    (gradient_isProperExtensionOn_of_isEikonalBVP heik)

end NoncompactnessSharpness

end Papers.arxiv_1802_05560

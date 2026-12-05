module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran Hung Cuong, Yongdo Lim, Nguyen Dong
   Yen, "Convergence of a Solution Algorithm in Indefinite Quadratic Programming",
   arXiv:1810.02044, https://arxiv.org/abs/1810.02044. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1810_02044.BasicProperties

import PaperLib.Optimization.Convex.PolyhedralErrorBound
import Mathlib.Logic.Relation
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Connected Components of the KKT Set

Formalization of the connected-component decomposition of the KKT set `C^*` from Cuong, Lim,
and Yen, "Convergence of a Solution Algorithm in Indefinite Quadratic Programming"
(`arXiv:1810.02044`):

- Polyhedrality of each active-face projection `kktFacePoly` via Weyl's theorem
  (`Submodule.FG.cone_dualFG`), equivalence-closure assembly of the connected components of `C^*`,
  positive separation between distinct polyhedral components via Farkas duality
  (`exists_pos_le_norm_sub_of_disjoint_isConvexPolyhedron`), and constancy of
  `iqpObj Q q` on each component (`exists_iqpKKTSet_connected_components`).

## Main declarations

- `exists_iqpKKTSet_connected_components`: decomposition of `iqpKKTSet Q q A b` into finitely
  many nonempty closed connected components `C₁, ..., C_r`, each a finite union of convex
  polyhedra, uniformly separated by some `δ > 0`, with `iqpObj Q q` constant on each `C_i`.

## Source correspondence

- Lemma 3.2: `exists_iqpKKTSet_connected_components`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology BigOperators InnerProductSpace NNReal

namespace Papers.arxiv_1810_02044

section ConnectedComponents

variable {m n : ℕ}

private def kktFacePoly (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (α : Finset (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ iqpConstraintSet A b ∧ (∀ i ∈ α, (A *ᵥ x.ofLp) i ≤ b i) ∧
    ∃ lam : Fin m → ℝ, (∀ i, 0 ≤ lam i) ∧ (∀ i ∉ α, lam i = 0) ∧
      Q *ᵥ x.ofLp + q - Aᵀ *ᵥ lam = 0}

private lemma iqpKKTSet_eq_iUnion_kktFacePoly (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    iqpKKTSet Q q A b = ⋃ α : Finset (Fin m), kktFacePoly Q q A b α := by
  classical
  ext x
  rw [mem_iqpKKTSet_iff, Set.mem_iUnion]
  constructor
  · intro hx
    obtain ⟨lam, hlam⟩ := (isStationaryPoint_iff_exists_isIQPKKTPoint _ _ _ _ _).mp hx
    obtain ⟨hx_mem, hl_nn, hl_comp, hl_stat⟩ := isIQPKKTPoint_iff.mp hlam
    refine ⟨Finset.univ.filter (fun i ↦ (A *ᵥ x.ofLp) i = b i), hx_mem,
      fun i hi ↦ (Finset.mem_filter.mp hi).2.le, lam, hl_nn, fun i hi ↦ ?_,
      by simpa [add_comm] using hl_stat⟩
    have hne_i : (A *ᵥ x.ofLp) i - b i ≠ 0 := fun heq ↦
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_eq_zero.mp heq⟩)
    exact (mul_eq_zero.mp (hl_comp i)).resolve_right hne_i
  · rintro ⟨α, hx_mem, hx_eq, lam, hl_nn, hl_0, hl_stat⟩
    rw [isStationaryPoint_iff_exists_isIQPKKTPoint]
    refine ⟨lam, isIQPKKTPoint_iff.mpr ⟨hx_mem, hl_nn, fun i ↦ ?_,
      by simpa [add_comm] using hl_stat⟩⟩
    by_cases hi : i ∈ α
    · have heq : (A *ᵥ x.ofLp) i = b i :=
        le_antisymm (hx_eq i hi) (mem_iqpConstraintSet_iff.mp hx_mem i)
      simp [heq]
    · simp [hl_0 i hi]

private lemma isConvexPolyhedron_kktFacePoly (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (α : Finset (Fin m)) :
    TauCeti.IsConvexPolyhedron (kktFacePoly Q q A b α) := by
  classical
  let gens : Finset (EuclideanSpace ℝ (Fin n)) := α.image (fun i ↦ WithLp.toLp 2 (A i))
  let Ccone : PointedCone ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ≥0 (gens : Set (EuclideanSpace ℝ (Fin n)))
  have hCcone_fg : Ccone.FG := ⟨gens, rfl⟩
  have hcone_iff : ∀ y : EuclideanSpace ℝ (Fin n),
      y ∈ Ccone ↔ ∃ lam : Fin m → ℝ, (∀ i, 0 ≤ lam i) ∧ (∀ i ∉ α, lam i = 0) ∧
        y.ofLp = Aᵀ *ᵥ lam := by
    intro y
    constructor
    · intro hy
      have hmem : y ∈ Submodule.span ℝ≥0 (gens : Set _) := hy
      rw [Submodule.mem_span_finset] at hmem
      obtain ⟨f, _, hf_sum⟩ := hmem
      have hrow : ∀ v ∈ gens, ∃ i₀ ∈ α, v = WithLp.toLp 2 (A i₀) := fun v hv ↦
        (Finset.mem_image.mp hv).imp fun _ ⟨hi, heq⟩ ↦ ⟨hi, heq.symm⟩
      choose idxOf hidx_mem hidx_eq using fun v : gens ↦ hrow v.1 v.2
      let lam : Fin m → ℝ := fun i ↦ ∑ v : gens, if idxOf v = i then (f v.1 : ℝ) else 0
      refine ⟨lam, fun i ↦ Finset.sum_nonneg fun v _ ↦ by
        split_ifs <;> [exact (f v.1).2; exact le_rfl],
        fun i hi ↦ Finset.sum_eq_zero fun v _ ↦ ?_, ?_⟩
      · split_ifs with heq
        · subst heq; exact absurd (hidx_mem v) hi
        · rfl
      · have hy_sum : y = ∑ v : gens, (f v.1 : ℝ) • WithLp.toLp 2 (A (idxOf v)) := by
          rw [← hf_sum, ← Finset.sum_coe_sort gens]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          change _ = (f v.1 : ℝ) • WithLp.toLp 2 (A (idxOf v))
          rw [← hidx_eq v]; rfl
        ext k
        rw [hy_sum]
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, mulVec, dotProduct, transpose_apply, lam, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp [mul_comm]
    · rintro ⟨lam, hl_nn, hl_0, hy_eq⟩
      have hy_sum : y = ∑ i ∈ α, (⟨lam i, hl_nn i⟩ : ℝ≥0) • WithLp.toLp 2 (A i) := by
        ext k
        have hk := congrFun hy_eq k
        simp only [mulVec, dotProduct, transpose_apply] at hk
        rw [hk]
        have h_rhs : (∑ i ∈ α, (⟨lam i, hl_nn i⟩ : ℝ≥0) • WithLp.toLp 2 (A i)).ofLp k =
            ∑ i ∈ α, lam i * A i k := by
          simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply]
        rw [h_rhs, ← Finset.sum_subset (Finset.subset_univ α)]
        · refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        · intro i _ hi; simp [hl_0 i hi]
      rw [hy_sum]
      refine Ccone.sum_mem fun i hi ↦ ?_
      exact Submodule.smul_mem Ccone ⟨lam i, hl_nn i⟩
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi)))
  obtain ⟨T, hT⟩ := hCcone_fg.cone_dualFG
  have hdual_iff : ∀ y : EuclideanSpace ℝ (Fin n),
      y ∈ Ccone ↔ ∀ φ ∈ T, 0 ≤ φ y := fun y ↦ by
    rw [← hT]
    simp [PointedCone.mem_dual]
  let fAff : α → (EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ) := fun i ↦
    ContinuousAffineMap.const ℝ _ (-b i.1) +
      (innerSL ℝ (WithLp.toLp 2 (A i.1))).toContinuousAffineMap
  let gAff : T → (EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ) := fun φ ↦
    -(ContinuousAffineMap.const ℝ _ (φ.1 (WithLp.toLp 2 q)) +
      ((φ.1.comp (toEuclideanCLM (𝕜 := ℝ) Q).toLinearMap).toContinuousLinearMap
        |>.toContinuousAffineMap))
  have hkkt_eq : kktFacePoly Q q A b α =
      iqpConstraintSet A b ∩ {x : EuclideanSpace ℝ (Fin n) | ∀ i : α, fAff i x ≤ 0} ∩
        {x : EuclideanSpace ℝ (Fin n) | ∀ φ : T, gAff φ x ≤ 0} := by
    ext x
    have hf_iff : ∀ i : α, fAff i x ≤ 0 ↔ (A *ᵥ x.ofLp) i.1 ≤ b i.1 := fun i ↦ by
      have hin : ⟪WithLp.toLp 2 (A i.1), x⟫_ℝ = (A *ᵥ x.ofLp) i.1 := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mulVec, dotProduct]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      change -b i.1 + ⟪WithLp.toLp 2 (A i.1), x⟫_ℝ ≤ 0 ↔ (A *ᵥ x.ofLp) i.1 ≤ b i.1
      rw [hin]; constructor <;> intro h <;> linarith
    have hg_iff : ∀ φ : T, gAff φ x ≤ 0 ↔ 0 ≤ φ.1 (iqpGrad Q q x) := fun φ ↦ by
      have heq : gAff φ x = -φ.1 (iqpGrad Q q x) := by
        have hsum : iqpGrad Q q x = Q.toEuclideanLin x + WithLp.toLp 2 q := rfl
        change -(φ.1 (WithLp.toLp 2 q) + φ.1 (Q.toEuclideanLin x)) = -φ.1 (iqpGrad Q q x)
        rw [hsum, map_add, add_comm]
      rw [heq]; constructor <;> intro h <;> linarith
    simp only [kktFacePoly, Set.mem_inter_iff, Set.mem_ofPred_eq, hf_iff, hg_iff, Subtype.forall]
    constructor
    · rintro ⟨hx_mem, hx_eq, lam, hl_nn, hl_0, hl_stat⟩
      refine ⟨⟨hx_mem, hx_eq⟩, fun φ hφ ↦ ?_⟩
      have hgrad_cone : iqpGrad Q q x ∈ Ccone := (hcone_iff (iqpGrad Q q x)).mpr
        ⟨lam, hl_nn, hl_0, by
          ext k
          have hk := congrFun hl_stat k
          simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply, iqpGrad_apply] at hk ⊢
          linarith⟩
      exact (hdual_iff (iqpGrad Q q x)).mp hgrad_cone φ hφ
    · rintro ⟨⟨hx_mem, hx_eq⟩, hT_x⟩
      obtain ⟨lam, hl_nn, hl_0, hl_stat⟩ :=
        (hcone_iff (iqpGrad Q q x)).mp ((hdual_iff (iqpGrad Q q x)).mpr hT_x)
      refine ⟨hx_mem, hx_eq, lam, hl_nn, hl_0, ?_⟩
      ext k
      have hk := congrFun hl_stat k
      simp only [iqpGrad_apply, Pi.zero_apply, Pi.sub_apply, Pi.add_apply] at hk ⊢
      linarith
  rw [hkkt_eq]
  exact ((isConvexPolyhedron_iqpConstraintSet A b).inter
    (TauCeti.isConvexPolyhedron_setOf_forall fAff)).inter
    (TauCeti.isConvexPolyhedron_setOf_forall gAff)

private lemma exists_norm_snd_mul_ge_one_of_disjoint_zero {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    {P : Set (E × G)} (hP : TauCeti.IsConvexPolyhedron P) (hdisj : ∀ x : E, (x, (0 : G)) ∉ P) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ P, 1 ≤ M * ‖p.2‖ := by
  classical let e := WithLp.prodContinuousLinearEquiv 2 ℝ E G
  obtain ⟨m, a, b, hP₂_eq⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp
    (hP.preimage e.toContinuousLinearMap.toContinuousAffineMap)
  let a₁ : Fin m → E := fun i ↦ (a i).ofLp.1; let a₂ : Fin m → G := fun i ↦ (a i).ofLp.2
  let gen : Option (Fin m) → E × ℝ := Option.elim' (0, 1) (fun i ↦ (a₁ i, b i))
  have hmem : ((0 : E), (-1 : ℝ)) ∈ PointedCone.hull ℝ (Set.range gen) := by
    by_contra hnot
    obtain ⟨f, hfC, hf_neg⟩ :=
      (Submodule.fg_span (Set.finite_range gen)).exists_cone_dual_nonneg_and_lt_zero hnot
    have hf1_pos : 0 < f (0, 1) := by
      have : f (0, -1) = -f (0, 1) := by simpa using map_neg f ((0 : E), (1 : ℝ))
      linarith
    let g : E →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ -(f (0, 1))⁻¹ * f (u, 0)
        map_add' := fun u₁ u₂ ↦ by
          rw [show (u₁ + u₂, (0 : ℝ)) = (u₁, 0) + (u₂, 0) by ext <;> simp, map_add]; ring
        map_smul' := fun r u ↦ by
          rw [show (r • u, (0 : ℝ)) = r • (u, (0 : ℝ)) by ext <;> simp, map_smul]
          simp only [smul_eq_mul, RingHom.id_apply]; ring }
    let x : E := (InnerProductSpace.toDual ℝ E).symm g.toContinuousLinearMap
    refine hdisj x (show WithLp.toLp 2 (x, (0 : G)) ∈
        e.toContinuousLinearMap.toContinuousAffineMap ⁻¹' P by
      rw [hP₂_eq]; intro i
      have hge : 0 ≤ f (a₁ i, b i) := hfC _ (PointedCone.subset_hull ⟨some i, rfl⟩)
      have hsplit : f (a₁ i, b i) = f (a₁ i, 0) + b i * f (0, 1) := by
        rw [show (a₁ i, b i) = (a₁ i, 0) + b i • ((0 : E), (1 : ℝ)) by ext <;> simp,
          map_add, map_smul, smul_eq_mul]
      have hinner : ⟪a i, WithLp.toLp 2 (x, (0 : G))⟫_ℝ = -(f (0, 1))⁻¹ * f (a₁ i, 0) := by
        rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_right, add_zero, real_inner_comm]
        simp [x, g, a₁]
      rw [hinner]; have hdiv := mul_nonneg (inv_nonneg.mpr hf1_pos.le) (hsplit ▸ hge)
      rw [mul_add, ← mul_assoc, mul_comm (f (0, 1))⁻¹ (b i), mul_assoc,
        inv_mul_cancel₀ hf1_pos.ne', mul_one] at hdiv; linarith)
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mp hmem
  have hw_fst : ∑ i : Fin m, (w (some i) : ℝ) • a₁ i = 0 := by
    simpa [Fintype.sum_option, gen, Prod.fst_sum, Nonneg.coe_smul] using congrArg Prod.fst hw
  have hw_snd : (w none : ℝ) + ∑ i : Fin m, (w (some i) : ℝ) * b i = -1 := by
    have h2 := congrArg Prod.snd hw
    simp only [Fintype.sum_option, gen, Option.elim'_none, Option.elim'_some, Prod.snd_add,
      Prod.snd_sum, Prod.smul_snd] at h2
    change (w none : ℝ) * 1 + ∑ i : Fin m, (w (some i) : ℝ) * b i = -1 at h2; linarith
  let v : G := ∑ i : Fin m, (w (some i) : ℝ) • a₂ i
  refine ⟨‖v‖, norm_nonneg v, fun ⟨x, y⟩ hxy ↦ ?_⟩
  have hxy₂ : WithLp.toLp 2 (x, y) ∈ e.toContinuousLinearMap.toContinuousAffineMap ⁻¹' P := hxy
  rw [hP₂_eq] at hxy₂
  have hsum : ∑ i : Fin m, (w (some i) : ℝ) * (⟪a₁ i, x⟫_ℝ + ⟪a₂ i, y⟫_ℝ) ≤
      ∑ i : Fin m, (w (some i) : ℝ) * b i := Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (by simpa [WithLp.prod_inner_apply, a₁, a₂] using hxy₂ i)
      (w (some i)).2
  have hlhs : ∑ i : Fin m, (w (some i) : ℝ) * (⟪a₁ i, x⟫_ℝ + ⟪a₂ i, y⟫_ℝ) = ⟪v, y⟫_ℝ := by
    simp only [mul_add, Finset.sum_add_distrib, v, sum_inner, real_inner_smul_left]
    have h0 := congrArg (fun u : E ↦ ⟪u, x⟫_ℝ) hw_fst
    simp only [sum_inner, real_inner_smul_left, inner_zero_left] at h0; rw [h0, zero_add]
  have hcs : -⟪v, y⟫_ℝ ≤ ‖v‖ * ‖y‖ := by
    simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-v) y
  linarith [(w none).2]

private lemma exists_pos_le_norm_sub_of_disjoint_isConvexPolyhedron {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P Q : Set E} (hP : TauCeti.IsConvexPolyhedron P) (hQ : TauCeti.IsConvexPolyhedron Q)
    (hdisj : Disjoint P Q) :
    ∃ δ > 0, ∀ x ∈ P, ∀ y ∈ Q, δ ≤ ‖x - y‖ := by
  let π₁ : E × E →ᴬ[ℝ] E := (ContinuousLinearMap.fst ℝ E E).toContinuousAffineMap
  let diff : E × E →ᴬ[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E).toContinuousAffineMap
  let R : Set (E × E) := π₁ ⁻¹' P ∩ diff ⁻¹' Q
  have hR : TauCeti.IsConvexPolyhedron R := (hP.preimage π₁).inter (hQ.preimage diff)
  have hR0 : ∀ x : E, (x, (0 : E)) ∉ R := fun x hx ↦
    Set.disjoint_left.mp hdisj hx.1 (by simpa [R, π₁, diff] using hx.2)
  obtain ⟨M, hM_nn, hM⟩ := exists_norm_snd_mul_ge_one_of_disjoint_zero hR hR0
  refine ⟨1 / (M + 1), by positivity, fun x hx y hy ↦ ?_⟩
  have hmem : (x, x - y) ∈ R := ⟨hx, by simpa [R, π₁, diff] using hy⟩
  have h1 : 1 ≤ M * ‖x - y‖ := hM (x, x - y) hmem
  have h2 : M * ‖x - y‖ ≤ (M + 1) * ‖x - y‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  exact (div_le_iff₀' (by linarith)).mpr (h1.trans h2)

/-- The KKT set `iqpKKTSet Q q A b` decomposes into finitely many connected components
`C₁, ..., C_r`, each a finite union of convex polyhedra (and hence nonempty, connected, and
closed), uniformly separated by a positive distance `δ > 0`, and with `iqpObj Q q` constant on
each component. -/
theorem exists_iqpKKTSet_connected_components (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsSymm)
    (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ∃ (r : ℕ) (Ccomp : Fin r → Set (EuclideanSpace ℝ (Fin n))),
      ((iqpKKTSet Q q A b).Nonempty → 0 < r) ∧
      iqpKKTSet Q q A b = ⋃ i, Ccomp i ∧
      (∀ i, (Ccomp i).Nonempty ∧ IsConnected (Ccomp i) ∧ IsClosed (Ccomp i) ∧
        (∀ x ∈ Ccomp i, Ccomp i = connectedComponentIn (iqpKKTSet Q q A b) x)) ∧
      (∀ i, ∃ s : Finset (Set (EuclideanSpace ℝ (Fin n))),
        (∀ P ∈ s, TauCeti.IsConvexPolyhedron P) ∧ Ccomp i = ⋃ P ∈ s, P) ∧
      (∃ δ > 0, ∀ i j, i ≠ j →
        (∀ x ∈ Ccomp i, ∀ y ∈ Ccomp j, δ ≤ dist x y) ∧
        (∀ x ∈ Ccomp i, δ ≤ Metric.infDist x (Ccomp j))) ∧
      (∀ i, ∃ val : ℝ, ∀ x ∈ Ccomp i, iqpObj Q q x = val) := by
  classical
  let P := kktFacePoly Q q A b
  let ActiveIdx := {α : Finset (Fin m) // (P α).Nonempty}
  let rel : ActiveIdx → ActiveIdx → Prop := fun α β ↦ (P α.1 ∩ P β.1).Nonempty
  let setoid : Setoid ActiveIdx := Relation.EqvGen.setoid rel
  let Comp := Quotient setoid
  let e := Fintype.equivFin Comp
  let r : ℕ := Fintype.card Comp
  let Ccomp : Fin r → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦
    ⋃ α : {α : ActiveIdx // Quotient.mk setoid α = e.symm i}, P α.1.1
  have hUnion : iqpKKTSet Q q A b = ⋃ i, Ccomp i := by
    ext x
    rw [iqpKKTSet_eq_iUnion_kktFacePoly, Set.mem_iUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨α, hα⟩
      refine ⟨e (Quotient.mk setoid ⟨α, x, hα⟩), Set.mem_iUnion.mpr
        ⟨⟨⟨α, x, hα⟩, by simp⟩, hα⟩⟩
    · rintro ⟨i, hx⟩
      rw [Set.mem_iUnion] at hx
      obtain ⟨α, hα⟩ := hx
      exact ⟨α.1.1, hα⟩
  have hbasic : ∀ i, (Ccomp i).Nonempty ∧ IsConnected (Ccomp i) ∧ IsClosed (Ccomp i) := by
    intro i
    have hcomp_ne : Nonempty {α : ActiveIdx // Quotient.mk setoid α = e.symm i} := by
      obtain ⟨α, hα⟩ := Quotient.exists_rep (e.symm i)
      exact ⟨⟨α, hα⟩⟩
    obtain ⟨α₀⟩ := hcomp_ne
    have hne_i : (Ccomp i).Nonempty := by
      obtain ⟨x₀, hx₀⟩ := α₀.1.2
      exact ⟨x₀, Set.mem_iUnion.mpr ⟨α₀, hx₀⟩⟩
    have hclosed_i : IsClosed (Ccomp i) :=
      isClosed_iUnion_of_finite fun α ↦ (isConvexPolyhedron_kktFacePoly Q q A b α.1.1).isClosed
    have hconn_piece : ∀ α : ActiveIdx, IsPreconnected (P α.1) := fun α ↦
      (isConvexPolyhedron_kktFacePoly Q q A b α.1).convex.isPreconnected
    have hmem_piece : ∀ {α : ActiveIdx}, Quotient.mk setoid α = e.symm i →
        P α.1 ⊆ Ccomp i := fun {α} hα x hx ↦
      Set.mem_iUnion.mpr ⟨⟨α, hα⟩, hx⟩
    have hconn_eqv : ∀ α β : ActiveIdx, Relation.EqvGen rel α β →
        Quotient.mk setoid α = e.symm i →
        ∀ x ∈ P α.1, ∀ y ∈ P β.1,
          ∃ T ⊆ Ccomp i, x ∈ T ∧ y ∈ T ∧ IsPreconnected T ∧ IsClosed T := by
      intro α β hrel
      induction hrel with
      | rel α β hne =>
        intro hα x hx y hy
        have hβ : Quotient.mk setoid β = e.symm i :=
          (Quotient.sound (Relation.EqvGen.rel α β hne)).symm.trans hα
        obtain ⟨z, hzα, hzβ⟩ := hne
        exact ⟨P α.1 ∪ P β.1, Set.union_subset (hmem_piece hα) (hmem_piece hβ),
          Or.inl hx, Or.inr hy, (hconn_piece α).union z hzα hzβ (hconn_piece β),
          (isConvexPolyhedron_kktFacePoly Q q A b α.1).isClosed.union
            (isConvexPolyhedron_kktFacePoly Q q A b β.1).isClosed⟩
      | refl α =>
        intro hα x hx y hy
        exact ⟨P α.1, hmem_piece hα, hx, hy, hconn_piece α,
          (isConvexPolyhedron_kktFacePoly Q q A b α.1).isClosed⟩
      | symm α β hrel ih =>
        intro hβ y hy x hx
        have hα : Quotient.mk setoid α = e.symm i :=
          (Quotient.sound hrel).trans hβ
        obtain ⟨T, hTC, hxT, hyT, hTc, hTclosed⟩ := ih hα x hx y hy
        exact ⟨T, hTC, hyT, hxT, hTc, hTclosed⟩
      | trans α β γ h1 h2 ih1 ih2 =>
        intro hα x hx y hy
        have hβ : Quotient.mk setoid β = e.symm i :=
          (Quotient.sound h1).symm.trans hα
        obtain ⟨z, hz⟩ := β.2
        obtain ⟨T₁, hT₁C, hxT₁, hzT₁, hT₁c, hT₁cl⟩ := ih1 hα x hx z hz
        obtain ⟨T₂, hT₂C, hzT₂, hyT₂, hT₂c, hT₂cl⟩ := ih2 hβ z hz y hy
        exact ⟨T₁ ∪ T₂, Set.union_subset hT₁C hT₂C, Or.inl hxT₁, Or.inr hyT₂,
          hT₁c.union z hzT₁ hzT₂ hT₂c, hT₁cl.union hT₂cl⟩
    have hconn_i : IsConnected (Ccomp i) := by
      refine ⟨hne_i, ?_⟩
      rw [isPreconnected_iff_subset_of_fully_disjoint_closed hclosed_i]
      intro A₁ A₂ hA₁ hA₂ hsub hA₁A₂
      by_contra hnot
      rw [not_or] at hnot
      have hne₁ : (Ccomp i ∩ A₁).Nonempty := by
        by_contra h1
        rw [Set.not_nonempty_iff_eq_empty] at h1
        apply hnot.2
        intro x hx
        rcases hsub hx with hx1 | hx2
        · exact False.elim ((Set.eq_empty_iff_forall_notMem.mp h1 x) ⟨hx, hx1⟩)
        · exact hx2
      have hne₂ : (Ccomp i ∩ A₂).Nonempty := by
        by_contra h2
        rw [Set.not_nonempty_iff_eq_empty] at h2
        apply hnot.1
        intro x hx
        rcases hsub hx with hx1 | hx2
        · exact hx1
        · exact False.elim ((Set.eq_empty_iff_forall_notMem.mp h2 x) ⟨hx, hx2⟩)
      obtain ⟨x, hxC, hx1⟩ := hne₁
      obtain ⟨y, hyC, hy2⟩ := hne₂
      rw [Set.mem_iUnion] at hxC hyC
      obtain ⟨α, hxα⟩ := hxC
      obtain ⟨β, hyβ⟩ := hyC
      have hrel : Relation.EqvGen rel α.1 β.1 := Quotient.exact (α.2.trans β.2.symm)
      obtain ⟨T, hTC, hxT, hyT, hTc, hTclosed⟩ := hconn_eqv α.1 β.1 hrel α.2 x hxα y hyβ
      rw [isPreconnected_iff_subset_of_fully_disjoint_closed hTclosed] at hTc
      rcases hTc A₁ A₂ hA₁ hA₂ (hTC.trans hsub) hA₁A₂ with hTA₁ | hTA₂
      · exact Set.disjoint_right.mp hA₁A₂ hy2 (hTA₁ hyT)
      · exact Set.disjoint_left.mp hA₁A₂ hx1 (hTA₂ hxT)
    exact ⟨hne_i, hconn_i, hclosed_i⟩
  have hpair_sep : ∀ i j : Fin r, i ≠ j →
      ∃ δ > 0, ∀ x ∈ Ccomp i, ∀ y ∈ Ccomp j, δ ≤ dist x y := by
    intro i j hij
    have hpair : ∀ (α : {α : ActiveIdx // Quotient.mk setoid α = e.symm i})
        (β : {β : ActiveIdx // Quotient.mk setoid β = e.symm j}),
        ∃ δ > 0, ∀ x ∈ P α.1.1, ∀ y ∈ P β.1.1, δ ≤ dist x y := fun α β ↦ by
      have hdisj : Disjoint (P α.1.1) (P β.1.1) := by
        have hemp : P α.1.1 ∩ P β.1.1 = ∅ := Set.not_nonempty_iff_eq_empty.mp fun hne_ab ↦ by
          have heqv : Quotient.mk setoid α.1 = Quotient.mk setoid β.1 :=
            Quotient.sound (Relation.EqvGen.rel α.1 β.1 hne_ab)
          rw [α.2, β.2] at heqv
          exact hij (e.symm.injective heqv)
        exact Set.disjoint_iff_inter_eq_empty.mpr hemp
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        exists_pos_le_norm_sub_of_disjoint_isConvexPolyhedron
          (isConvexPolyhedron_kktFacePoly Q q A b α.1.1)
          (isConvexPolyhedron_kktFacePoly Q q A b β.1.1) hdisj
      exact ⟨δ, hδ_pos, fun x hx y hy ↦ (hδ x hx y hy).trans_eq (dist_eq_norm x y).symm⟩
    choose δfun hδpos hδle using hpair
    obtain ⟨α₀, hα₀⟩ := Quotient.exists_rep (e.symm i)
    obtain ⟨β₀, hβ₀⟩ := Quotient.exists_rep (e.symm j)
    let p₀ : {α : ActiveIdx // Quotient.mk setoid α = e.symm i} ×
        {β : ActiveIdx // Quotient.mk setoid β = e.symm j} := (⟨α₀, hα₀⟩, ⟨β₀, hβ₀⟩)
    let δmin : ℝ := Finset.univ.inf' ⟨p₀, Finset.mem_univ p₀⟩ (fun p ↦ δfun p.1 p.2)
    have hδmin_pos : 0 < δmin :=
      (Finset.lt_inf'_iff ⟨p₀, Finset.mem_univ p₀⟩).mpr fun p _ ↦ hδpos p.1 p.2
    refine ⟨δmin, hδmin_pos, fun x hx y hy ↦ ?_⟩
    rw [Set.mem_iUnion] at hx hy
    obtain ⟨α, hxα⟩ := hx
    obtain ⟨β, hyβ⟩ := hy
    exact (Finset.inf'_le (fun p ↦ δfun p.1 p.2) (Finset.mem_univ (α, β))).trans
      (hδle α β x hxα y hyβ)
  have hunif_sep : ∃ δ > 0, ∀ i j, i ≠ j →
      (∀ x ∈ Ccomp i, ∀ y ∈ Ccomp j, δ ≤ dist x y) ∧
      (∀ x ∈ Ccomp i, δ ≤ Metric.infDist x (Ccomp j)) := by
    let pairs : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
    by_cases hp_ne : pairs.Nonempty
    · let δfun : Fin r × Fin r → ℝ := fun p ↦
        if hp : p.1 ≠ p.2 then Classical.choose (hpair_sep p.1 p.2 hp) else 1
      let δ : ℝ := pairs.inf' hp_ne δfun
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hp_ne).mpr fun p hp ↦ by
        have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        dsimp [δfun]; rw [dite_eq_left hpne]
        exact (Classical.choose_spec (hpair_sep p.1 p.2 hpne)).1
      refine ⟨δ, hδ_pos, fun i j hij ↦ ?_⟩
      have hmem : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      have hle_δ : δ ≤ δfun (i, j) := Finset.inf'_le δfun hmem
      dsimp [δfun] at hle_δ
      rw [dite_eq_left hij] at hle_δ
      have hdist : ∀ x ∈ Ccomp i, ∀ y ∈ Ccomp j, δ ≤ dist x y := fun x hx y hy ↦
        hle_δ.trans ((Classical.choose_spec (hpair_sep i j hij)).2 x hx y hy)
      exact ⟨hdist, fun x hx ↦ (Metric.le_infDist (hbasic j).1).mpr fun y hy ↦ hdist x hx y hy⟩
    · refine ⟨1, one_pos, fun i j hij ↦ absurd ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hij⟩⟩ hp_ne⟩
  refine ⟨r, Ccomp, ?_, hUnion, ?_, ?_, hunif_sep, ?_⟩
  · rintro ⟨x, hx⟩
    rw [iqpKKTSet_eq_iUnion_kktFacePoly, Set.mem_iUnion] at hx
    obtain ⟨α, hα⟩ := hx
    exact Fintype.card_pos_iff.mpr ⟨Quotient.mk setoid ⟨α, x, hα⟩⟩
  · intro i
    obtain ⟨hne_i, hconn_i, hclosed_i⟩ := hbasic i
    refine ⟨hne_i, hconn_i, hclosed_i, fun x hx ↦ ?_⟩
    refine Subset.antisymm (hconn_i.isPreconnected.subset_connectedComponentIn hx
      (hUnion ▸ Set.subset_iUnion _ i)) fun y hy ↦ ?_
    let U : Set (EuclideanSpace ℝ (Fin n)) := ⋃ j ∈ Finset.univ.erase i, Ccomp j
    have hU_closed : IsClosed U :=
      isClosed_biUnion_finset fun j _ ↦ (hbasic j).2.2
    obtain ⟨_, _, hsep⟩ := hunif_sep
    have hdisj : Disjoint (Ccomp i) U := by
      rw [Set.disjoint_left]
      intro u hu huU
      rw [Set.mem_iUnion₂] at huU
      obtain ⟨j, hj, hu_j⟩ := huU
      have hne_ji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hle := (hsep i j hne_ji).1 u hu u hu_j
      rw [dist_self] at hle
      linarith
    have hsub_union : connectedComponentIn (iqpKKTSet Q q A b) x ⊆ Ccomp i ∪ U := by
      intro z hz
      have hz_kkt : z ∈ iqpKKTSet Q q A b := connectedComponentIn_subset _ _ hz
      rw [hUnion, Set.mem_iUnion] at hz_kkt
      obtain ⟨j, hzj⟩ := hz_kkt
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hzj)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, hzj⟩)
    by_contra hy_not
    have hcover : connectedComponentIn (iqpKKTSet Q q A b) x ⊆ Uᶜ ∪ (Ccomp i)ᶜ := fun z _ ↦ by
      by_cases hzU : z ∈ U
      · exact Or.inr fun hzC ↦ Set.disjoint_left.mp hdisj hzC hzU
      · exact Or.inl hzU
    have hx_left : x ∈ connectedComponentIn (iqpKKTSet Q q A b) x ∩ Uᶜ :=
      ⟨mem_connectedComponentIn (hUnion ▸ Set.mem_iUnion.mpr ⟨i, hx⟩),
        fun hxU ↦ Set.disjoint_left.mp hdisj hx hxU⟩
    have hy_right : y ∈ connectedComponentIn (iqpKKTSet Q q A b) x ∩ (Ccomp i)ᶜ :=
      ⟨hy, hy_not⟩
    obtain ⟨z, hz_K, hz_nU, hz_nC⟩ := isPreconnected_connectedComponentIn
      Uᶜ (Ccomp i)ᶜ hU_closed.isOpen_compl hclosed_i.isOpen_compl hcover ⟨x, hx_left⟩ ⟨y, hy_right⟩
    rcases hsub_union hz_K with hzC | hzU
    · exact hz_nC hzC
    · exact hz_nU hzU
  · intro i
    refine ⟨Finset.univ.image fun α : {α : ActiveIdx // Quotient.mk setoid α = e.symm i} ↦
        P α.1.1, ?_, ?_⟩
    · intro Q hQ_mem
      obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hQ_mem
      exact isConvexPolyhedron_kktFacePoly Q q A b α.1.1
    · ext x
      simp only [Ccomp, Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and, exists_prop]
      exact ⟨fun ⟨α, hx⟩ ↦ ⟨P α.1.1, ⟨α, rfl⟩, hx⟩,
        fun ⟨_, ⟨α, rfl⟩, hx⟩ ↦ ⟨α, hx⟩⟩
  · intro i
    have hconst_piece : ∀ α : ActiveIdx, ∀ x ∈ P α.1, ∀ y ∈ P α.1,
        iqpObj Q q x = iqpObj Q q y := fun α x hx y hy ↦ by
      have hsub : P α.1 ⊆ iqpKKTSet Q q A b := fun z hz ↦ by
        rw [iqpKKTSet_eq_iUnion_kktFacePoly]; exact Set.mem_iUnion.mpr ⟨α.1, hz⟩
      have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • y + t • x ∈ iqpKKTSet Q q A b :=
        fun t ht ↦ hsub ((isConvexPolyhedron_kktFacePoly Q q A b α.1).convex
          hy hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))
      have heq := iqpObj_eqOn_segment_of_subset_iqpKKTSet hQ hseg 1 ⟨zero_le_one, le_rfl⟩
      simpa using heq
    have hconst_eqv : ∀ α β : ActiveIdx, Relation.EqvGen rel α β →
        ∀ x ∈ P α.1, ∀ y ∈ P β.1, iqpObj Q q x = iqpObj Q q y := by
      intro α β hrel
      induction hrel with
      | rel α β hne =>
        obtain ⟨z, hzα, hzβ⟩ := hne
        intro x hx y hy
        exact (hconst_piece α x hx z hzα).trans (hconst_piece β z hzβ y hy)
      | refl α => exact hconst_piece α
      | symm α β _ ih => intro x hx y hy; exact (ih y hy x hx).symm
      | trans α β γ _ _ ih1 ih2 =>
        intro x hx y hy
        obtain ⟨z, hz⟩ := β.2
        exact (ih1 x hx z hz).trans (ih2 z hz y hy)
    obtain ⟨α₀, hα₀⟩ := Quotient.exists_rep (e.symm i)
    obtain ⟨x₀, hx₀⟩ := α₀.2
    refine ⟨iqpObj Q q x₀, fun x hx ↦ ?_⟩
    rw [Set.mem_iUnion] at hx
    obtain ⟨α, hxα⟩ := hx
    have hrel : Relation.EqvGen rel α.1 α₀ := Quotient.exact (α.2.trans hα₀.symm)
    exact hconst_eqv α.1 α₀ hrel x hxα x₀ hx₀

end ConnectedComponents

end Papers.arxiv_1810_02044

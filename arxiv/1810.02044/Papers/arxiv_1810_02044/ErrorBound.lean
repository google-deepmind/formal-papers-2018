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
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Error Bounds for Polyhedra and Affine Variational Inequalities

Formalization of the Hoffman polyhedral error bound and the Luo–Tseng local error bound for the
affine variational inequality characterizing KKT points `C^*` from Cuong, Lim, and Yen,
"Convergence of a Solution Algorithm in Indefinite Quadratic Programming" (`arXiv:1810.02044`):

1. **Global inhomogeneous Hoffman error bound (`hoffman_polyhedron_errorBound`)**:
   - Derived directly from `TauCeti.exists_hoffman_bound` in
     `PaperLib.Analysis.Optimization.PolyhedralErrorBound`.
2. **Luo–Tseng local error bound for affine variational inequalities (`luoTseng_kkt_errorBound`)**:
   - For any `ρ > 0`, if `C^*` is nonempty, there exist `ε > 0` and `ℓ > 0` such that
     `Metric.infDist x (iqpKKTSet Q q A b) ≤ ℓ * ‖x - iqpProj A b (x - ρ⁻¹ • iqpGrad Q q x)‖`
     for all `x ∈ C` with `‖x - iqpProj A b (x - ρ⁻¹ • iqpGrad Q q x)‖ ≤ ε`.

## Main declarations

- `hoffman_polyhedron_errorBound`
- `luoTseng_kkt_errorBound`

## Source correspondence

- Lemma 3.1: `luoTseng_kkt_errorBound`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology BigOperators InnerProductSpace NNReal

namespace Papers.arxiv_1810_02044

/-! ### 1. Global Inhomogeneous Hoffman Error Bound -/

section HoffmanErrorBound

/-- **Global inhomogeneous Hoffman error bound**: for any nonempty polyhedron
`P = {w | ∀ i, d i ≤ ⟪c i, w⟫}` in `EuclideanSpace ℝ (Fin n)`, there exists `L > 0` such that
every `w` satisfying `d i - r ≤ ⟪c i, w⟫` (`0 ≤ r`) has distance at most `L * r` to `P`. -/
theorem hoffman_polyhedron_errorBound {n : ℕ} {ι : Type*} [Finite ι]
    (c : ι → EuclideanSpace ℝ (Fin n)) (d : ι → ℝ)
    (hne : {w : EuclideanSpace ℝ (Fin n) | ∀ i, d i ≤ ⟪c i, w⟫_ℝ}.Nonempty) :
    ∃ L > 0, ∀ w : EuclideanSpace ℝ (Fin n), ∀ r ≥ 0,
      (∀ i, d i - r ≤ ⟪c i, w⟫_ℝ) →
      ∃ w' : EuclideanSpace ℝ (Fin n), (∀ i, d i ≤ ⟪c i, w'⟫_ℝ) ∧ ‖w - w'‖ ≤ L * r := by
  classical
  have := Fintype.ofFinite ι
  let a : ι → EuclideanSpace ℝ (Fin n) := fun i ↦ -c i
  let b : ι → ℝ := fun i ↦ -d i
  have hmem_iff : ∀ x : EuclideanSpace ℝ (Fin n),
      (∀ i, ⟪a i, x⟫_ℝ ≤ b i) ↔ ∀ i, d i ≤ ⟪c i, x⟫_ℝ := fun x ↦ by
    refine forall_congr' fun i ↦ ?_
    simp only [a, b, inner_neg_left, neg_le_neg_iff]
  have hne' : ({x : EuclideanSpace ℝ (Fin n) | ∀ i, ⟪a i, x⟫_ℝ ≤ b i}).Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hne
    exact ⟨w₀, (hmem_iff w₀).mpr hw₀⟩
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := TauCeti.exists_hoffman_bound a b hne'
  refine ⟨c₀ * (Real.sqrt (Fintype.card ι : ℝ) + 1),
    mul_pos hc₀_pos (by positivity), fun w r hr hw ↦ ?_⟩
  let P : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, ⟪a i, x⟫_ℝ ≤ b i}
  have hP := TauCeti.isConvexPolyhedron_halfspaceInter a b
  let w' := GameTheory.hilbertProjection P hne' hP.isClosed.isComplete hP.convex w
  have hw' : w' ∈ P :=
    GameTheory.hilbertProjection_mem P hne' hP.isClosed.isComplete hP.convex w
  have hviol_le : ∀ i : ι, max 0 (⟪a i, w⟫_ℝ - b i) ≤ r := fun i ↦ by
    refine max_le hr ?_
    simp only [a, b, inner_neg_left]
    linarith [hw i]
  have hsum_le : ∑ i : ι, (max 0 (⟪a i, w⟫_ℝ - b i)) ^ 2 ≤
      (Fintype.card ι : ℝ) * r ^ 2 := by
    calc ∑ i : ι, (max 0 (⟪a i, w⟫_ℝ - b i)) ^ 2
        ≤ ∑ _i : ι, r ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact sq_le_sq' (by linarith [le_max_left (0 : ℝ) (⟪a i, w⟫_ℝ - b i), hr]) (hviol_le i)
      _ = (Fintype.card ι : ℝ) * r ^ 2 := by simp
  have hsqrt_le : Real.sqrt (∑ i : ι, (max 0 (⟪a i, w⟫_ℝ - b i)) ^ 2) ≤
      Real.sqrt (Fintype.card ι : ℝ) * r := by
    calc Real.sqrt (∑ i : ι, (max 0 (⟪a i, w⟫_ℝ - b i)) ^ 2)
        ≤ Real.sqrt ((Fintype.card ι : ℝ) * r ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (r ^ 2) :=
          Real.sqrt_mul (Nat.cast_nonneg _) _
      _ = Real.sqrt (Fintype.card ι : ℝ) * r := by rw [Real.sqrt_sq hr]
  refine ⟨w', (hmem_iff w').mp hw', ?_⟩
  have hc₀_w := hc₀ w
  calc ‖w - w'‖
      ≤ c₀ * Real.sqrt (∑ i : ι, (max 0 (⟪a i, w⟫_ℝ - b i)) ^ 2) := hc₀_w
    _ ≤ c₀ * (Real.sqrt (Fintype.card ι : ℝ) * r) :=
        mul_le_mul_of_nonneg_left hsqrt_le hc₀_pos.le
    _ ≤ c₀ * ((Real.sqrt (Fintype.card ι : ℝ) + 1) * r) := by
        gcongr
        linarith
    _ = c₀ * (Real.sqrt (Fintype.card ι : ℝ) + 1) * r := by ring

end HoffmanErrorBound

/-! ### 2. Luo–Tseng Local Error Bound (Lemma 3.1) -/

section LuoTsengErrorBound

variable {m n : ℕ}

private def kktDualPoly (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (α : Finset (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  {p | (∀ i, b i ≤ (A *ᵥ p.1.ofLp) i) ∧ (∀ i ∈ α, (A *ᵥ p.1.ofLp) i ≤ b i) ∧
    (∀ i, 0 ≤ p.2 i) ∧ (∀ i ∉ α, p.2 i ≤ 0) ∧
    Q *ᵥ p.1.ofLp + q - Aᵀ *ᵥ p.2.ofLp = 0}

private lemma exists_pos_residual_of_kktDualPoly_empty (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (α : Finset (Fin m))
    (hemp : kktDualPoly Q q A b α = ∅) :
    ∃ ε > 0, ∀ (p : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)),
      (∀ i, b i ≤ (A *ᵥ p.ofLp) i) → (∀ i ∈ α, (A *ᵥ p.ofLp) i ≤ b i) →
      (∀ i, 0 ≤ lam i) → (∀ i ∉ α, lam i ≤ 0) →
      ε ≤ ‖WithLp.toLp 2 (Q *ᵥ p.ofLp + q - Aᵀ *ᵥ lam.ofLp)‖ := by
  classical
  let Lvar : (Fin n ⊕ Fin m) →
      (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) := fun s ↦ match s with
    | Sum.inl j =>
      (fun i ↦ A i j,
       fun i ↦ if i ∈ α then -(A i j) else 0,
       0,
       0,
       fun k ↦ Q k j)
    | Sum.inr i₀ =>
      (0,
       0,
       Pi.single i₀ (1 : ℝ),
       fun i ↦ if i ∉ α ∧ i = i₀ then (-1 : ℝ) else 0,
       fun k ↦ -(A i₀ k))
  let Lslack : (Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m) →
      (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) := fun s ↦ match s with
    | Sum.inl i => (-Pi.single i 1, 0, 0, 0, 0)
    | Sum.inr (Sum.inl i) => (0, -Pi.single i 1, 0, 0, 0)
    | Sum.inr (Sum.inr (Sum.inl i)) => (0, 0, -Pi.single i 1, 0, 0)
    | Sum.inr (Sum.inr (Sum.inr i)) => (0, 0, 0, -Pi.single i 1, 0)
  let gens : Finset ((Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) :=
    (Finset.univ.image Lvar) ∪ (Finset.univ.image (fun s ↦ -Lvar s)) ∪
      (Finset.univ.image Lslack)
  let Ccone : PointedCone ℝ ((Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) :=
    Submodule.span ℝ≥0 (gens : Set _)
  let target : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) :=
    (b, fun i ↦ if i ∈ α then -b i else 0, 0, 0, -q)
  have htarget_notMem : target ∉ Ccone := by
    intro ht
    have hmem : target ∈ Submodule.span ℝ≥0 (gens : Set _) := ht
    rw [Submodule.mem_span_finset] at hmem
    obtain ⟨f, hsupp, hsum⟩ := hmem
    have hcoeff_exists : ∃ (p : Fin n → ℝ) (lam : Fin m → ℝ) (s₁ s₂ s₃ s₄ : Fin m → ℝ),
        (∀ i, 0 ≤ s₁ i) ∧ (∀ i, 0 ≤ s₂ i) ∧ (∀ i, 0 ≤ s₃ i) ∧ (∀ i, 0 ≤ s₄ i) ∧
        (∀ i, (A *ᵥ p) i - s₁ i = b i) ∧
        (∀ i, (if i ∈ α then -(A *ᵥ p) i else 0) - s₂ i = (if i ∈ α then -b i else 0)) ∧
        (∀ i, lam i - s₃ i = 0) ∧
        (∀ i, (if i ∉ α then -lam i else 0) - s₄ i = 0) ∧
        (Q *ᵥ p - Aᵀ *ᵥ lam = -q) := by
      have hgens : ∀ v ∈ gens, ∃ (pv : Fin n → ℝ) (lv : Fin m → ℝ) (s₁v s₂v s₃v s₄v : Fin m → ℝ),
          (∀ i, 0 ≤ s₁v i) ∧ (∀ i, 0 ≤ s₂v i) ∧ (∀ i, 0 ≤ s₃v i) ∧ (∀ i, 0 ≤ s₄v i) ∧
          v = (fun i ↦ (A *ᵥ pv) i - s₁v i,
               fun i ↦ (if i ∈ α then -(A *ᵥ pv) i else 0) - s₂v i,
               fun i ↦ lv i - s₃v i,
               fun i ↦ (if i ∉ α then -lv i else 0) - s₄v i,
               Q *ᵥ pv - Aᵀ *ᵥ lv) := by
        intro v hv
        rcases Finset.mem_union.mp hv with hv12 | hv3
        · rcases Finset.mem_union.mp hv12 with hv1 | hv2
          · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hv1
            rcases s with j | i₀
            · refine ⟨Pi.single j 1, 0, 0, 0, 0, 0,
                fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, ?_⟩
              ext i <;> simp [Lvar, mulVec_single]
            · refine ⟨0, Pi.single i₀ 1, 0, 0, 0, 0,
                fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, ?_⟩
              refine Prod.ext (by ext i; simp [Lvar]) (Prod.ext (by ext i; simp [Lvar])
                (Prod.ext (by ext i; simp [Lvar]) (Prod.ext (by
                  ext i; simp only [Lvar, Pi.single_apply]
                  by_cases hi : i ∈ α <;> by_cases hEq : i = i₀ <;> simp [hi, hEq])
                  (by ext k; simp [Lvar, mulVec_single]))))
          · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hv2
            rcases s with j | i₀
            · refine ⟨-Pi.single j 1, 0, 0, 0, 0, 0,
                fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, ?_⟩
              refine Prod.ext
                (by ext i; simp [Lvar, mulVec_neg, mulVec_single])
                (Prod.ext
                  (by ext i; by_cases hi : i ∈ α <;> simp [Lvar, hi, mulVec_neg, mulVec_single])
                  (Prod.ext (by ext i; simp [Lvar]) (Prod.ext (by ext i; simp [Lvar])
                    (by ext k; simp [Lvar, mulVec_neg, mulVec_single]))))
            · refine ⟨0, -Pi.single i₀ 1, 0, 0, 0, 0,
                fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, ?_⟩
              refine Prod.ext (by ext i; simp [Lvar])
                (Prod.ext (by ext i; simp [Lvar])
                  (Prod.ext (by ext i; simp [Lvar, Pi.single_apply])
                    (Prod.ext (by
                      ext i; simp only [Lvar, Pi.neg_apply, Pi.single_apply]
                      by_cases hEq : i = i₀
                      · subst hEq; by_cases hi : i ∈ α <;> simp [hi]
                      · by_cases hi : i ∈ α <;> simp [hi, hEq])
                      (by ext k; simp [Lvar, mulVec_neg, mulVec_single]))))
        · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hv3
          rcases s with i₀ | i₀ | i₀ | i₀
          · refine ⟨0, 0, Pi.single i₀ 1, 0, 0, 0,
              fun i ↦ by simp only [Pi.single_apply]; split_ifs <;> norm_num,
              fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, ?_⟩
            refine Prod.ext (by ext i; simp [Lslack])
              (Prod.ext (by ext i; simp [Lslack])
                (Prod.ext (by ext i; simp [Lslack])
                  (Prod.ext (by ext i; simp [Lslack]) (by ext k; simp [Lslack]))))
          · refine ⟨0, 0, 0, Pi.single i₀ 1, 0, 0,
              fun _ ↦ le_rfl,
              fun i ↦ by simp only [Pi.single_apply]; split_ifs <;> norm_num,
              fun _ ↦ le_rfl, fun _ ↦ le_rfl, ?_⟩
            refine Prod.ext (by ext i; simp [Lslack])
              (Prod.ext (by ext i; simp [Lslack])
                (Prod.ext (by ext i; simp [Lslack])
                  (Prod.ext (by ext i; simp [Lslack]) (by ext k; simp [Lslack]))))
          · refine ⟨0, 0, 0, 0, Pi.single i₀ 1, 0,
              fun _ ↦ le_rfl, fun _ ↦ le_rfl,
              fun i ↦ by simp only [Pi.single_apply]; split_ifs <;> norm_num,
              fun _ ↦ le_rfl, ?_⟩
            refine Prod.ext (by ext i; simp [Lslack])
              (Prod.ext (by ext i; simp [Lslack])
                (Prod.ext (by ext i; simp [Lslack])
                  (Prod.ext (by ext i; simp [Lslack]) (by ext k; simp [Lslack]))))
          · refine ⟨0, 0, 0, 0, 0, Pi.single i₀ 1,
              fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
              fun i ↦ by simp only [Pi.single_apply]; split_ifs <;> norm_num, ?_⟩
            refine Prod.ext (by ext i; simp [Lslack])
              (Prod.ext (by ext i; simp [Lslack])
                (Prod.ext (by ext i; simp [Lslack])
                  (Prod.ext (by ext i; simp [Lslack]) (by ext k; simp [Lslack]))))
      choose pv lv s1v s2v s3v s4v hs1 hs2 hs3 hs4 hv_eq using
        fun v : gens ↦ hgens v.1 v.2
      let p : Fin n → ℝ := ∑ v : gens, (f v.1 : ℝ) • pv v
      let lam : Fin m → ℝ := ∑ v : gens, (f v.1 : ℝ) • lv v
      let s₁ : Fin m → ℝ := ∑ v : gens, (f v.1 : ℝ) • s1v v
      let s₂ : Fin m → ℝ := ∑ v : gens, (f v.1 : ℝ) • s2v v
      let s₃ : Fin m → ℝ := ∑ v : gens, (f v.1 : ℝ) • s3v v
      let s₄ : Fin m → ℝ := ∑ v : gens, (f v.1 : ℝ) • s4v v
      have hvec : (fun i ↦ (A *ᵥ p) i - s₁ i,
            fun i ↦ (if i ∈ α then -(A *ᵥ p) i else 0) - s₂ i,
            fun i ↦ lam i - s₃ i,
            fun i ↦ (if i ∉ α then -lam i else 0) - s₄ i,
            Q *ᵥ p - Aᵀ *ᵥ lam) = target := by
        rw [← hsum, ← Finset.sum_coe_sort gens]
        have hsum_v : ∑ v : gens, f v.1 • v.1 =
            ∑ v : gens, ((f v.1 : ℝ) • (fun i ↦ (A *ᵥ pv v) i - s1v v i,
               fun i ↦ (if i ∈ α then -(A *ᵥ pv v) i else 0) - s2v v i,
               fun i ↦ lv v i - s3v v i,
               fun i ↦ (if i ∉ α then -lv v i else 0) - s4v v i,
               Q *ᵥ pv v - Aᵀ *ᵥ lv v)) :=
          Finset.sum_congr rfl fun v _ ↦ by
            change ((f v.1 : ℝ) • v.1) = _; rw [hv_eq v]
        rw [hsum_v]
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
        · ext i
          simp [p, s₁, Prod.fst_sum, mulVec_sum, mulVec_smul, mul_sub, Finset.sum_sub_distrib]
        · ext i
          by_cases hi : i ∈ α <;>
            simp [p, s₂, hi, Prod.fst_sum, Prod.snd_sum, mulVec_sum, mulVec_smul, mul_sub,
              Finset.sum_sub_distrib]
        · ext i; simp [lam, s₃, Prod.fst_sum, Prod.snd_sum, mul_sub, Finset.sum_sub_distrib]
        · ext i
          by_cases hi : i ∈ α
          · simp [s₄, hi, Prod.fst_sum, Prod.snd_sum]
          · simp [lam, s₄, hi, Prod.fst_sum, Prod.snd_sum, mul_sub, Finset.sum_sub_distrib,
              mul_neg, Finset.sum_neg_distrib]
        · ext k
          simp [p, lam, Prod.snd_sum, mulVec_sum, mulVec_smul, mul_sub, Finset.sum_sub_distrib]
      exact ⟨p, lam, s₁, s₂, s₃, s₄,
        fun i ↦ by simpa [s₁] using Finset.sum_nonneg fun v _ ↦ mul_nonneg (f v.1).2 (hs1 v i),
        fun i ↦ by simpa [s₂] using Finset.sum_nonneg fun v _ ↦ mul_nonneg (f v.1).2 (hs2 v i),
        fun i ↦ by simpa [s₃] using Finset.sum_nonneg fun v _ ↦ mul_nonneg (f v.1).2 (hs3 v i),
        fun i ↦ by simpa [s₄] using Finset.sum_nonneg fun v _ ↦ mul_nonneg (f v.1).2 (hs4 v i),
        fun i ↦ congrFun (congrArg Prod.fst hvec) i,
        fun i ↦ congrFun (congrArg (fun z ↦ z.2.1) hvec) i,
        fun i ↦ congrFun (congrArg (fun z ↦ z.2.2.1) hvec) i,
        fun i ↦ congrFun (congrArg (fun z ↦ z.2.2.2.1) hvec) i,
        congrArg (fun z ↦ z.2.2.2.2) hvec⟩
    obtain ⟨p, lam, s₁, s₂, s₃, s₄, hs₁, hs₂, hs₃, hs₄, h1, h2, h3, h4, h5⟩ := hcoeff_exists
    have hmem_poly : (WithLp.toLp 2 p, WithLp.toLp 2 lam) ∈ kktDualPoly Q q A b α := by
      refine ⟨fun i ↦ by linarith [h1 i, hs₁ i], fun i hi ↦ ?_, fun i ↦ by linarith [h3 i, hs₃ i],
        fun i hi ↦ ?_, ?_⟩
      · have h2i := h2 i
        simp only [hi, ↓reduceIte] at h2i
        change (A *ᵥ p) i ≤ b i
        linarith [hs₂ i]
      · have h4i := h4 i
        simp only [hi, not_false_eq_true, ↓reduceIte] at h4i
        change lam i ≤ 0
        linarith [hs₄ i]
      · ext k
        have hk := congrFun h5 k
        simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hk ⊢
        linarith
    rw [hemp] at hmem_poly
    exact hmem_poly
  have hCcone_fg : Ccone.FG := ⟨gens, rfl⟩
  obtain ⟨φ, hφ_nonneg, hφ_lt⟩ := hCcone_fg.exists_cone_dual_nonneg_and_lt_zero htarget_notMem
  let φ5 : Fin n → ℝ := fun k ↦ φ (0, 0, 0, 0, Pi.single k 1)
  have hφ5_norm : 0 ≤ ‖WithLp.toLp 2 φ5‖ := norm_nonneg _
  let δ : ℝ := -φ target
  have hδ_pos : 0 < δ := neg_pos.mpr hφ_lt
  have hφ_Lvar : ∀ s, φ (Lvar s) = 0 := fun s ↦ by
    have hp : 0 ≤ φ (Lvar s) := hφ_nonneg _ (Submodule.subset_span (by
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ s))))))
    have hn : 0 ≤ φ (-Lvar s) := hφ_nonneg _ (Submodule.subset_span (by
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ s))))))
    rw [map_neg] at hn
    linarith
  have hφ_Lslack : ∀ s, 0 ≤ φ (Lslack s) := fun s ↦
    hφ_nonneg _ (Submodule.subset_span (by
      exact Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ s)))))
  have hbound : ∀ (p : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)),
      (∀ i, b i ≤ (A *ᵥ p.ofLp) i) → (∀ i ∈ α, (A *ᵥ p.ofLp) i ≤ b i) →
      (∀ i, 0 ≤ lam i) → (∀ i ∉ α, lam i ≤ 0) →
      δ ≤ ⟪WithLp.toLp 2 φ5, WithLp.toLp 2 (Q *ᵥ p.ofLp + q - Aᵀ *ᵥ lam.ofLp)⟫_ℝ := by
    intro p lam hp1 hp2 hlam1 hlam2
    let wV : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) :=
      (A *ᵥ p.ofLp, fun i ↦ if i ∈ α then -(A *ᵥ p.ofLp) i else 0,
       lam.ofLp, fun i ↦ if i ∉ α then -lam i else 0, Q *ᵥ p.ofLp - Aᵀ *ᵥ lam.ofLp)
    have hwV_eq : wV = ∑ j : Fin n, p j • Lvar (Sum.inl j) +
        ∑ i₀ : Fin m, lam i₀ • Lvar (Sum.inr i₀) := by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
      · ext i; simp [wV, Lvar, Prod.fst_sum, mulVec, dotProduct, mul_comm]
      · ext i
        by_cases hi : i ∈ α <;>
          simp [wV, Lvar, hi, Prod.fst_sum, Prod.snd_sum, mulVec, dotProduct, mul_comm]
      · ext i; simp [wV, Lvar, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
      · ext i
        by_cases hi : i ∈ α <;>
          simp [wV, Lvar, hi, Prod.fst_sum, Prod.snd_sum]
      · ext k
        simp only [wV, Lvar, Prod.snd_sum, Prod.snd_add, Prod.smul_snd, Finset.sum_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, mulVec, dotProduct,
          transpose_apply]
        rw [sub_eq_add_neg]
        congr 1
        · exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
        · rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
    have hφ_wV : φ wV = 0 := by
      rw [hwV_eq, map_add, map_sum, map_sum]
      simp [map_smul, hφ_Lvar]
    have hdiff_eq : wV - target =
        (fun i ↦ (A *ᵥ p.ofLp) i - b i,
         fun i ↦ if i ∈ α then b i - (A *ᵥ p.ofLp) i else 0,
         lam.ofLp,
         fun i ↦ if i ∉ α then -lam i else 0,
         Q *ᵥ p.ofLp + q - Aᵀ *ᵥ lam.ofLp) := by
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext (by ext i; simp [wV, target])
        (Prod.ext (by ext i; simp [wV, target]) ?_)))
      · ext i; by_cases hi : i ∈ α <;> simp [wV, target, hi]; ring
      · ext k; simp [wV, target]; ring
    have h1_term : ∀ i : Fin m, ((A *ᵥ p.ofLp) i - b i) • Lslack (Sum.inl i) =
        (((A *ᵥ p.ofLp) i - b i) • (-Pi.single i (1 : ℝ)), 0, 0, 0, 0) :=
      fun _ ↦ by simp only [Lslack, Prod.smul_mk, smul_zero]
    have h2_term : ∀ i : Fin m, (if i ∈ α then b i - (A *ᵥ p.ofLp) i else 0) •
        Lslack (Sum.inr (Sum.inl i)) =
        (0, (if i ∈ α then b i - (A *ᵥ p.ofLp) i else 0) • (-Pi.single i (1 : ℝ)), 0, 0, 0) :=
      fun _ ↦ by simp only [Lslack, Prod.smul_mk, smul_zero]
    have h3_term : ∀ i : Fin m, lam i • Lslack (Sum.inr (Sum.inr (Sum.inl i))) =
        (0, 0, lam i • (-Pi.single i (1 : ℝ)), 0, 0) :=
      fun _ ↦ by simp only [Lslack, Prod.smul_mk, smul_zero]
    have h4_term : ∀ i : Fin m, (if i ∉ α then -lam i else 0) •
        Lslack (Sum.inr (Sum.inr (Sum.inr i))) =
        (0, 0, 0, (if i ∉ α then -lam i else 0) • (-Pi.single i (1 : ℝ)), 0) :=
      fun _ ↦ by simp only [Lslack, Prod.smul_mk, smul_zero]
    have hsplit : wV - target =
        (0, 0, 0, 0, Q *ᵥ p.ofLp + q - Aᵀ *ᵥ lam.ofLp) -
          (∑ i : Fin m, ((A *ᵥ p.ofLp) i - b i) • Lslack (Sum.inl i) +
           ∑ i : Fin m, (if i ∈ α then b i - (A *ᵥ p.ofLp) i else 0) •
             Lslack (Sum.inr (Sum.inl i)) +
           ∑ i : Fin m, lam i • Lslack (Sum.inr (Sum.inr (Sum.inl i))) +
           ∑ i : Fin m, (if i ∉ α then -lam i else 0) •
             Lslack (Sum.inr (Sum.inr (Sum.inr i)))) := by
      rw [hdiff_eq]
      simp_rw [h1_term, h2_term, h3_term, h4_term]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
      · ext i
        simp only [Prod.fst_sum, Prod.fst_sub, Prod.fst_add, Finset.sum_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.single_apply, Finset.sum_const_zero,
          add_zero]
        rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hne; simp [Ne.symm hne]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · ext i
        simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
          Prod.snd_add, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
          Pi.single_apply, Finset.sum_const_zero, add_zero, zero_add]
        rw [Finset.sum_eq_single i]
        · by_cases hi : i ∈ α <;> simp [hi]
        · intro x _ hne; simp [Ne.symm hne]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · ext i
        simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
          Prod.snd_add, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
          Pi.single_apply, Finset.sum_const_zero, add_zero, zero_add]
        rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hne; simp [Ne.symm hne]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · ext i
        simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
          Prod.snd_add, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
          Pi.single_apply, Finset.sum_const_zero, add_zero, zero_add]
        rw [Finset.sum_eq_single i]
        · by_cases hi : i ∈ α <;> simp [hi]
        · intro x _ hne; simp [Ne.symm hne]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · ext k; simp [Prod.snd_sum]
    have hφ_slack_nn : 0 ≤ φ (∑ i : Fin m, ((A *ᵥ p.ofLp) i - b i) • Lslack (Sum.inl i) +
        ∑ i : Fin m, (if i ∈ α then b i - (A *ᵥ p.ofLp) i else 0) •
          Lslack (Sum.inr (Sum.inl i)) +
        ∑ i : Fin m, lam i • Lslack (Sum.inr (Sum.inr (Sum.inl i))) +
        ∑ i : Fin m, (if i ∉ α then -lam i else 0) •
          Lslack (Sum.inr (Sum.inr (Sum.inr i)))) := by
      simp only [map_add, map_sum, map_smul, smul_eq_mul]
      refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
      · exact Finset.sum_nonneg fun i _ ↦
          mul_nonneg (sub_nonneg.mpr (hp1 i)) (hφ_Lslack (Sum.inl i))
      · refine Finset.sum_nonneg fun i _ ↦
          mul_nonneg ?_ (hφ_Lslack (Sum.inr (Sum.inl i)))
        split_ifs with hi
        · exact sub_nonneg.mpr (hp2 i hi)
        · exact le_rfl
      · exact Finset.sum_nonneg fun i _ ↦
          mul_nonneg (hlam1 i) (hφ_Lslack (Sum.inr (Sum.inr (Sum.inl i))))
      · refine Finset.sum_nonneg fun i _ ↦
          mul_nonneg ?_ (hφ_Lslack (Sum.inr (Sum.inr (Sum.inr i))))
        split_ifs with hi
        · exact le_rfl
        · exact neg_nonneg.mpr (hlam2 i hi)
    have hφ_res : φ (0, 0, 0, 0, Q *ᵥ p.ofLp + q - Aᵀ *ᵥ lam.ofLp) =
        ⟪WithLp.toLp 2 φ5, WithLp.toLp 2 (Q *ᵥ p.ofLp + q - Aᵀ *ᵥ lam.ofLp)⟫_ℝ := by
      have hvec5 : ((0, 0, 0, 0, Q *ᵥ p.ofLp + q - Aᵀ *ᵥ lam.ofLp) :
            (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) =
          ∑ k : Fin n, (Q *ᵥ p.ofLp + q - Aᵀ *ᵥ lam.ofLp) k •
            ((0, 0, 0, 0, Pi.single k (1 : ℝ)) :
              (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) := by
        refine Prod.ext (by simp [Prod.fst_sum])
          (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum])
            (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum])
              (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum])
                (by ext k; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]))))
      rw [hvec5, map_sum]
      simp only [map_smul, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rfl
    have hmain := congrArg φ hsplit
    rw [map_sub, hφ_wV, zero_sub, map_sub, hφ_res] at hmain
    linarith [hφ_slack_nn]
  refine ⟨δ / (‖WithLp.toLp 2 φ5‖ + 1), div_pos hδ_pos (by positivity),
    fun p lam hp1 hp2 hlam1 hlam2 ↦ ?_⟩
  have h1 := hbound p lam hp1 hp2 hlam1 hlam2
  have h2 := real_inner_le_norm (WithLp.toLp 2 φ5)
    (WithLp.toLp 2 (Q *ᵥ p.ofLp + q - Aᵀ *ᵥ lam.ofLp))
  have h3 : δ ≤ (‖WithLp.toLp 2 φ5‖ + 1) * ‖WithLp.toLp 2 (Q *ᵥ p.ofLp + q - Aᵀ *ᵥ lam.ofLp)‖ := by
    nlinarith [norm_nonneg (WithLp.toLp 2 (Q *ᵥ p.ofLp + q - Aᵀ *ᵥ lam.ofLp))]
  exact (div_le_iff₀ (by positivity : 0 < ‖WithLp.toLp 2 φ5‖ + 1)).mpr (by linarith)

private lemma kktDualPoly_errorBound (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (α : Finset (Fin m))
    (hne : (kktDualPoly Q q A b α).Nonempty) :
    ∃ L > 0, ∀ (p : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)),
      (∀ i, b i ≤ (A *ᵥ p.ofLp) i) → (∀ i ∈ α, (A *ᵥ p.ofLp) i ≤ b i) →
      (∀ i, 0 ≤ lam i) → (∀ i ∉ α, lam i ≤ 0) →
      ∃ p' ∈ iqpKKTSet Q q A b,
        ‖p - p'‖ ≤ L * ‖WithLp.toLp 2 (Q *ᵥ p.ofLp + q - Aᵀ *ᵥ lam.ofLp)‖ := by
  classical
  let combine : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin (n + m)) :=
    fun p lam ↦ WithLp.toLp 2 (Fin.append p.ofLp lam.ofLp)
  let splitP : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ WithLp.toLp 2 (fun j ↦ w (Fin.castAdd m j))
  let splitL : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin m) :=
    fun w ↦ WithLp.toLp 2 (fun i ↦ w (Fin.natAdd n i))
  have hsplit_comb : ∀ p lam, splitP (combine p lam) = p ∧ splitL (combine p lam) = lam := by
    intro p lam
    constructor <;> ext k <;> simp [splitP, splitL, combine, Fin.append]
  have hcomb_split : ∀ w, combine (splitP w) (splitL w) = w := by
    intro w; ext k
    refine Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) k <;> simp [combine, splitP, splitL]
  have hnorm_split : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin (n + m)),
      ‖splitP w₁ - splitP w₂‖ ≤ ‖w₁ - w₂‖ := fun w₁ w₂ ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have hle : ∑ j : Fin n, (splitP w₁ j - splitP w₂ j) ^ 2 =
        ∑ j : Fin n, (w₁ (Fin.castAdd m j) - w₂ (Fin.castAdd m j)) ^ 2 := rfl
    have hsum_nm : ∑ k : Fin (n + m), (w₁ k - w₂ k) ^ 2 =
        (∑ j : Fin n, (w₁ (Fin.castAdd m j) - w₂ (Fin.castAdd m j)) ^ 2) +
          (∑ i : Fin m, (w₁ (Fin.natAdd n i) - w₂ (Fin.natAdd n i)) ^ 2) :=
      Fin.sum_univ_add _
    change ∑ j : Fin n, (w₁ (Fin.castAdd m j) - w₂ (Fin.castAdd m j)) ^ 2 ≤
      ∑ k : Fin (n + m), (w₁ k - w₂ k) ^ 2
    rw [hsum_nm]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let ι := Fin m ⊕ α ⊕ Fin m ⊕ {i : Fin m // i ∉ α} ⊕ Fin n ⊕ Fin n
  let c : ι → EuclideanSpace ℝ (Fin (n + m)) := fun idx ↦ match idx with
    | Sum.inl i => combine (WithLp.toLp 2 (A i)) (WithLp.toLp 2 0)
    | Sum.inr (Sum.inl i) => combine (WithLp.toLp 2 (-(A i.1))) (WithLp.toLp 2 0)
    | Sum.inr (Sum.inr (Sum.inl i)) => combine (WithLp.toLp 2 0) (WithLp.toLp 2 (Pi.single i 1))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) =>
        combine (WithLp.toLp 2 0) (WithLp.toLp 2 (-Pi.single i.1 1))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) =>
        combine (WithLp.toLp 2 (Q k)) (WithLp.toLp 2 (-Aᵀ k))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))) =>
        combine (WithLp.toLp 2 (-Q k)) (WithLp.toLp 2 (Aᵀ k))
  let d : ι → ℝ := fun idx ↦ match idx with
    | Sum.inl i => b i
    | Sum.inr (Sum.inl i) => -b i.1
    | Sum.inr (Sum.inr (Sum.inl _)) => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) => -q k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))) => q k
  have hinner_comb : ∀ (u₁ u₂ : Fin n → ℝ) (v₁ v₂ : Fin m → ℝ),
      ⟪combine (WithLp.toLp 2 u₁) (WithLp.toLp 2 v₁),
        combine (WithLp.toLp 2 u₂) (WithLp.toLp 2 v₂)⟫_ℝ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by
    intro u₁ u₂ v₁ v₂
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, combine, Fin.sum_univ_add,
      Fin.append_left, Fin.append_right, dotProduct]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
      (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  have hmem_iff : ∀ w : EuclideanSpace ℝ (Fin (n + m)),
      (∀ idx : ι, d idx ≤ ⟪c idx, w⟫_ℝ) ↔ (splitP w, splitL w) ∈ kktDualPoly Q q A b α := by
    intro w
    have hw : w = combine (WithLp.toLp 2 (splitP w).ofLp) (WithLp.toLp 2 (splitL w).ofLp) :=
      (hcomb_split w).symm
    have hiff_c : ∀ idx : ι, ⟪c idx, w⟫_ℝ = match idx with
        | Sum.inl i => (A *ᵥ (splitP w).ofLp) i
        | Sum.inr (Sum.inl i) => -(A *ᵥ (splitP w).ofLp) i.1
        | Sum.inr (Sum.inr (Sum.inl i)) => (splitL w) i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => -(splitL w) i.1
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) =>
            (Q *ᵥ (splitP w).ofLp - Aᵀ *ᵥ (splitL w).ofLp) k
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))) =>
            -(Q *ᵥ (splitP w).ofLp - Aᵀ *ᵥ (splitL w).ofLp) k := fun idx ↦ by
      conv_lhs => rw [hw]
      rcases idx with i | i | i | i | k | k
      · simp only [c, hinner_comb, zero_dotProduct, add_zero]; rfl
      · simp only [c, hinner_comb, zero_dotProduct, add_zero, neg_dotProduct]; rfl
      · simp only [c, hinner_comb, zero_dotProduct, zero_add, single_dotProduct, one_mul]
      · simp only [c, hinner_comb, zero_dotProduct, zero_add, neg_dotProduct, single_dotProduct,
          one_mul]
      · simp only [c, hinner_comb, mulVec, dotProduct, Pi.neg_apply, Pi.sub_apply, neg_mul,
          Finset.sum_neg_distrib]; ring
      · simp only [c, hinner_comb, mulVec, dotProduct, Pi.neg_apply, Pi.sub_apply, neg_mul,
          Finset.sum_neg_distrib]; ring
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun i ↦ ?_, fun i hi ↦ ?_, ?_⟩
      · have hle := h (Sum.inl i)
        rw [hiff_c (Sum.inl i)] at hle
        exact hle
      · have hle := h (Sum.inr (Sum.inl ⟨i, hi⟩))
        rw [hiff_c (Sum.inr (Sum.inl ⟨i, hi⟩))] at hle
        change -b i ≤ -(A *ᵥ (splitP w).ofLp) i at hle
        change (A *ᵥ (splitP w).ofLp) i ≤ b i; linarith
      · have hle := h (Sum.inr (Sum.inr (Sum.inl i)))
        rw [hiff_c (Sum.inr (Sum.inr (Sum.inl i)))] at hle
        exact hle
      · have hle := h (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, hi⟩))))
        rw [hiff_c (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, hi⟩))))] at hle
        change 0 ≤ -(splitL w) i at hle
        change (splitL w) i ≤ 0; linarith
      · ext k
        have h1 := h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
        have h2 := h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))))
        rw [hiff_c (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))] at h1
        rw [hiff_c (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))))] at h2
        change -q k ≤ (Q *ᵥ (splitP w).ofLp) k - (Aᵀ *ᵥ (splitL w).ofLp) k at h1
        change q k ≤ -((Q *ᵥ (splitP w).ofLp) k - (Aᵀ *ᵥ (splitL w).ofLp) k) at h2
        change (Q *ᵥ (splitP w).ofLp) k + q k - (Aᵀ *ᵥ (splitL w).ofLp) k = 0
        linarith
    · rintro ⟨hp1, hp2, hl1, hl2, hstat⟩ idx
      rw [hiff_c]
      rcases idx with i | i | i | i | k | k
      · exact hp1 i
      · dsimp [d]; linarith [hp2 i.1 i.2]
      · exact hl1 i
      · dsimp [d]; linarith [hl2 i.1 i.2]
      · have hk := congrFun hstat k
        simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply] at hk
        dsimp [d]; linarith
      · have hk := congrFun hstat k
        simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply] at hk
        dsimp [d]; linarith
  have hP_ne : {w : EuclideanSpace ℝ (Fin (n + m)) | ∀ idx : ι, d idx ≤ ⟪c idx, w⟫_ℝ}.Nonempty := by
    obtain ⟨⟨p₀, lam₀⟩, hmem⟩ := hne
    refine ⟨combine p₀ lam₀, (hmem_iff (combine p₀ lam₀)).mpr ?_⟩
    simpa [(hsplit_comb p₀ lam₀).1, (hsplit_comb p₀ lam₀).2] using hmem
  obtain ⟨L, hL_pos, hL⟩ := hoffman_polyhedron_errorBound c d hP_ne
  refine ⟨L, hL_pos, fun p lam hp1 hp2 hl1 hl2 ↦ ?_⟩
  set r := ‖WithLp.toLp 2 (Q *ᵥ p.ofLp + q - Aᵀ *ᵥ lam.ofLp)‖
  have hw_viol : ∀ idx : ι, d idx - r ≤ ⟪c idx, combine p lam⟫_ℝ := fun idx ↦ by
    have hle_coord : ∀ k, |(Q *ᵥ p.ofLp + q - Aᵀ *ᵥ lam.ofLp) k| ≤ r := fun k ↦ by
      have h0 := PiLp.norm_apply_le (WithLp.toLp 2 (Q *ᵥ p.ofLp + q - Aᵀ *ᵥ lam.ofLp)) k
      change |(Q *ᵥ p.ofLp + q - Aᵀ *ᵥ lam.ofLp) k| ≤ r at h0
      exact h0
    have hw_c : ∀ idx : ι, ⟪c idx, combine p lam⟫_ℝ = match idx with
        | Sum.inl i => (A *ᵥ p.ofLp) i
        | Sum.inr (Sum.inl i) => -(A *ᵥ p.ofLp) i.1
        | Sum.inr (Sum.inr (Sum.inl i)) => lam i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => -lam i.1
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) => (Q *ᵥ p.ofLp - Aᵀ *ᵥ lam.ofLp) k
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))) =>
            -(Q *ᵥ p.ofLp - Aᵀ *ᵥ lam.ofLp) k := fun idx ↦ by
      have h0 : combine p lam = combine (WithLp.toLp 2 p.ofLp) (WithLp.toLp 2 lam.ofLp) := rfl
      rw [h0]
      rcases idx with i | i | i | i | k | k
      · simp only [c, hinner_comb, zero_dotProduct, add_zero]; rfl
      · simp only [c, hinner_comb, zero_dotProduct, add_zero, neg_dotProduct]; rfl
      · simp only [c, hinner_comb, zero_dotProduct, zero_add, single_dotProduct, one_mul]
      · simp only [c, hinner_comb, zero_dotProduct, zero_add, neg_dotProduct, single_dotProduct,
          one_mul]
      · simp only [c, hinner_comb, mulVec, dotProduct, Pi.neg_apply, Pi.sub_apply, neg_mul,
          Finset.sum_neg_distrib]; ring
      · simp only [c, hinner_comb, mulVec, dotProduct, Pi.neg_apply, Pi.sub_apply, neg_mul,
          Finset.sum_neg_distrib]; ring
    rw [hw_c]
    rcases idx with i | i | i | i | k | k
    · dsimp [d]; linarith [hp1 i, norm_nonneg (WithLp.toLp 2 (Q *ᵥ p.ofLp + q - Aᵀ *ᵥ lam.ofLp))]
    · dsimp [d]
      linarith [hp2 i.1 i.2, norm_nonneg (WithLp.toLp 2 (Q *ᵥ p.ofLp + q - Aᵀ *ᵥ lam.ofLp))]
    · dsimp [d]; linarith [hl1 i, norm_nonneg (WithLp.toLp 2 (Q *ᵥ p.ofLp + q - Aᵀ *ᵥ lam.ofLp))]
    · dsimp [d]
      linarith [hl2 i.1 i.2, norm_nonneg (WithLp.toLp 2 (Q *ᵥ p.ofLp + q - Aᵀ *ᵥ lam.ofLp))]
    · have hk := (abs_le.mp (hle_coord k)).1
      simp only [Pi.sub_apply, Pi.add_apply] at hk
      dsimp [d]; linarith
    · have hk := (abs_le.mp (hle_coord k)).2
      simp only [Pi.sub_apply, Pi.add_apply] at hk
      dsimp [d]; linarith
  obtain ⟨w', hw'_mem, hw'_dist⟩ := hL (combine p lam) r (norm_nonneg _) hw_viol
  have hkkt' := (hmem_iff w').mp hw'_mem
  have hp'_kkt : splitP w' ∈ iqpKKTSet Q q A b := by
    rw [mem_iqpKKTSet_iff, isStationaryPoint_iff_exists_isIQPKKTPoint]
    refine ⟨(splitL w').ofLp, isIQPKKTPoint_iff.mpr ⟨mem_iqpConstraintSet_iff.mpr hkkt'.1,
      hkkt'.2.2.1, fun i ↦ ?_, by simpa [add_comm] using hkkt'.2.2.2.2⟩⟩
    by_cases hi : i ∈ α
    · have heq : (A *ᵥ (splitP w').ofLp) i = b i :=
        le_antisymm (hkkt'.2.1 i hi) (hkkt'.1 i)
      simp [heq]
    · have hl0 : (splitL w') i = 0 :=
        le_antisymm (hkkt'.2.2.2.1 i hi) (hkkt'.2.2.1 i)
      simp [hl0]
  refine ⟨splitP w', hp'_kkt, ?_⟩
  calc ‖p - splitP w'‖ = ‖splitP (combine p lam) - splitP w'‖ := by rw [(hsplit_comb p lam).1]
    _ ≤ ‖combine p lam - w'‖ := hnorm_split _ _
    _ ≤ L * r := hw'_dist

/-- For any `ρ > 0`, if `C^*` is nonempty, then there exist `ε > 0` and `ℓ > 0` such that
`Metric.infDist x (iqpKKTSet Q q A b) ≤ ℓ * ‖x - iqpProj A b (x - ρ⁻¹ • iqpGrad Q q x)‖`
for all `x ∈ C` with `‖x - iqpProj A b (x - ρ⁻¹ • iqpGrad Q q x)‖ ≤ ε`. -/
theorem luoTseng_kkt_errorBound (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hne : (iqpKKTSet Q q A b).Nonempty) :
    ∃ ε > 0, ∃ ℓ > 0, ∀ x ∈ iqpConstraintSet A b,
      ‖x - iqpProj A b (x - ρ⁻¹ • iqpGrad Q q x)‖ ≤ ε →
      Metric.infDist x (iqpKKTSet Q q A b) ≤
        ℓ * ‖x - iqpProj A b (x - ρ⁻¹ • iqpGrad Q q x)‖ := by
  classical
  have hC_ne : (iqpConstraintSet A b).Nonempty :=
    let ⟨x₀, hx₀⟩ := hne; ⟨x₀, hx₀.1⟩
  let Mres : Matrix (Fin n) (Fin n) ℝ := ρ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q
  let Cmat : ℝ := ‖toEuclideanCLM (𝕜 := ℝ) Mres‖ + 1
  have hCmat_pos : 0 < Cmat := by positivity
  let epsOf : Finset (Fin m) → ℝ := fun α ↦
    if h : kktDualPoly Q q A b α = ∅ then
      Classical.choose (exists_pos_residual_of_kktDualPoly_empty Q q A b α h)
    else 1
  have hepsOf_pos : ∀ α : Finset (Fin m), 0 < epsOf α := fun α ↦ by
    dsimp [epsOf]; split_ifs with h
    · exact (Classical.choose_spec (exists_pos_residual_of_kktDualPoly_empty Q q A b α h)).1
    · exact one_pos
  have hepsOf_bound : ∀ α : Finset (Fin m), kktDualPoly Q q A b α = ∅ →
      ∀ (p : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)),
        (∀ i, b i ≤ (A *ᵥ p.ofLp) i) → (∀ i ∈ α, (A *ᵥ p.ofLp) i ≤ b i) →
        (∀ i, 0 ≤ lam i) → (∀ i ∉ α, lam i ≤ 0) →
        epsOf α ≤ ‖WithLp.toLp 2 (Q *ᵥ p.ofLp + q - Aᵀ *ᵥ lam.ofLp)‖ :=
    fun α h p lam hp1 hp2 hl1 hl2 ↦ by
      dsimp [epsOf]; split_ifs
      exact (Classical.choose_spec (exists_pos_residual_of_kktDualPoly_empty Q q A b α h)).2
        p lam hp1 hp2 hl1 hl2
  let lOf : Finset (Fin m) → ℝ := fun α ↦
    if h : (kktDualPoly Q q A b α).Nonempty then
      Classical.choose (kktDualPoly_errorBound Q q A b α h)
    else 1
  have hlOf_pos : ∀ α : Finset (Fin m), 0 < lOf α := fun α ↦ by
    dsimp [lOf]; split_ifs with h
    · exact (Classical.choose_spec (kktDualPoly_errorBound Q q A b α h)).1
    · exact one_pos
  have hlOf_bound : ∀ α : Finset (Fin m), (kktDualPoly Q q A b α).Nonempty →
      ∀ (p : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)),
        (∀ i, b i ≤ (A *ᵥ p.ofLp) i) → (∀ i ∈ α, (A *ᵥ p.ofLp) i ≤ b i) →
        (∀ i, 0 ≤ lam i) → (∀ i ∉ α, lam i ≤ 0) →
        ∃ p' ∈ iqpKKTSet Q q A b,
          ‖p - p'‖ ≤ lOf α * ‖WithLp.toLp 2 (Q *ᵥ p.ofLp + q - Aᵀ *ᵥ lam.ofLp)‖ :=
    fun α h p lam hp1 hp2 hl1 hl2 ↦ by
      dsimp [lOf]; split_ifs
      exact (Classical.choose_spec (kktDualPoly_errorBound Q q A b α h)).2 p lam hp1 hp2 hl1 hl2
  let epsMin : ℝ := Finset.univ.inf' Finset.univ_nonempty epsOf
  have hepsMin_pos : 0 < epsMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun α _ ↦ hepsOf_pos α
  let lMax : ℝ := Finset.univ.sup' Finset.univ_nonempty lOf
  have hlMax_pos : 0 < lMax := by
    have h0 := hlOf_pos ∅
    exact h0.trans_le (Finset.le_sup' lOf (Finset.mem_univ ∅))
  let ε : ℝ := epsMin / (2 * Cmat)
  let ℓ : ℝ := 1 + lMax * Cmat
  have hε_pos : 0 < ε := div_pos hepsMin_pos (mul_pos two_pos hCmat_pos)
  have hℓ_pos : 0 < ℓ := by positivity
  refine ⟨ε, hε_pos, ℓ, hℓ_pos, fun x _ hx_res ↦ ?_⟩
  set p := iqpProj A b (x - ρ⁻¹ • iqpGrad Q q x)
  have hp_proj : p ∈ iqpConstraintSet A b ∧
      ∀ y ∈ iqpConstraintSet A b, ⟪(x - ρ⁻¹ • iqpGrad Q q x) - p, y - p⟫_ℝ ≤ 0 :=
    (eq_iqpProj_iff hC_ne).mp rfl
  let gvec : Fin n → ℝ := Q *ᵥ x.ofLp + q - ρ • (x.ofLp - p.ofLp)
  have hp_stat : IsStationaryPoint (0 : Matrix (Fin n) (Fin n) ℝ) gvec A b p := by
    rw [isStationaryPoint_iff]
    refine ⟨hp_proj.1, fun y hy ↦ ?_⟩
    have hin := hp_proj.2 y hy
    have hgrad_eq : iqpGrad (0 : Matrix (Fin n) (Fin n) ℝ) gvec p =
        iqpGrad Q q x - ρ • (x - p) := by
      ext i
      simp only [iqpGrad_apply, zero_mulVec, Pi.zero_apply, zero_add, gvec, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.smul_apply]
    have hscale : iqpGrad Q q x - ρ • (x - p) = (-ρ) • ((x - ρ⁻¹ • iqpGrad Q q x) - p) := by
      ext i
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, iqpGrad_apply]
      field_simp [hρ.ne']
      ring
    rw [hgrad_eq, hscale, real_inner_smul_left]
    nlinarith
  obtain ⟨lam0, hlam0⟩ := (isStationaryPoint_iff_exists_isIQPKKTPoint _ _ _ _ _).mp hp_stat
  obtain ⟨hp_mem, hlam_nn, hlam_comp, hlam_stat⟩ := isIQPKKTPoint_iff.mp hlam0
  let lam : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 lam0
  let α : Finset (Fin m) := Finset.univ.filter (fun i ↦ (A *ᵥ p.ofLp) i = b i)
  have hp1 : ∀ i, b i ≤ (A *ᵥ p.ofLp) i := mem_iqpConstraintSet_iff.mp hp_mem
  have hp2 : ∀ i ∈ α, (A *ᵥ p.ofLp) i ≤ b i := fun i hi ↦
    (Finset.mem_filter.mp hi).2.le
  have hl1 : ∀ i, 0 ≤ lam i := hlam_nn
  have hl2 : ∀ i ∉ α, lam i ≤ 0 := fun i hi ↦ by
    have hne_i : (A *ᵥ p.ofLp) i - b i ≠ 0 := fun heq ↦
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_eq_zero.mp heq⟩)
    exact ((mul_eq_zero.mp (hlam_comp i)).resolve_right hne_i).le
  have hres_eq : WithLp.toLp 2 (Q *ᵥ p.ofLp + q - Aᵀ *ᵥ lam.ofLp) =
      Mres.toEuclideanLin (x - p) := by
    have hstat0 : Q *ᵥ x.ofLp + q - ρ • (x.ofLp - p.ofLp) - Aᵀ *ᵥ lam.ofLp = 0 := by
      simpa [gvec, zero_mulVec, add_zero] using hlam_stat
    have hsub : (x - p).ofLp = x.ofLp - p.ofLp := rfl
    ext k
    have hk := congrFun hstat0 k
    simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      toLpLin_apply, Mres, hsub, sub_mulVec, mulVec_sub, smul_mulVec, one_mulVec] at hk ⊢
    linarith
  have hres_le : ‖WithLp.toLp 2 (Q *ᵥ p.ofLp + q - Aᵀ *ᵥ lam.ofLp)‖ ≤ Cmat * ‖x - p‖ := by
    rw [hres_eq]
    calc ‖Mres.toEuclideanLin (x - p)‖
        ≤ ‖toEuclideanCLM (𝕜 := ℝ) Mres‖ * ‖x - p‖ :=
          (toEuclideanCLM (𝕜 := ℝ) Mres).le_opNorm (x - p)
      _ ≤ Cmat * ‖x - p‖ :=
          mul_le_mul_of_nonneg_right (by dsimp [Cmat]; linarith) (norm_nonneg _)
  have hα_ne : (kktDualPoly Q q A b α).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hpos_res := hepsOf_bound α hemp p lam hp1 hp2 hl1 hl2
    have heps_le : epsMin ≤ epsOf α := Finset.inf'_le epsOf (Finset.mem_univ α)
    have hlt : ‖WithLp.toLp 2 (Q *ᵥ p.ofLp + q - Aᵀ *ᵥ lam.ofLp)‖ < epsMin := by
      calc ‖WithLp.toLp 2 (Q *ᵥ p.ofLp + q - Aᵀ *ᵥ lam.ofLp)‖
          ≤ Cmat * ‖x - p‖ := hres_le
        _ ≤ Cmat * ε := mul_le_mul_of_nonneg_left hx_res hCmat_pos.le
        _ = epsMin / 2 := by dsimp [ε]; field_simp [hCmat_pos.ne']
        _ < epsMin := half_lt_self hepsMin_pos
    linarith
  obtain ⟨p', hp'_kkt, hp'_dist⟩ := hlOf_bound α hα_ne p lam hp1 hp2 hl1 hl2
  have hl_le : lOf α ≤ lMax := Finset.le_sup' lOf (Finset.mem_univ α)
  have hinf_le : Metric.infDist x (iqpKKTSet Q q A b) ≤ dist x p' :=
    Metric.infDist_le_dist_of_mem hp'_kkt
  have hmul_le : lOf α * (Cmat * ‖x - p‖) ≤ lMax * (Cmat * ‖x - p‖) :=
    mul_le_mul_of_nonneg_right hl_le (mul_nonneg hCmat_pos.le (norm_nonneg (x - p)))
  have hp_le : ‖p - p'‖ ≤ lOf α * (Cmat * ‖x - p‖) :=
    hp'_dist.trans (mul_le_mul_of_nonneg_left hres_le (hlOf_pos α).le)
  calc Metric.infDist x (iqpKKTSet Q q A b)
      ≤ ‖x - p'‖ := by simpa [dist_eq_norm] using hinf_le
    _ ≤ ‖x - p‖ + ‖p - p'‖ := norm_sub_le_norm_sub_add_norm_sub x p p'
    _ ≤ ‖x - p‖ + lOf α * (Cmat * ‖x - p‖) := by linarith
    _ ≤ ‖x - p‖ + lMax * (Cmat * ‖x - p‖) := by linarith
    _ = ℓ * ‖x - p‖ := by dsimp [ℓ]; ring

end LuoTsengErrorBound

end Papers.arxiv_1810_02044

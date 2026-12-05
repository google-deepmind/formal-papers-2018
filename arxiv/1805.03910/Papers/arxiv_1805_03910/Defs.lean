module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Herzet, M. Diallo, P. Héas, "A
   Mathematical Characterization of the Performance of the 'Multi-Slice' Projector",
   arXiv:1805.03910v1 (submitted 2018-05-10), https://arxiv.org/abs/1805.03910v1. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD

/-!
# Multi-Slice Variational Setup, Gram SVD, and Adapted Bases

This module formalizes the foundational Hilbert-space setting of the multi-slice projector from
Herzet, Diallo, and Héas (Sections 1, 2, and Subsection 3.1 of `CRM_MSROM.tex`,
`arXiv:1805.03910v1`, submitted 2018-05-10). Over a general real Hilbert space `H`, it defines the
continuous variational problem, the Petrov-Galerkin approximation, nested approximation subspaces
`V_k`, slices, multi-slice feasibility and optimality, Riesz representers of the observation
functionals, the Gram matrix and its singular values, SVD-adapted bases `v_j^*` and `a_j^*`, the
orthogonal sensitivity constant `γ`, true subspace distances `ε_k`, and the coordinate-box bounds
`δ_j`.

## Main declarations

* `Papers.arxiv_1805_03910.IsVariationalSol`, `Papers.arxiv_1805_03910.IsPetrovGalerkinSol`:
  continuous variational problem and Petrov-Galerkin projection predicates, with `_def` and `_iff`
  APIs.
* `Papers.arxiv_1805_03910.nestedSubspace`,
  `Papers.arxiv_1805_03910.exists_orthonormal_nestedSubspace_eq`,
  `Papers.arxiv_1805_03910.starProjection_nestedSubspace`,
  `Papers.arxiv_1805_03910.infDist_nestedSubspace_sq_of_mem`,
  `Papers.arxiv_1805_03910.infDist_nestedSubspace_sq`,
  `Papers.arxiv_1805_03910.infDist_starProjection_nestedSubspace_le`: nested subspaces spanned by
  prefixes of an orthonormal family, flag realization by an orthonormal family, explicit projection
  and squared-distance formulas, and slice-projection monotonicity.
* `Papers.arxiv_1805_03910.slice`, `Papers.arxiv_1805_03910.IsMultiSliceFeasible`,
  `Papers.arxiv_1805_03910.msCost`, `Papers.arxiv_1805_03910.IsMultiSliceSol`,
  `Papers.arxiv_1805_03910.isMultiSliceFeasible_starProjection_of_forall`: multi-slice constraint
  sets, quadratic residual cost, and multi-slice projection problem.
* `Papers.arxiv_1805_03910.rieszRep`, `Papers.arxiv_1805_03910.gramMatrix`,
  `Papers.arxiv_1805_03910.gramSingularValue`, `Papers.arxiv_1805_03910.adaptedBasisV`,
  `Papers.arxiv_1805_03910.adaptedRiesz`,
  `Papers.arxiv_1805_03910.inner_adaptedRiesz_adaptedBasisV`,
  `Papers.arxiv_1805_03910.sum_inner_adaptedRiesz_sub_sq`: Riesz representers of observation
  functionals, Gram matrix, Gram singular values, SVD-adapted bases, and biorthogonality and
  residual invariance relations.
* `Papers.arxiv_1805_03910.gammaConst`,
  `Papers.arxiv_1805_03910.sum_inner_rieszRep_sq_le_gammaConst_sq`,
  `Papers.arxiv_1805_03910.gammaConst_le_one_of_orthonormal`,
  `Papers.arxiv_1805_03910.trueDist`, `Papers.arxiv_1805_03910.deltaBound`: the orthogonal
  sensitivity constant `γ`, true subspace distances `ε_k`, and `δ_j` bounds.
* `Papers.arxiv_1805_03910.exists_multiSlice_setup_fin_two`: non-vacuity sanity check on
  `EuclideanSpace ℝ (Fin 2)` with `n = 1` and `m = 1`.

## Source correspondence

This module corresponds to `CRM_MSROM.tex` (`arXiv:1805.03910v1`, submitted 2018-05-10),
Sections 1, 2, and Subsection 3.1:
* Eq. (1): `Papers.arxiv_1805_03910.IsVariationalSol`.
* Eq. (2): `Papers.arxiv_1805_03910.IsPetrovGalerkinSol`.
* Eqs. (3)–(7): `Papers.arxiv_1805_03910.nestedSubspace`, `Papers.arxiv_1805_03910.slice`,
  `Papers.arxiv_1805_03910.IsMultiSliceFeasible`, `Papers.arxiv_1805_03910.msCost`,
  `Papers.arxiv_1805_03910.IsMultiSliceSol`.
* Eqs. (8), (10)–(12), (29)–(32), and (38): `Papers.arxiv_1805_03910.rieszRep`,
  `Papers.arxiv_1805_03910.gramMatrix`, `Papers.arxiv_1805_03910.gramSingularValue`,
  `Papers.arxiv_1805_03910.gammaConst`, `Papers.arxiv_1805_03910.adaptedBasisV`,
  `Papers.arxiv_1805_03910.adaptedRiesz`,
  `Papers.arxiv_1805_03910.inner_adaptedRiesz_adaptedBasisV`,
  `Papers.arxiv_1805_03910.infDist_starProjection_nestedSubspace_le`,
  `Papers.arxiv_1805_03910.trueDist`, `Papers.arxiv_1805_03910.deltaBound`.
-/

@[expose] public section

namespace Papers.arxiv_1805_03910

open scoped InnerProductSpace Matrix

/-! ### 1. Variational and Petrov-Galerkin Problems -/

section Variational

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Solution predicate for the continuous variational problem: `a hStar h = b h` for all
`h : H`. -/
def IsVariationalSol (a : H →L[ℝ] H →L[ℝ] ℝ) (b : H →L[ℝ] ℝ) (hStar : H) : Prop :=
  ∀ h : H, a hStar h = b h

/-- Definitional characterization of `Papers.arxiv_1805_03910.IsVariationalSol`. -/
theorem isVariationalSol_def (a : H →L[ℝ] H →L[ℝ] ℝ) (b : H →L[ℝ] ℝ) (hStar : H) :
    IsVariationalSol a b hStar ↔ ∀ h : H, a hStar h = b h :=
  Iff.rfl

/-- Simplification characterization of `Papers.arxiv_1805_03910.IsVariationalSol`. -/
@[simp, grind =]
theorem isVariationalSol_iff {a : H →L[ℝ] H →L[ℝ] ℝ} {b : H →L[ℝ] ℝ} {hStar : H} :
    IsVariationalSol a b hStar ↔ ∀ h : H, a hStar h = b h :=
  Iff.rfl

/-- Solution predicate for the Petrov-Galerkin problem on trial subspace `V` and test subspace `Z`:
`hPG ∈ V` and `a hPG h = b h` for all `h ∈ Z`. -/
def IsPetrovGalerkinSol (a : H →L[ℝ] H →L[ℝ] ℝ) (b : H →L[ℝ] ℝ)
    (V Z : Submodule ℝ H) (hPG : H) : Prop :=
  hPG ∈ V ∧ ∀ h ∈ Z, a hPG h = b h

/-- Definitional characterization of `Papers.arxiv_1805_03910.IsPetrovGalerkinSol`. -/
theorem isPetrovGalerkinSol_def (a : H →L[ℝ] H →L[ℝ] ℝ) (b : H →L[ℝ] ℝ)
    (V Z : Submodule ℝ H) (hPG : H) :
    IsPetrovGalerkinSol a b V Z hPG ↔ hPG ∈ V ∧ ∀ h ∈ Z, a hPG h = b h :=
  Iff.rfl

/-- Simplification characterization of `Papers.arxiv_1805_03910.IsPetrovGalerkinSol`. -/
@[simp, grind =]
theorem isPetrovGalerkinSol_iff {a : H →L[ℝ] H →L[ℝ] ℝ} {b : H →L[ℝ] ℝ}
    {V Z : Submodule ℝ H} {hPG : H} :
    IsPetrovGalerkinSol a b V Z hPG ↔ hPG ∈ V ∧ ∀ h ∈ Z, a hPG h = b h :=
  Iff.rfl

end Variational

/-! ### 2. Nested Subspaces, Projections, Slices, and Multi-Slice Problem -/

section NestedSubspaces

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The `k`-th nested approximation subspace spanned by the first `k` vectors of `v : Fin n → H`,
for `k : Fin (n + 1)`. -/
def nestedSubspace {n : ℕ} (v : Fin n → H) (k : Fin (n + 1)) : Submodule ℝ H :=
  Submodule.span ℝ (v '' {j : Fin n | (j : ℕ) < k})

/-- Definitional characterization of `Papers.arxiv_1805_03910.nestedSubspace`. -/
theorem nestedSubspace_def {n : ℕ} (v : Fin n → H) (k : Fin (n + 1)) :
    nestedSubspace v k = Submodule.span ℝ (v '' {j : Fin n | (j : ℕ) < k}) :=
  rfl

/-- The zeroth nested subspace is `⊥`. -/
theorem nestedSubspace_zero {n : ℕ} (v : Fin n → H) : nestedSubspace v 0 = ⊥ := by
  have hempty : ({j : Fin n | (j : ℕ) < (0 : Fin (n + 1))} : Set (Fin n)) = ∅ := by
    ext j
    simp
  rw [nestedSubspace_def, hempty, Set.image_empty, Submodule.span_empty]

/-- The last nested subspace `nestedSubspace v (Fin.last n)` equals
`Submodule.span ℝ (Set.range v)`. -/
theorem nestedSubspace_last {n : ℕ} (v : Fin n → H) :
    nestedSubspace v (Fin.last n) = Submodule.span ℝ (Set.range v) := by
  have huniv : ({j : Fin n | (j : ℕ) < (Fin.last n : Fin (n + 1))} : Set (Fin n)) = Set.univ := by
    ext j
    simp [Fin.val_last]
  rw [nestedSubspace_def, huniv, Set.image_univ]

/-- The nested subspaces `nestedSubspace v k` are monotone in `k : Fin (n + 1)`. -/
theorem monotone_nestedSubspace {n : ℕ} (v : Fin n → H) : Monotone (nestedSubspace v) := by
  intro k₁ k₂ hk
  refine Submodule.span_mono (Set.image_mono fun j hj ↦ ?_)
  exact lt_of_lt_of_le hj (Fin.val_le_of_le hk)

/-- Advancing `k : Fin n` from `k.castSucc` to `k.succ` adjoins the span of `v k`. -/
theorem nestedSubspace_succ {n : ℕ} (v : Fin n → H) (k : Fin n) :
    nestedSubspace v k.succ = nestedSubspace v k.castSucc ⊔ (ℝ ∙ v k) := by
  have hset : v '' {j : Fin n | (j : ℕ) < k.succ} =
      insert (v k) (v '' {j : Fin n | (j : ℕ) < k.castSucc}) := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Fin.val_succ, Fin.val_castSucc, Set.mem_insert_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact Or.inr ⟨j, hlt, rfl⟩
      · exact Or.inl (congrArg v (Fin.ext heq))
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨k, Nat.lt_succ_self _, rfl⟩
      · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
  rw [nestedSubspace_def, nestedSubspace_def, hset, Submodule.span_insert, sup_comm]

/-- Membership in `nestedSubspace v k` characterizes linear combinations of the first `k` vectors
of `v`. -/
theorem mem_nestedSubspace_iff {n : ℕ} (v : Fin n → H) (k : Fin (n + 1)) (h : H) :
    h ∈ nestedSubspace v k ↔
      ∃ c : Fin n → ℝ, h = ∑ j : Fin n with j.1 < k.1, c j • v j := by
  classical
  constructor
  · intro hh
    rw [nestedSubspace_def, Finsupp.mem_span_image_iff_linearCombination] at hh
    obtain ⟨l, hl, rfl⟩ := hh
    rw [Finsupp.mem_supported] at hl
    have hsub : l.support ⊆ Finset.univ.filter (fun j : Fin n ↦ j.1 < k.1) :=
      fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl hj⟩
    refine ⟨l, ?_⟩
    rw [Finsupp.linearCombination_apply]
    exact Finsupp.sum_of_support_subset l hsub (fun j c ↦ c • v j) fun _ _ ↦ zero_smul ℝ _
  · rintro ⟨c, rfl⟩
    refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩

/-- Each `nestedSubspace v k` is finite-dimensional over `ℝ`. -/
instance finiteDimensional_nestedSubspace {n : ℕ} (v : Fin n → H) (k : Fin (n + 1)) :
    FiniteDimensional ℝ (nestedSubspace v k) := by
  rw [nestedSubspace_def]
  exact FiniteDimensional.span_of_finite ℝ ((Set.toFinite _).image v)

/-- Each `nestedSubspace v k` is complete as a finite-dimensional real normed space. -/
instance completeSpace_nestedSubspace {n : ℕ} (v : Fin n → H) (k : Fin (n + 1)) :
    CompleteSpace (nestedSubspace v k) :=
  FiniteDimensional.completeSpace ℝ (nestedSubspace v k)

/-- Each `nestedSubspace v k` admits an orthogonal projection. -/
instance hasOrthogonalProjection_nestedSubspace {n : ℕ} (v : Fin n → H) (k : Fin (n + 1)) :
    (nestedSubspace v k).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- For an orthonormal family `v : Fin n → H`, the dimension of `nestedSubspace v k` equals `k`. -/
theorem finrank_nestedSubspace {n : ℕ} {v : Fin n → H} (hv : Orthonormal ℝ v)
    (k : Fin (n + 1)) : Module.finrank ℝ (nestedSubspace v k) = k := by
  classical
  let s : Set (Fin n) := {j : Fin n | (j : ℕ) < k}
  have hli : LinearIndependent ℝ (s.domRestrict v) :=
    hv.linearIndependent.comp Subtype.val Subtype.coe_injective
  have himg : Set.range (s.domRestrict v) = v '' s := by
    ext x
    simp [s]
  rw [nestedSubspace_def, ← himg, finrank_span_eq_card hli]
  have hcard : Fintype.card s = (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k).card :=
    Fintype.card_ofFinset (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k) fun j ↦ by simp [s]
  rw [hcard, Fin.card_filter_val_lt]
  exact min_eq_right (Nat.lt_succ_iff.mp k.isLt)

/-- Any nested flag of subspaces `V : Fin (n + 1) → Submodule ℝ H` starting at `⊥` with
`finrank ℝ (V k) = k` is realized by `nestedSubspace v` for some orthonormal family `v : Fin n → H`.
-/
theorem exists_orthonormal_nestedSubspace_eq {n : ℕ} (V : Fin (n + 1) → Submodule ℝ H)
    (hV0 : V 0 = ⊥) (hVmono : Monotone V)
    (hVdim : ∀ k : Fin (n + 1), Module.finrank ℝ (V k) = k) :
    ∃ v : Fin n → H, Orthonormal ℝ v ∧ ∀ k : Fin (n + 1), nestedSubspace v k = V k := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, orthonormal_iff_ite.mpr fun i ↦ Fin.elim0 i, fun k ↦ ?_⟩
    obtain rfl : k = 0 := Fin.eq_zero k
    rw [nestedSubspace_zero, hV0]
  | succ n ih =>
    let V' : Fin (n + 1) → Submodule ℝ H := fun k ↦ V k.castSucc
    have hV'mono : Monotone V' := fun a b hab ↦ hVmono (Fin.castSucc_le_castSucc_iff.mpr hab)
    have hV'dim : ∀ k : Fin (n + 1), Module.finrank ℝ (V' k) = k := fun k ↦ by
      simpa [V'] using hVdim k.castSucc
    obtain ⟨v', hv', hV'⟩ := ih V' hV0 hV'mono hV'dim
    let K₁ : Submodule ℝ H := V (Fin.last n).castSucc
    let K₂ : Submodule ℝ H := V (Fin.last (n + 1))
    have hK₁ : K₁ = nestedSubspace v' (Fin.last n) := (hV' (Fin.last n)).symm
    have hle : K₁ ≤ K₂ := hVmono (Fin.le_last _)
    have hdimK₂ : Module.finrank ℝ K₂ = n + 1 := by
      simpa [K₂] using hVdim (Fin.last (n + 1))
    have hdimK₁ : Module.finrank ℝ K₁ = n := by
      simpa [K₁] using hVdim (Fin.last n).castSucc
    have : FiniteDimensional ℝ K₂ :=
      Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ K₂)
    have : K₁.HasOrthogonalProjection := by
      rw [hK₁]
      infer_instance
    have hdim_comp : Module.finrank ℝ (K₁ᗮ ⊓ K₂ : Submodule ℝ H) = 1 := by
      have hadd := Submodule.finrank_add_inf_finrank_orthogonal hle
      rw [hdimK₁, hdimK₂] at hadd
      omega
    have : Nontrivial (K₁ᗮ ⊓ K₂ : Submodule ℝ H) :=
      Module.nontrivial_of_finrank_pos
        (by omega : 0 < Module.finrank ℝ (K₁ᗮ ⊓ K₂ : Submodule ℝ H))
    obtain ⟨w, hw⟩ := exists_ne (0 : (K₁ᗮ ⊓ K₂ : Submodule ℝ H))
    have hw_ne : (w : H) ≠ 0 := Subtype.coe_ne_coe.mpr hw
    let u : H := ‖(w : H)‖⁻¹ • (w : H)
    have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hw_ne
    have hu_mem : u ∈ (K₁ᗮ ⊓ K₂ : Submodule ℝ H) := Submodule.smul_mem _ _ w.2
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hu_norm
      norm_num at hu_norm
    have hcomp_eq : (K₁ᗮ ⊓ K₂ : Submodule ℝ H) = ℝ ∙ u :=
      eq_span_singleton_of_mem_of_finrank_eq_one hdim_comp hu_mem hu_ne
    have hsup : K₁ ⊔ (ℝ ∙ u) = K₂ := by
      rw [← hcomp_eq]
      exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle
    let v : Fin (n + 1) → H := Fin.snoc v' u
    have hv_ortho : Orthonormal ℝ v := by
      rw [orthonormal_iff_ite]
      intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp [v, hu_norm]
      · have hvj : v' j' ∈ K₁ := by
          rw [hK₁, nestedSubspace_last]
          exact Submodule.subset_span ⟨j', rfl⟩
        have hne : (Fin.last n : Fin (n + 1)) ≠ j'.castSucc := (Fin.castSucc_lt_last j').ne'
        simp [v, hne, Submodule.inner_left_of_mem_orthogonal hvj hu_mem.1]
      · have hvi : v' i' ∈ K₁ := by
          rw [hK₁, nestedSubspace_last]
          exact Submodule.subset_span ⟨i', rfl⟩
        have hne : i'.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last i').ne
        simp [v, hne, Submodule.inner_right_of_mem_orthogonal hvi hu_mem.1]
      · simpa [v, Fin.castSucc_inj] using (orthonormal_iff_ite.mp hv') i' j'
    refine ⟨v, hv_ortho, fun k ↦ ?_⟩
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k
    · have hrange : Set.range v = Set.range v' ∪ {u} := by
        ext x
        simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨j, rfl⟩
          refine Fin.lastCases (Or.inr ?_) (fun j' ↦ Or.inl ⟨j', ?_⟩) j
          · simp [v]
          · simp [v]
        · rintro (⟨j', rfl⟩ | rfl)
          · exact ⟨j'.castSucc, by simp [v]⟩
          · exact ⟨Fin.last n, by simp [v]⟩
      rw [nestedSubspace_last, hrange, Submodule.span_union, ← nestedSubspace_last v', ← hK₁]
      exact hsup
    · have himg : v '' {j : Fin (n + 1) | (j : ℕ) < k'.castSucc} =
          v' '' {j : Fin n | (j : ℕ) < k'} := by
        ext x
        simp only [Set.mem_image, Set.mem_ofPred_eq, Fin.val_castSucc]
        constructor
        · rintro ⟨j, hj, rfl⟩
          have hjn : (j : ℕ) < n := lt_of_lt_of_le hj (Nat.lt_succ_iff.mp k'.isLt)
          refine ⟨⟨j, hjn⟩, hj, ?_⟩
          have hj_eq : j = (⟨j.1, hjn⟩ : Fin n).castSucc := Fin.ext rfl
          have hsnoc : v (⟨j.1, hjn⟩ : Fin n).castSucc = v' ⟨j, hjn⟩ := by
            simp only [v, Fin.snoc_castSucc]
          exact hsnoc.symm.trans (congrArg v hj_eq.symm)
        · rintro ⟨j, hj, rfl⟩
          exact ⟨j.castSucc, hj, by simp [v]⟩
      rw [nestedSubspace_def, himg, ← nestedSubspace_def]
      exact hV' k'

/-- Explicit coordinate formula for the orthogonal projection onto `nestedSubspace v k` when
`v` is orthonormal. -/
theorem starProjection_nestedSubspace {n : ℕ} {v : Fin n → H} (hv : Orthonormal ℝ v)
    (k : Fin (n + 1)) (h : H) :
    (nestedSubspace v k).starProjection h =
      ∑ j : Fin n with j.1 < k.1, ⟪v j, h⟫_ℝ • v j := by
  classical
  let p : H := ∑ j : Fin n with j.1 < k.1, ⟪v j, h⟫_ℝ • v j
  have hp_mem : p ∈ nestedSubspace v k := by
    rw [mem_nestedSubspace_iff]
    exact ⟨fun j ↦ ⟪v j, h⟫_ℝ, rfl⟩
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp_mem fun w hw ↦ ?_
  rw [nestedSubspace_def] at hw
  refine Submodule.span_induction (fun y hy ↦ ?_) (inner_zero_right _)
    (fun y₁ y₂ _ _ h₁ h₂ ↦ by rw [inner_add_right, h₁, h₂, add_zero])
    (fun c y _ hy ↦ by rw [inner_smul_right, hy, mul_zero]) hw
  rcases hy with ⟨i, hi, rfl⟩
  rw [real_inner_comm, inner_sub_right]
  have hp_inner : ⟪v i, p⟫_ℝ = ⟪v i, h⟫_ℝ :=
    hv.inner_right_sum (fun j ↦ ⟪v j, h⟫_ℝ) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  rw [hp_inner, sub_self]

/-- Squared distance from `h ∈ nestedSubspace v (Fin.last n)` to `nestedSubspace v k`, for an
orthonormal family `v`. -/
theorem infDist_nestedSubspace_sq_of_mem {n : ℕ} {v : Fin n → H} (hv : Orthonormal ℝ v)
    (k : Fin (n + 1)) {h : H} (hh : h ∈ nestedSubspace v (Fin.last n)) :
    Metric.infDist h (nestedSubspace v k : Set H) ^ 2 =
      ∑ j : Fin n with k.1 ≤ j.1, ⟪v j, h⟫_ℝ ^ 2 := by
  classical
  have hproj_last : h = ∑ j : Fin n, ⟪v j, h⟫_ℝ • v j := by
    have hself := Submodule.starProjection_eq_self_iff.mpr hh
    rw [starProjection_nestedSubspace hv (Fin.last n) h] at hself
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ j.1 < (Fin.last n).1) = Finset.univ := by
      ext j
      simp [Fin.val_last]
    rw [hfilt] at hself
    exact hself.symm
  have hdiff : h - (nestedSubspace v k).starProjection h =
      ∑ j : Fin n with k.1 ≤ j.1, ⟪v j, h⟫_ℝ • v j := by
    rw [starProjection_nestedSubspace hv k h]
    conv_lhs => enter [1]; rw [hproj_last]
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun j : Fin n ↦ j.1 < k.1) (f := fun j ↦ ⟪v j, h⟫_ℝ • v j)]
    simp only [not_lt]
    abel
  rw [← Submodule.dist_starProjection_eq_infDist _ h, dist_eq_norm, hdiff,
    ← real_inner_self_eq_norm_sq, hv.inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [conj_trivial, sq]

/-- General squared-distance formula from any `h : H` to `nestedSubspace v k`, splitting into the
truncated tail coordinates in `nestedSubspace v (Fin.last n)` and the orthogonal remainder. -/
theorem infDist_nestedSubspace_sq {n : ℕ} {v : Fin n → H} (hv : Orthonormal ℝ v)
    (k : Fin (n + 1)) (h : H) :
    Metric.infDist h (nestedSubspace v k : Set H) ^ 2 =
      (∑ j : Fin n with k.1 ≤ j.1, ⟪v j, h⟫_ℝ ^ 2) +
        ‖(nestedSubspace v (Fin.last n))ᗮ.starProjection h‖ ^ 2 := by
  let V : Submodule ℝ H := nestedSubspace v (Fin.last n)
  let Vk : Submodule ℝ H := nestedSubspace v k
  let pV : H := V.starProjection h
  have hpV_mem : pV ∈ V := Submodule.starProjection_apply_mem V h
  have hinner_proj : ∀ j : Fin n, ⟪v j, pV⟫_ℝ = ⟪v j, h⟫_ℝ := by
    intro j
    have hvj : v j ∈ V := by
      rw [show V = nestedSubspace v (Fin.last n) from rfl, nestedSubspace_last]
      exact Submodule.subset_span ⟨j, rfl⟩
    have horth : ⟪h - pV, v j⟫_ℝ = 0 := Submodule.starProjection_inner_eq_zero h (v j) hvj
    rw [inner_sub_left, sub_eq_zero] at horth
    rw [real_inner_comm pV (v j), real_inner_comm h (v j), horth]
  have hVk_proj : Vk.starProjection pV = Vk.starProjection h := by
    simpa [pV] using congrFun (congrArg DFunLike.coe
      (Submodule.starProjection_comp_starProjection_of_le
        (monotone_nestedSubspace v (Fin.le_last k)))) h
  have hsplit : h - Vk.starProjection h = (pV - Vk.starProjection pV) + Vᗮ.starProjection h := by
    rw [hVk_proj, Submodule.starProjection_orthogonal_val]
    abel
  have horth_split : ⟪pV - Vk.starProjection pV, Vᗮ.starProjection h⟫_ℝ = 0 := by
    have hmem : pV - Vk.starProjection pV ∈ V :=
      V.sub_mem hpV_mem (monotone_nestedSubspace v (Fin.le_last k)
        (Submodule.starProjection_apply_mem Vk pV))
    exact Submodule.inner_right_of_mem_orthogonal hmem (Submodule.starProjection_apply_mem Vᗮ h)
  rw [← Submodule.dist_starProjection_eq_infDist Vk h, dist_eq_norm, hsplit, norm_add_sq_real,
    horth_split, mul_zero, add_zero]
  have hpV_dist : ‖pV - Vk.starProjection pV‖ ^ 2 =
      ∑ j : Fin n with k.1 ≤ j.1, ⟪v j, h⟫_ℝ ^ 2 := by
    rw [← dist_eq_norm, Submodule.dist_starProjection_eq_infDist Vk pV,
      infDist_nestedSubspace_sq_of_mem hv k hpV_mem]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hinner_proj j]
  rw [hpV_dist]

/-- Orthogonal projection onto `nestedSubspace v (Fin.last n)` does not increase the distance to
any earlier nested subspace `nestedSubspace v k`. -/
theorem infDist_starProjection_nestedSubspace_le {n : ℕ} (v : Fin n → H) (k : Fin (n + 1))
    (h : H) :
    Metric.infDist ((nestedSubspace v (Fin.last n)).starProjection h) (nestedSubspace v k : Set H) ≤
      Metric.infDist h (nestedSubspace v k : Set H) := by
  let V : Submodule ℝ H := nestedSubspace v (Fin.last n)
  let Vk : Submodule ℝ H := nestedSubspace v k
  let pV : H := V.starProjection h
  have hVk_proj : Vk.starProjection pV = Vk.starProjection h := by
    simpa [pV] using congrFun (congrArg DFunLike.coe
      (Submodule.starProjection_comp_starProjection_of_le
        (monotone_nestedSubspace v (Fin.le_last k)))) h
  have hsplit : h - Vk.starProjection h = (pV - Vk.starProjection pV) + Vᗮ.starProjection h := by
    rw [hVk_proj, Submodule.starProjection_orthogonal_val]
    abel
  have horth_split : ⟪pV - Vk.starProjection pV, Vᗮ.starProjection h⟫_ℝ = 0 := by
    have hmem : pV - Vk.starProjection pV ∈ V :=
      V.sub_mem (Submodule.starProjection_apply_mem V h)
        (monotone_nestedSubspace v (Fin.le_last k) (Submodule.starProjection_apply_mem Vk pV))
    exact Submodule.inner_right_of_mem_orthogonal hmem (Submodule.starProjection_apply_mem Vᗮ h)
  have hsq : Metric.infDist pV (Vk : Set H) ^ 2 ≤ Metric.infDist h (Vk : Set H) ^ 2 := by
    rw [← Submodule.dist_starProjection_eq_infDist Vk pV,
      ← Submodule.dist_starProjection_eq_infDist Vk h, dist_eq_norm, dist_eq_norm, hsplit,
      norm_add_sq_real, horth_split, mul_zero, add_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact (sq_le_sq₀ Metric.infDist_nonneg Metric.infDist_nonneg).mp hsq

/-- For an orthonormal family `v : Fin n → H` and `k : Fin n`, the coordinate `|⟪v k, h⟫_ℝ|` is
bounded above by the distance from `h` to `nestedSubspace v k.castSucc`. -/
theorem abs_inner_le_infDist_nestedSubspace {n : ℕ} {v : Fin n → H} (hv : Orthonormal ℝ v)
    (k : Fin n) (h : H) :
    |⟪v k, h⟫_ℝ| ≤ Metric.infDist h (nestedSubspace v k.castSucc : Set H) := by
  classical
  have hsq_le : ⟪v k, h⟫_ℝ ^ 2 ≤
      Metric.infDist h (nestedSubspace v k.castSucc : Set H) ^ 2 := by
    rw [infDist_nestedSubspace_sq hv k.castSucc h]
    have hmem : k ∈ Finset.univ.filter fun j : Fin n ↦ k.castSucc.1 ≤ j.1 := by
      simp [Fin.val_castSucc]
    have hsingle : ⟪v k, h⟫_ℝ ^ 2 ≤
        ∑ j : Fin n with k.castSucc.1 ≤ j.1, ⟪v j, h⟫_ℝ ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (⟪v j, h⟫_ℝ)) hmem
    exact hsingle.trans (le_add_of_nonneg_right (sq_nonneg _))
  rw [← sq_abs (⟪v k, h⟫_ℝ)] at hsq_le
  exact (sq_le_sq₀ (abs_nonneg _) Metric.infDist_nonneg).mp hsq_le

/-- Slice of width `ε` around a submodule `U : Submodule ℝ H`. -/
def slice (U : Submodule ℝ H) (ε : ℝ) : Set H :=
  {h : H | Metric.infDist h (U : Set H) ≤ ε}

/-- Definitional characterization of `Papers.arxiv_1805_03910.slice`. -/
theorem slice_def (U : Submodule ℝ H) (ε : ℝ) :
    slice U ε = {h : H | Metric.infDist h (U : Set H) ≤ ε} :=
  rfl

/-- Membership characterization of `Papers.arxiv_1805_03910.slice`. -/
@[simp, grind =]
theorem mem_slice_iff {U : Submodule ℝ H} {ε : ℝ} {h : H} :
    h ∈ slice U ε ↔ Metric.infDist h (U : Set H) ≤ ε :=
  Iff.rfl

/-- Feasibility predicate for the multi-slice optimization problem: `h` lies in the full trial
space `nestedSubspace v (Fin.last n)` and belongs to every slice of radius `εHat k` around
`nestedSubspace v k`. -/
def IsMultiSliceFeasible {n : ℕ} (v : Fin n → H) (εHat : Fin (n + 1) → ℝ) (h : H) : Prop :=
  h ∈ nestedSubspace v (Fin.last n) ∧
    ∀ k : Fin (n + 1), Metric.infDist h (nestedSubspace v k : Set H) ≤ εHat k

/-- Definitional characterization of `Papers.arxiv_1805_03910.IsMultiSliceFeasible`. -/
theorem isMultiSliceFeasible_def {n : ℕ} (v : Fin n → H) (εHat : Fin (n + 1) → ℝ) (h : H) :
    IsMultiSliceFeasible v εHat h ↔
      h ∈ nestedSubspace v (Fin.last n) ∧
        ∀ k : Fin (n + 1), Metric.infDist h (nestedSubspace v k : Set H) ≤ εHat k :=
  Iff.rfl

/-- Simplification characterization of `Papers.arxiv_1805_03910.IsMultiSliceFeasible`. -/
@[simp, grind =]
theorem isMultiSliceFeasible_iff {n : ℕ} {v : Fin n → H} {εHat : Fin (n + 1) → ℝ} {h : H} :
    IsMultiSliceFeasible v εHat h ↔
      h ∈ nestedSubspace v (Fin.last n) ∧
        ∀ k : Fin (n + 1), Metric.infDist h (nestedSubspace v k : Set H) ≤ εHat k :=
  Iff.rfl

/-- If `h` lies within every prior slice `εHat k`, then its orthogonal projection onto
`nestedSubspace v (Fin.last n)` is multi-slice feasible. -/
theorem isMultiSliceFeasible_starProjection_of_forall {n : ℕ} (v : Fin n → H)
    (εHat : Fin (n + 1) → ℝ) {h : H}
    (hh : ∀ k : Fin (n + 1), Metric.infDist h (nestedSubspace v k : Set H) ≤ εHat k) :
    IsMultiSliceFeasible v εHat ((nestedSubspace v (Fin.last n)).starProjection h) :=
  ⟨Submodule.starProjection_apply_mem _ _,
    fun k ↦ (infDist_starProjection_nestedSubspace_le v k h).trans (hh k)⟩

/-- Quadratic Petrov-Galerkin residual cost minimized by the multi-slice projector. -/
def msCost {m : ℕ} (a : H →L[ℝ] H →L[ℝ] ℝ) (b : H →L[ℝ] ℝ) (z : Fin m → H) (h : H) : ℝ :=
  ∑ j : Fin m, (b (z j) - a h (z j)) ^ 2

/-- Definitional expansion of `Papers.arxiv_1805_03910.msCost`. -/
theorem msCost_def {m : ℕ} (a : H →L[ℝ] H →L[ℝ] ℝ) (b : H →L[ℝ] ℝ) (z : Fin m → H)
    (h : H) : msCost a b z h = ∑ j : Fin m, (b (z j) - a h (z j)) ^ 2 :=
  rfl

/-- Nonnegativity of `Papers.arxiv_1805_03910.msCost`. -/
theorem msCost_nonneg {m : ℕ} (a : H →L[ℝ] H →L[ℝ] ℝ) (b : H →L[ℝ] ℝ) (z : Fin m → H)
    (h : H) : 0 ≤ msCost a b z h :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Solution predicate for the multi-slice projection problem: `hMS` is multi-slice feasible and
minimizes `msCost a b z` over all multi-slice feasible points. -/
def IsMultiSliceSol {m n : ℕ} (a : H →L[ℝ] H →L[ℝ] ℝ) (b : H →L[ℝ] ℝ)
    (v : Fin n → H) (z : Fin m → H) (εHat : Fin (n + 1) → ℝ) (hMS : H) : Prop :=
  IsMultiSliceFeasible v εHat hMS ∧
    ∀ h : H, IsMultiSliceFeasible v εHat h → msCost a b z hMS ≤ msCost a b z h

/-- Definitional characterization of `Papers.arxiv_1805_03910.IsMultiSliceSol`. -/
theorem isMultiSliceSol_def {m n : ℕ} (a : H →L[ℝ] H →L[ℝ] ℝ) (b : H →L[ℝ] ℝ)
    (v : Fin n → H) (z : Fin m → H) (εHat : Fin (n + 1) → ℝ) (hMS : H) :
    IsMultiSliceSol a b v z εHat hMS ↔
      IsMultiSliceFeasible v εHat hMS ∧
        ∀ h : H, IsMultiSliceFeasible v εHat h → msCost a b z hMS ≤ msCost a b z h :=
  Iff.rfl

/-- Simplification characterization of `Papers.arxiv_1805_03910.IsMultiSliceSol`. -/
@[simp, grind =]
theorem isMultiSliceSol_iff {m n : ℕ} {a : H →L[ℝ] H →L[ℝ] ℝ} {b : H →L[ℝ] ℝ}
    {v : Fin n → H} {z : Fin m → H} {εHat : Fin (n + 1) → ℝ} {hMS : H} :
    IsMultiSliceSol a b v z εHat hMS ↔
      IsMultiSliceFeasible v εHat hMS ∧
        ∀ h : H, IsMultiSliceFeasible v εHat h → msCost a b z hMS ≤ msCost a b z h :=
  Iff.rfl

/-- SVD-adapted basis `v_j^* = ∑ i, X i j • v i` of `nestedSubspace v (Fin.last n)`. -/
def adaptedBasisV {n : ℕ} (v : Fin n → H) (X : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : H :=
  ∑ i : Fin n, X i j • v i

/-- Definitional expansion of `Papers.arxiv_1805_03910.adaptedBasisV`. -/
theorem adaptedBasisV_def {n : ℕ} (v : Fin n → H) (X : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    adaptedBasisV v X j = ∑ i : Fin n, X i j • v i :=
  rfl

/-- Left inner product with `adaptedBasisV`. -/
theorem inner_adaptedBasisV_left {n : ℕ} (v : Fin n → H) (X : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) (h : H) : ⟪adaptedBasisV v X j, h⟫_ℝ = ∑ i : Fin n, X i j * ⟪v i, h⟫_ℝ := by
  rw [adaptedBasisV_def, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left]

/-- Right inner product with `adaptedBasisV`. -/
theorem inner_adaptedBasisV_right {n : ℕ} (v : Fin n → H) (X : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) (h : H) : ⟪h, adaptedBasisV v X j⟫_ℝ = ∑ i : Fin n, X i j * ⟪h, v i⟫_ℝ := by
  rw [real_inner_comm, inner_adaptedBasisV_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm]

/-- If `v` is orthonormal and `X` is orthogonal, then `adaptedBasisV v X` is orthonormal. -/
theorem orthonormal_adaptedBasisV {n : ℕ} {v : Fin n → H} (hv : Orthonormal ℝ v)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Orthonormal ℝ (adaptedBasisV v X) := by
  rw [orthonormal_iff_ite]
  intro j₁ j₂
  rw [adaptedBasisV_def, adaptedBasisV_def, hv.inner_sum]
  have hgram : Xᵀ * X = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hX
  have hentry := congrFun (congrFun hgram j₁) j₂
  simpa only [conj_trivial, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hentry

/-- An orthogonal transformation `X` preserves the span `nestedSubspace v (Fin.last n)`. -/
theorem span_adaptedBasisV_eq {n : ℕ} (v : Fin n → H) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Submodule.span ℝ (Set.range (adaptedBasisV v X)) = nestedSubspace v (Fin.last n) := by
  rw [nestedSubspace_last]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hmul : X * Xᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hX
    have hrec : v k = ∑ j : Fin n, X k j • adaptedBasisV v X j := by
      simp_rw [adaptedBasisV_def, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      calc
        v k = ∑ i : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) k i • v i := by
          simp [Matrix.one_apply]
        _ = ∑ i : Fin n, (X * Xᵀ) k i • v i := by rw [hmul]
        _ = ∑ i : Fin n, (∑ j : Fin n, X k j * X i j) • v i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Matrix.mul_apply, Matrix.transpose_apply]
        _ = ∑ i : Fin n, ∑ j : Fin n, (X k j * X i j) • v i := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_smul
    rw [hrec]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Orthogonal projection onto `nestedSubspace v (Fin.last n)` expanded in the adapted basis
`adaptedBasisV v X`. -/
theorem starProjection_adaptedBasisV {n : ℕ} {v : Fin n → H} (hv : Orthonormal ℝ v)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ Matrix.orthogonalGroup (Fin n) ℝ) (h : H) :
    (nestedSubspace v (Fin.last n)).starProjection h =
      ∑ j : Fin n, ⟪adaptedBasisV v X j, h⟫_ℝ • adaptedBasisV v X j := by
  have hsub : nestedSubspace v (Fin.last n) = nestedSubspace (adaptedBasisV v X) (Fin.last n) := by
    rw [nestedSubspace_last (adaptedBasisV v X), span_adaptedBasisV_eq v hX]
  have hproj := starProjection_nestedSubspace (orthonormal_adaptedBasisV hv hX) (Fin.last n) h
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ j.1 < (Fin.last n).1) = Finset.univ := by
    ext j
    simp [Fin.val_last]
  rw [hfilt] at hproj
  simpa only [← hsub] using hproj

/-- Expansion of any element `h ∈ nestedSubspace v (Fin.last n)` in the adapted basis. -/
theorem eq_sum_inner_adaptedBasisV_of_mem {n : ℕ} {v : Fin n → H} (hv : Orthonormal ℝ v)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {h : H} (hh : h ∈ nestedSubspace v (Fin.last n)) :
    h = ∑ j : Fin n, ⟪adaptedBasisV v X j, h⟫_ℝ • adaptedBasisV v X j := by
  rw [← starProjection_adaptedBasisV hv hX h, Submodule.starProjection_eq_self_iff.mpr hh]

/-- Parseval identity for `h ∈ nestedSubspace v (Fin.last n)` in the adapted basis. -/
theorem sum_sq_inner_adaptedBasisV_of_mem {n : ℕ} {v : Fin n → H} (hv : Orthonormal ℝ v)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {h : H} (hh : h ∈ nestedSubspace v (Fin.last n)) :
    ∑ j : Fin n, ⟪adaptedBasisV v X j, h⟫_ℝ ^ 2 = ‖h‖ ^ 2 := by
  have h_eq := eq_sum_inner_adaptedBasisV_of_mem hv hX hh
  conv_rhs => rw [h_eq, ← real_inner_self_eq_norm_sq, (orthonormal_adaptedBasisV hv hX).inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [conj_trivial, sq]

/-- For an orthonormal family `v : Fin n → H`, each adapted coordinate `|⟪v_j^*, h⟫|` is bounded
by `∑ k, |X k j| * infDist h (nestedSubspace v k.castSucc)`. -/
theorem abs_inner_adaptedBasisV_le_sum_mul_infDist {n : ℕ} {v : Fin n → H}
    (hv : Orthonormal ℝ v) (X : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) (h : H) :
    |⟪adaptedBasisV v X j, h⟫_ℝ| ≤
      ∑ k : Fin n, |X k j| * Metric.infDist h (nestedSubspace v k.castSucc : Set H) := by
  rw [inner_adaptedBasisV_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_inner_le_infDist_nestedSubspace hv k h) (abs_nonneg _)

/-- True subspace distance `ε_k = dist(hStar, nestedSubspace v k)`. -/
noncomputable def trueDist {n : ℕ} (v : Fin n → H) (hStar : H) (k : Fin (n + 1)) : ℝ :=
  Metric.infDist hStar (nestedSubspace v k : Set H)

/-- Definitional expansion of `Papers.arxiv_1805_03910.trueDist`. -/
theorem trueDist_def {n : ℕ} (v : Fin n → H) (hStar : H) (k : Fin (n + 1)) :
    trueDist v hStar k = Metric.infDist hStar (nestedSubspace v k : Set H) :=
  rfl

/-- Nonnegativity of `Papers.arxiv_1805_03910.trueDist`. -/
theorem trueDist_nonneg {n : ℕ} (v : Fin n → H) (hStar : H) (k : Fin (n + 1)) :
    0 ≤ trueDist v hStar k :=
  Metric.infDist_nonneg

/-- Coordinate-box half-width bound `δ_j = ∑ k, |X k j| * (εHat k.castSucc + ε k.castSucc)`. -/
def deltaBound {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (εHat ε : Fin (n + 1) → ℝ)
    (j : Fin n) : ℝ :=
  ∑ k : Fin n, |X k j| * (εHat k.castSucc + ε k.castSucc)

/-- Definitional expansion of `Papers.arxiv_1805_03910.deltaBound`. -/
theorem deltaBound_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (εHat ε : Fin (n + 1) → ℝ)
    (j : Fin n) :
    deltaBound X εHat ε j = ∑ k : Fin n, |X k j| * (εHat k.castSucc + ε k.castSucc) :=
  rfl

/-- Nonnegativity of `Papers.arxiv_1805_03910.deltaBound` when `0 ≤ εHat` and `0 ≤ ε`. -/
theorem deltaBound_nonneg {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) {εHat ε : Fin (n + 1) → ℝ}
    (hεHat : 0 ≤ εHat) (hε : 0 ≤ ε) (j : Fin n) : 0 ≤ deltaBound X εHat ε j := by
  rw [deltaBound_def]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (abs_nonneg _) (add_nonneg (hεHat k.castSucc) (hε k.castSucc))

end NestedSubspaces

/-! ### 3. Riesz Representers, Gram Matrix, Adapted Riesz Vectors, and `γ` -/

section GramAndAdaptedBases

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Riesz representer `a_j` of the continuous linear functional `h ↦ a h (z j)` in the Hilbert
space `H`. -/
noncomputable def rieszRep {m : ℕ} (a : H →L[ℝ] H →L[ℝ] ℝ) (z : Fin m → H) (j : Fin m) : H :=
  (InnerProductSpace.toDual ℝ H).symm (a.flip (z j))

/-- Definitional expansion of `Papers.arxiv_1805_03910.rieszRep`. -/
theorem rieszRep_def {m : ℕ} (a : H →L[ℝ] H →L[ℝ] ℝ) (z : Fin m → H) (j : Fin m) :
    rieszRep a z j = (InnerProductSpace.toDual ℝ H).symm (a.flip (z j)) :=
  rfl

/-- Left inner-product characterization of `Papers.arxiv_1805_03910.rieszRep`. -/
@[simp, grind =]
theorem inner_rieszRep_left {m : ℕ} (a : H →L[ℝ] H →L[ℝ] ℝ) (z : Fin m → H) (j : Fin m)
    (h : H) : ⟪rieszRep a z j, h⟫_ℝ = a h (z j) := by
  rw [rieszRep_def, InnerProductSpace.toDual_symm_apply]
  rfl

/-- Right inner-product characterization of `Papers.arxiv_1805_03910.rieszRep`. -/
theorem inner_rieszRep_right {m : ℕ} (a : H →L[ℝ] H →L[ℝ] ℝ) (z : Fin m → H) (j : Fin m)
    (h : H) : ⟪h, rieszRep a z j⟫_ℝ = a h (z j) := by
  rw [real_inner_comm, inner_rieszRep_left]

/-- Rewriting `msCost` in terms of `rieszRep` when `IsVariationalSol a b hStar` holds. -/
theorem msCost_eq_sum_inner_rieszRep {m : ℕ} {a : H →L[ℝ] H →L[ℝ] ℝ} {b : H →L[ℝ] ℝ}
    {hStar : H} (hsol : IsVariationalSol a b hStar) (z : Fin m → H) (h : H) :
    msCost a b z h = ∑ j : Fin m, (⟪rieszRep a z j, hStar⟫_ℝ - ⟪rieszRep a z j, h⟫_ℝ) ^ 2 := by
  rw [msCost_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_rieszRep_left, inner_rieszRep_left, hsol (z j)]

/-- The `m × n` Gram matrix `G_{ij} = ⟪a_i, v_j⟫` pairing the Riesz representers with `v`. -/
noncomputable def gramMatrix {m n : ℕ} (a : H →L[ℝ] H →L[ℝ] ℝ) (v : Fin n → H) (z : Fin m → H) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ⟪rieszRep a z i, v j⟫_ℝ

/-- Definitional expansion of `Papers.arxiv_1805_03910.gramMatrix`. -/
theorem gramMatrix_def {m n : ℕ} (a : H →L[ℝ] H →L[ℝ] ℝ) (v : Fin n → H) (z : Fin m → H) :
    gramMatrix a v z = Matrix.of fun i j ↦ ⟪rieszRep a z i, v j⟫_ℝ :=
  rfl

/-- Entry evaluation of `Papers.arxiv_1805_03910.gramMatrix`. -/
@[simp, grind =]
theorem gramMatrix_apply {m n : ℕ} (a : H →L[ℝ] H →L[ℝ] ℝ) (v : Fin n → H) (z : Fin m → H)
    (i : Fin m) (j : Fin n) : gramMatrix a v z i j = ⟪rieszRep a z i, v j⟫_ℝ :=
  rfl

/-- The `j`-th singular value `σ_j` of the Gram matrix `gramMatrix a v z`. -/
noncomputable def gramSingularValue {m n : ℕ} (a : H →L[ℝ] H →L[ℝ] ℝ) (v : Fin n → H)
    (z : Fin m → H) (j : Fin n) : ℝ :=
  (gramMatrix a v z).toEuclideanLin.singularValues j

/-- Definitional expansion of `Papers.arxiv_1805_03910.gramSingularValue`. -/
theorem gramSingularValue_def {m n : ℕ} (a : H →L[ℝ] H →L[ℝ] ℝ) (v : Fin n → H)
    (z : Fin m → H) (j : Fin n) :
    gramSingularValue a v z j = (gramMatrix a v z).toEuclideanLin.singularValues j :=
  rfl

/-- Nonnegativity of `Papers.arxiv_1805_03910.gramSingularValue`. -/
theorem gramSingularValue_nonneg {m n : ℕ} (a : H →L[ℝ] H →L[ℝ] ℝ) (v : Fin n → H)
    (z : Fin m → H) (j : Fin n) : 0 ≤ gramSingularValue a v z j :=
  LinearMap.singularValues_nonneg _ _

/-- The Gram singular values are nonincreasing in `j : Fin n`. -/
theorem gramSingularValue_antitone {m n : ℕ} (a : H →L[ℝ] H →L[ℝ] ℝ) (v : Fin n → H)
    (z : Fin m → H) : Antitone (gramSingularValue a v z) :=
  fun _ _ hij ↦ LinearMap.singularValues_antitone _ (Fin.val_le_of_le hij)

/-- When `n ≤ m`, any full SVD `D` of `gramMatrix a v z` has `D.s j = gramSingularValue a v z j`.
-/
theorem gramSingularValue_eq_of_isFullSVD {m n : ℕ} (hnm : n ≤ m)
    {a : H →L[ℝ] H →L[ℝ] ℝ} {v : Fin n → H} {z : Fin m → H} {D : Matrix.FullSVD m n}
    (hD : D.IsFullSVD (gramMatrix a v z)) (j : Fin n) :
    gramSingularValue a v z j = D.s ⟨j, lt_min (lt_of_lt_of_le j.isLt hnm) j.isLt⟩ :=
  (hD.singularValues_eq ⟨j, lt_min (lt_of_lt_of_le j.isLt hnm) j.isLt⟩).symm

/-- Adapted Riesz vectors `a_j^* = ∑ i, U i j • rieszRep a z i` transformed by the left singular
vector matrix `U`. -/
noncomputable def adaptedRiesz {m : ℕ} (a : H →L[ℝ] H →L[ℝ] ℝ) (z : Fin m → H)
    (U : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) : H :=
  ∑ i : Fin m, U i j • rieszRep a z i

/-- Definitional expansion of `Papers.arxiv_1805_03910.adaptedRiesz`. -/
theorem adaptedRiesz_def {m : ℕ} (a : H →L[ℝ] H →L[ℝ] ℝ) (z : Fin m → H)
    (U : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    adaptedRiesz a z U j = ∑ i : Fin m, U i j • rieszRep a z i :=
  rfl

/-- Left inner product with `adaptedRiesz`. -/
theorem inner_adaptedRiesz_left {m : ℕ} (a : H →L[ℝ] H →L[ℝ] ℝ) (z : Fin m → H)
    (U : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) (h : H) :
    ⟪adaptedRiesz a z U j, h⟫_ℝ = ∑ i : Fin m, U i j * ⟪rieszRep a z i, h⟫_ℝ := by
  rw [adaptedRiesz_def, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left]

/-- Biorthogonality relation `⟪a_i^*, v_j^*⟫ = σ_j δ_{ij}` for a full SVD `D` of the Gram matrix
`gramMatrix a v z` when `n ≤ m`. -/
theorem inner_adaptedRiesz_adaptedBasisV {m n : ℕ} (hnm : n ≤ m)
    {a : H →L[ℝ] H →L[ℝ] ℝ} {v : Fin n → H} {z : Fin m → H} {D : Matrix.FullSVD m n}
    (hD : D.IsFullSVD (gramMatrix a v z)) (i : Fin m) (j : Fin n) :
    ⟪adaptedRiesz a z D.U i, adaptedBasisV v D.V j⟫_ℝ =
      if (i : ℕ) = (j : ℕ) then D.s ⟨j, lt_min (lt_of_lt_of_le j.isLt hnm) j.isLt⟩ else 0 := by
  have hinner :
      ⟪adaptedRiesz a z D.U i, adaptedBasisV v D.V j⟫_ℝ =
        (D.Uᵀ * gramMatrix a v z * D.V) i j := by
    rw [adaptedRiesz_def, adaptedBasisV_def, sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, ← gramMatrix_apply]
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  have hU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hD.1
  have hV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.2.1
  have hmat : D.Uᵀ * gramMatrix a v z * D.V = D.sigmaMatrix := by
    rw [hD.2.2.2.2, Matrix.FullSVD.eval_def]
    calc
      D.Uᵀ * (D.U * D.sigmaMatrix * D.Vᵀ) * D.V
          = (D.Uᵀ * D.U) * D.sigmaMatrix * (D.Vᵀ * D.V) := by simp only [Matrix.mul_assoc]
      _ = D.sigmaMatrix := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
  rw [hinner, hmat, Matrix.FullSVD.sigmaMatrix_apply]
  split_ifs with h
  · congr 1
    exact Fin.ext h
  · rfl

/-- Orthogonal invariance of the squared residual norm along `adaptedRiesz`: for any orthogonal
matrix `U`, `∑ j, ⟪a_j^*, x⟫^2 = ∑ j, ⟪a_j, x⟫^2`. -/
theorem sum_inner_adaptedRiesz_sq {m : ℕ} (a : H →L[ℝ] H →L[ℝ] ℝ) (z : Fin m → H)
    {U : Matrix (Fin m) (Fin m) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (x : H) :
    ∑ j : Fin m, ⟪adaptedRiesz a z U j, x⟫_ℝ ^ 2 = ∑ j : Fin m, ⟪rieszRep a z j, x⟫_ℝ ^ 2 := by
  have hUU : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hU
  let w : Fin m → ℝ := fun i ↦ ⟪rieszRep a z i, x⟫_ℝ
  have hLHS : ∀ j : Fin m, ⟪adaptedRiesz a z U j, x⟫_ℝ ^ 2 =
      ∑ i₁ : Fin m, ∑ i₂ : Fin m, (U i₁ j * U i₂ j) * (w i₁ * w i₂) := by
    intro j
    rw [inner_adaptedRiesz_left, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
    dsimp only [w]
    ring
  calc
    ∑ j : Fin m, ⟪adaptedRiesz a z U j, x⟫_ℝ ^ 2
        = ∑ j : Fin m, ∑ i₁ : Fin m, ∑ i₂ : Fin m, (U i₁ j * U i₂ j) * (w i₁ * w i₂) :=
          Finset.sum_congr rfl fun j _ ↦ hLHS j
    _ = ∑ i₁ : Fin m, ∑ i₂ : Fin m, (∑ j : Fin m, U i₁ j * U i₂ j) * (w i₁ * w i₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
          rw [Finset.sum_mul]
    _ = ∑ i₁ : Fin m, ∑ i₂ : Fin m, (1 : Matrix (Fin m) (Fin m) ℝ) i₁ i₂ * (w i₁ * w i₂) := by
          refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
          have h12 := congrFun (congrFun hUU i₁) i₂
          simp only [Matrix.mul_apply, Matrix.transpose_apply] at h12
          rw [h12]
    _ = ∑ j : Fin m, w j ^ 2 := by
          refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
          rw [Finset.sum_eq_single i₁ (fun i₂ _ hne ↦ by simp [hne.symm])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp [sq]

/-- Orthogonal invariance of the pairwise squared residual difference along `adaptedRiesz`: for
any orthogonal matrix `U`,
`∑ j, (⟪a_j^*, x⟫ - ⟪a_j^*, y⟫)^2 = ∑ j, (⟪a_j, x⟫ - ⟪a_j, y⟫)^2`. -/
theorem sum_inner_adaptedRiesz_sub_sq {m : ℕ} (a : H →L[ℝ] H →L[ℝ] ℝ) (z : Fin m → H)
    {U : Matrix (Fin m) (Fin m) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (x y : H) :
    ∑ j : Fin m, (⟪adaptedRiesz a z U j, x⟫_ℝ - ⟪adaptedRiesz a z U j, y⟫_ℝ) ^ 2 =
      ∑ j : Fin m, (⟪rieszRep a z j, x⟫_ℝ - ⟪rieszRep a z j, y⟫_ℝ) ^ 2 := by
  simp_rw [← inner_sub_right]
  exact sum_inner_adaptedRiesz_sq a z hU (x - y)

/-- Orthogonal sensitivity constant `γ` measuring the norm of the observation functionals on the
unit sphere of `(nestedSubspace v (Fin.last n))ᗮ`. -/
noncomputable def gammaConst {m n : ℕ} (a : H →L[ℝ] H →L[ℝ] ℝ) (v : Fin n → H)
    (z : Fin m → H) : ℝ :=
  sSup ((fun h : H ↦ Real.sqrt (∑ j : Fin m, ⟪rieszRep a z j, h⟫_ℝ ^ 2)) ''
    {h ∈ (nestedSubspace v (Fin.last n))ᗮ | ‖h‖ = 1})

/-- Definitional expansion of `Papers.arxiv_1805_03910.gammaConst`. -/
theorem gammaConst_def {m n : ℕ} (a : H →L[ℝ] H →L[ℝ] ℝ) (v : Fin n → H) (z : Fin m → H) :
    gammaConst a v z =
      sSup ((fun h : H ↦ Real.sqrt (∑ j : Fin m, ⟪rieszRep a z j, h⟫_ℝ ^ 2)) ''
        {h ∈ (nestedSubspace v (Fin.last n))ᗮ | ‖h‖ = 1}) :=
  rfl

/-- Nonnegativity of `Papers.arxiv_1805_03910.gammaConst`. -/
theorem gammaConst_nonneg {m n : ℕ} (a : H →L[ℝ] H →L[ℝ] ℝ) (v : Fin n → H) (z : Fin m → H) :
    0 ≤ gammaConst a v z := by
  rw [gammaConst_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨h, _, rfl⟩
  exact Real.sqrt_nonneg _

/-- Boundedness from above of the unit-sphere image defining
`Papers.arxiv_1805_03910.gammaConst`. -/
theorem bddAbove_gammaConst_set {m n : ℕ} (a : H →L[ℝ] H →L[ℝ] ℝ) (v : Fin n → H)
    (z : Fin m → H) :
    BddAbove ((fun h : H ↦ Real.sqrt (∑ j : Fin m, ⟪rieszRep a z j, h⟫_ℝ ^ 2)) ''
      {h ∈ (nestedSubspace v (Fin.last n))ᗮ | ‖h‖ = 1}) := by
  refine ⟨Real.sqrt (∑ j : Fin m, ‖rieszRep a z j‖ ^ 2), ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
  have hcs : |⟪rieszRep a z j, h⟫_ℝ| ≤ ‖rieszRep a z j‖ * ‖h‖ := abs_real_inner_le_norm _ _
  rw [hh.2, mul_one] at hcs
  rw [← sq_abs (⟪rieszRep a z j, h⟫_ℝ)]
  exact pow_le_pow_left₀ (abs_nonneg _) hcs 2

/-- For every `h ∈ (nestedSubspace v (Fin.last n))ᗮ`, the squared observation pairing is bounded
by `gammaConst a v z ^ 2 * ‖h‖ ^ 2`. -/
theorem sum_inner_rieszRep_sq_le_gammaConst_sq {m n : ℕ} (a : H →L[ℝ] H →L[ℝ] ℝ)
    (v : Fin n → H) (z : Fin m → H) {h : H} (hh : h ∈ (nestedSubspace v (Fin.last n))ᗮ) :
    ∑ j : Fin m, ⟪rieszRep a z j, h⟫_ℝ ^ 2 ≤ gammaConst a v z ^ 2 * ‖h‖ ^ 2 := by
  by_cases h0 : h = 0
  · subst h0
    simp
  · let u : H := ‖h‖⁻¹ • h
    have hu_mem : u ∈ {x ∈ (nestedSubspace v (Fin.last n))ᗮ | ‖x‖ = 1} :=
      ⟨Submodule.smul_mem _ _ hh, norm_smul_inv_norm h0⟩
    have hu_le : Real.sqrt (∑ j : Fin m, ⟪rieszRep a z j, u⟫_ℝ ^ 2) ≤ gammaConst a v z := by
      rw [gammaConst_def]
      exact le_csSup (bddAbove_gammaConst_set a v z) ⟨u, hu_mem, rfl⟩
    have hu_sq : ∑ j : Fin m, ⟪rieszRep a z j, u⟫_ℝ ^ 2 ≤ gammaConst a v z ^ 2 := by
      have hnonneg : 0 ≤ ∑ j : Fin m, ⟪rieszRep a z j, u⟫_ℝ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      calc
        ∑ j : Fin m, ⟪rieszRep a z j, u⟫_ℝ ^ 2
            = Real.sqrt (∑ j : Fin m, ⟪rieszRep a z j, u⟫_ℝ ^ 2) ^ 2 :=
              (Real.sq_sqrt hnonneg).symm
        _ ≤ gammaConst a v z ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu_le 2
    have hscale : ∑ j : Fin m, ⟪rieszRep a z j, h⟫_ℝ ^ 2 =
        ‖h‖ ^ 2 * ∑ j : Fin m, ⟪rieszRep a z j, u⟫_ℝ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [u, real_inner_smul_right]
      have hn : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr h0
      field_simp [hn]
    rw [hscale, mul_comm (gammaConst a v z ^ 2)]
    exact mul_le_mul_of_nonneg_left hu_sq (sq_nonneg _)

/-- When the Riesz representers `rieszRep a z` are orthonormal, `gammaConst a v z ≤ 1`. -/
theorem gammaConst_le_one_of_orthonormal {m n : ℕ} {a : H →L[ℝ] H →L[ℝ] ℝ}
    (v : Fin n → H) {z : Fin m → H} (hz : Orthonormal ℝ (rieszRep a z)) :
    gammaConst a v z ≤ 1 := by
  rw [gammaConst_def]
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨h, hh, rfl⟩
  have hbessel : ∑ j : Fin m, ⟪rieszRep a z j, h⟫_ℝ ^ 2 ≤ ‖h‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      hz.sum_inner_products_le (s := Finset.univ) h
  rw [hh.2, one_pow] at hbessel
  exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa only [one_pow] using hbessel⟩

end GramAndAdaptedBases

/-! ### 4. Non-Vacuity Sanity Witness (`EuclideanSpace ℝ (Fin 2)`, `n = 1, m = 1`) -/

section SanityWitness

/-- Joint non-vacuity sanity check on `EuclideanSpace ℝ (Fin 2)` with `n = 1` and `m = 1`:
constructs an explicit orthonormal basis vector `v`, an observation vector `z` with orthonormal
Riesz representer, a variational solution `hStar`, and a feasible point `hMS`, verifying
`nestedSubspace`, `gramMatrix`, `gammaConst`, `deltaBound`, and `IsMultiSliceFeasible` together. -/
theorem exists_multiSlice_setup_fin_two :
    ∃ (a : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (b : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (v z : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (hStar hMS : EuclideanSpace ℝ (Fin 2))
      (εHat : Fin 2 → ℝ),
      Orthonormal ℝ v ∧
      Orthonormal ℝ (rieszRep a z) ∧
      IsVariationalSol a b hStar ∧
      IsMultiSliceFeasible v εHat hMS ∧
      gramMatrix a v z 0 0 = 3 / 5 ∧
      0 < gammaConst a v z ∧ gammaConst a v z ≤ 1 ∧
      0 < deltaBound (1 : Matrix (Fin 1) (Fin 1) ℝ) εHat (trueDist v hStar) 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let a : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ
  let v : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
  let z : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ (3 / 5 : ℝ) • e₀ + (4 / 5 : ℝ) • e₁
  let hStar : EuclideanSpace ℝ (Fin 2) := e₀ + (1 / 2 : ℝ) • e₁
  let b : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := a hStar
  let εHat : Fin 2 → ℝ := trueDist v hStar
  let hMS : EuclideanSpace ℝ (Fin 2) := (nestedSubspace v (Fin.last 1)).starProjection hStar
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, EuclideanSpace.single, PiLp.norm_single]
  have he₀e₁ : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have he₁e₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact he₀e₁
  have hv_ortho : Orthonormal ℝ v := orthonormal_subsingleton_iff.mpr fun _ ↦ he₀_norm
  have hriesz_eq : ∀ j, rieszRep a z j = z j := fun j ↦ by
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [inner_rieszRep_left, real_inner_comm]
    rfl
  have hz_norm : ‖z 0‖ = 1 := by
    have hsq : ‖z 0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [z, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, he₀_norm, he₁_norm, he₀e₁, he₁e₀, conj_trivial]
      norm_num
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (z 0)])
  have hriesz_ortho : Orthonormal ℝ (rieszRep a z) :=
    orthonormal_subsingleton_iff.mpr fun j ↦ by rw [hriesz_eq j, Subsingleton.elim j 0, hz_norm]
  have hsol : IsVariationalSol a b hStar := fun h ↦ rfl
  have hfeas : IsMultiSliceFeasible v εHat hMS :=
    isMultiSliceFeasible_starProjection_of_forall v εHat fun k ↦ le_rfl
  have hgram : gramMatrix a v z 0 0 = 3 / 5 := by
    rw [gramMatrix_apply, hriesz_eq 0]
    simp only [z, v, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm,
      he₁e₀, conj_trivial]
    norm_num
  have he₁_orth : e₁ ∈ (nestedSubspace v (Fin.last 1))ᗮ := by
    rw [nestedSubspace_last, Submodule.mem_orthogonal]
    intro y hy
    refine Submodule.span_induction (fun u hu ↦ ?_) (inner_zero_left _)
      (fun u₁ u₂ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
      (fun c u _ hu ↦ by rw [inner_smul_left, hu, mul_zero]) hy
    rcases hu with ⟨_, rfl⟩
    exact he₀e₁
  have hgamma_pos : 0 < gammaConst a v z := by
    have hmem : e₁ ∈ {h ∈ (nestedSubspace v (Fin.last 1))ᗮ | ‖h‖ = 1} := ⟨he₁_orth, he₁_norm⟩
    have hle : Real.sqrt (∑ j : Fin 1, ⟪rieszRep a z j, e₁⟫_ℝ ^ 2) ≤ gammaConst a v z := by
      rw [gammaConst_def]
      exact le_csSup (bddAbove_gammaConst_set a v z) ⟨e₁, hmem, rfl⟩
    have hval : ⟪rieszRep a z 0, e₁⟫_ℝ = 4 / 5 := by
      rw [hriesz_eq 0]
      simp only [z, inner_add_left, inner_smul_left, he₀e₁, real_inner_self_eq_norm_sq, he₁_norm,
        conj_trivial]
      norm_num
    have hsqrt_pos : 0 < Real.sqrt (∑ j : Fin 1, ⟪rieszRep a z j, e₁⟫_ℝ ^ 2) := by
      rw [Fin.sum_univ_one, hval]
      positivity
    exact lt_of_lt_of_le hsqrt_pos hle
  have hgamma_le : gammaConst a v z ≤ 1 := gammaConst_le_one_of_orthonormal v hriesz_ortho
  have hdelta_pos : 0 < deltaBound (1 : Matrix (Fin 1) (Fin 1) ℝ) εHat (trueDist v hStar) 0 := by
    rw [deltaBound_def, Fin.sum_univ_one]
    have h0 : (0 : Fin 1).castSucc = 0 := rfl
    have hdist : trueDist v hStar 0 = ‖hStar‖ := by
      simp [trueDist_def, nestedSubspace_zero]
    have hhstar_pos : 0 < ‖hStar‖ := by
      rw [norm_pos_iff]
      intro h0_eq
      have hinner : ⟪e₀, hStar⟫_ℝ = 1 := by
        simp [hStar, inner_add_right, inner_smul_right, he₀_norm, he₀e₁]
      rw [h0_eq, inner_zero_right] at hinner
      norm_num at hinner
    simp only [Matrix.one_apply_eq, abs_one, one_mul, εHat, h0, hdist]
    linarith
  exact ⟨a, b, v, z, hStar, hMS, εHat, hv_ortho, hriesz_ortho, hsol, hfeas, hgram,
    hgamma_pos, hgamma_le, hdelta_pos⟩

end SanityWitness

end Papers.arxiv_1805_03910

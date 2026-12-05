module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilaria Castellano, "Topological entropy for
   locally linearly compact vector spaces and field extensions", arXiv:1809.02144 (v1),
   https://arxiv.org/abs/1809.02144v1, DOI: https://doi.org/10.1515/taa-2020-0005. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1809_02144.TopologicalEntropy

import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Good Subspaces, Bernoulli Shifts, and Block Reduction of Topological Entropy

This module continues the formalization of topological entropy for locally linearly compact
vector spaces under standard Lean axioms, developing good neighborhood bases `(G1)`–`(G2)` on
product spaces `ι → K`, computing the topological entropy of the left Bernoulli shift, and
proving the Castellano–Giordano Bruno block-reduction theorem reducing `topEntropy` on a split
locally linearly compact space `U × D` (`U` linearly compact, `D` discrete) to the linearly
compact `(c, c)` block endomorphism.

## Main declarations

* `Papers.arxiv_1809_02144.isGoodSubspace`,
  `Papers.arxiv_1809_02144.IsGoodSubspace`,
  `Papers.arxiv_1809_02144.goodOpenLCSubspace`,
  `Papers.arxiv_1809_02144.hasBasis_goodSubspace`: good subspaces `(G1)`–`(G2)` of `ι → K`
  forming a neighborhood basis at `0` for the Tychonoff topology.
* `Papers.arxiv_1809_02144.leftBernoulliShift`,
  `Papers.arxiv_1809_02144.topEntropy_leftBernoulliShift`: the left Bernoulli shift on
  `ℕ → V` and its topological entropy `d` on `ℕ → (Fin d → K)`.
* `Papers.arxiv_1809_02144.isLocallyLinearlyCompact_prod_discrete`,
  `Papers.arxiv_1809_02144.topEntropy_prod_discrete_eq_blockCC`: reduction of topological
  entropy on `U × D` (`U` linearly compact, `D` discrete) to the `(c, c)` block endomorphism.

## Source correspondence

* `arXiv:1809.02144v1`, Section 4.1:
  - Left Bernoulli shift and `Example 3.13(b)` of Castellano–Giordano Bruno:
    `leftBernoulliShift`, `topEntropy_leftBernoulliShift`.
  - `(G1)`–`(G2)` good subspaces: `isGoodSubspace`, `IsGoodSubspace`, `goodOpenLCSubspace`,
    `hasBasis_goodSubspace`.
* `arXiv:1809.02144v1`, Section 4.2:
  - Reduction to linearly compact spaces: `isLocallyLinearlyCompact_prod_discrete`,
    `topEntropy_prod_discrete_eq_blockCC`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology Pointwise ENNReal NNReal

namespace Papers.arxiv_1809_02144

universe u v w

private theorem finrank_le_of_surjective_er {K : Type v} [Field K] {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [FiniteDimensional K M]
    (f : M →ₗ[K] N) (hf : Function.Surjective f) :
    Module.finrank K N ≤ Module.finrank K M := by
  have heq : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hf
  have hle := LinearMap.finrank_range_le f
  rwa [heq, finrank_top] at hle

private theorem finrank_quotient_top_zero_er {K : Type v} [Field K] (M : Type*)
    [AddCommGroup M] [Module K M] :
    Module.finrank K (M ⧸ (⊤ : Submodule K M)) = 0 := by
  let _ : Subsingleton (M ⧸ (⊤ : Submodule K M)) :=
    Submodule.Quotient.subsingleton_iff.mpr rfl
  exact Module.finrank_zero_of_subsingleton

/-! ### Good Subspaces and the Left Bernoulli Shift -/

section GoodSubspacesAndShift

variable {K : Type v} [Field K] [TopologicalSpace K] [DiscreteTopology K]

/-- Condition `(G1)`–`(G2)` for a "good" open linearly compact `K`-subspace of `ι → K`:
`U = { x | ∀ i ∈ F, x i = 0 }` for a finite subset `F : Finset ι`, equivalently
`Submodule.pi Set.univ A` where `A i = ⊥` for `i ∈ F` and `A i = ⊤` for `i ∉ F`. -/
def isGoodSubspace (ι : Type*) (F : Finset ι) : Submodule K (ι → K) where
  carrier := { x | ∀ i ∈ F, x i = 0 }
  zero_mem' _ _ := rfl
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  smul_mem' c x hx i hi := by simp [hx i hi]

omit [TopologicalSpace K] [DiscreteTopology K] in
@[simp]
theorem mem_isGoodSubspace {ι : Type*} {F : Finset ι} {x : ι → K} :
    x ∈ isGoodSubspace (K := K) ι F ↔ ∀ i ∈ F, x i = 0 := Iff.rfl

omit [TopologicalSpace K] [DiscreteTopology K] in
/-- Equivalence between `isGoodSubspace ι F` and the coordinatewise product form `(G1)`–`(G2)`. -/
theorem isGoodSubspace_eq_pi {ι : Type*} [DecidableEq ι] (F : Finset ι) :
    isGoodSubspace (K := K) ι F = Submodule.pi Set.univ (fun i ↦ if i ∈ F then ⊥ else ⊤) := by
  ext x
  simp only [mem_isGoodSubspace, Submodule.mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · intro h i
    by_cases hi : i ∈ F
    · simp [hi, h i hi]
    · simp [hi]
  · intro h i hi
    simpa [hi] using h i

/-- Predicate asserting that `U : OpenLCSubspace K (ι → K)` is a good subspace `(G1)`–`(G2)`. -/
def IsGoodSubspace {ι : Type*} (U : OpenLCSubspace K (ι → K)) : Prop :=
  ∃ F : Finset ι, U.1 = isGoodSubspace ι F

/-- Every good subspace `isGoodSubspace ι F` is open in the product topology on `ι → K`. -/
theorem isGoodSubspace_isOpen {ι : Type*} (F : Finset ι) :
    IsOpen (isGoodSubspace (K := K) ι F : Set (ι → K)) := by
  have heq : (isGoodSubspace (K := K) ι F : Set (ι → K)) =
      Set.pi (F : Set ι) fun _ ↦ ({0} : Set K) := by
    ext x
    simp [Set.mem_pi]
  rw [heq]
  exact isOpen_set_pi F.finite_toSet fun _ _ ↦ isOpen_discrete _

/-- Every good subspace `isGoodSubspace ι F` is linearly compact in `ι → K`. -/
theorem isGoodSubspace_isLinearlyCompact {ι : Type*} (F : Finset ι) :
    IsLinearlyCompact K (isGoodSubspace (K := K) ι F) := by
  have hpi : IsLinearlyCompact K (ι → K) := IsLinearlyCompact.pi_field
  have hcl : IsClosed (isGoodSubspace (K := K) ι F : Set (ι → K)) := by
    have heq : (isGoodSubspace (K := K) ι F : Set (ι → K)) =
        ⋂ i ∈ F, Function.eval i ⁻¹' ({0} : Set K) := by
      ext x
      simp [Function.eval]
    rw [heq]
    exact isClosed_biInter fun i _ ↦ isClosed_singleton.preimage (continuous_apply i)
  exact IsLinearlyCompact.submodule_of_isClosed hcl

/-- Bundle `isGoodSubspace ι F` as an `OpenLCSubspace K (ι → K)`. -/
def goodOpenLCSubspace {ι : Type*} (F : Finset ι) : OpenLCSubspace K (ι → K) :=
  ⟨isGoodSubspace ι F, isGoodSubspace_isOpen F, isGoodSubspace_isLinearlyCompact F⟩

/-- The good subspaces form a neighborhood basis at `0` for the Tychonoff topology on `ι → K`
(`(G1)`–`(G2)`). -/
theorem hasBasis_goodSubspace (ι : Type*) :
    (𝓝 (0 : ι → K)).HasBasis (fun U : OpenLCSubspace K (ι → K) ↦ IsGoodSubspace U)
      (fun U ↦ (U.1 : Set (ι → K))) := by
  refine Filter.hasBasis_iff.mpr fun t ↦ ?_
  constructor
  · intro ht
    rw [nhds_pi] at ht
    have hpi_pure : Filter.pi (fun i : ι ↦ 𝓝 ((0 : ι → K) i)) =
        Filter.pi (fun _ : ι ↦ pure (0 : K)) := by
      congr 1; funext i
      exact congrFun (nhds_discrete K) 0
    rw [hpi_pure] at ht
    rcases Filter.mem_pi_pure.mp ht with ⟨I, hIfin, hI_sub⟩
    classical
    let F := hIfin.toFinset
    refine ⟨goodOpenLCSubspace F, ⟨F, rfl⟩, fun x hx ↦ hI_sub x fun i hi ↦ ?_⟩
    exact hx i (hIfin.mem_toFinset.mpr hi)
  · rintro ⟨U, ⟨F, hUF⟩, hUt⟩
    exact Filter.mem_of_superset ((hUF ▸ isGoodSubspace_isOpen (K := K) F).mem_nhds U.1.zero_mem)
      hUt

/-- The left Bernoulli shift `β : (ℕ → V) →L[K] (ℕ → V)` sending `(v_n)_{n ∈ ℕ}` to
`(v_{n+1})_{n ∈ ℕ}`. -/
def leftBernoulliShift (V : Type*) [AddCommGroup V] [Module K V] [TopologicalSpace V] :
    (ℕ → V) →L[K] (ℕ → V) where
  toFun v n := v (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun n ↦ continuous_apply (n + 1)

omit [TopologicalSpace K] [DiscreteTopology K] in
@[simp]
theorem leftBernoulliShift_apply {V : Type*} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    (v : ℕ → V) (n : ℕ) :
    leftBernoulliShift (K := K) V v n = v (n + 1) := rfl

omit [TopologicalSpace K] [DiscreteTopology K] in
@[simp]
theorem leftBernoulliShift_pow_apply {V : Type*} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    (v : ℕ → V) (j n : ℕ) :
    ((leftBernoulliShift (K := K) V) ^ j) v n = v (n + j) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
      rw [pow_succ']
      change leftBernoulliShift (K := K) V (((leftBernoulliShift (K := K) V) ^ j) v) n =
        v (n + (j + 1))
      rw [leftBernoulliShift_apply, ih]
      ring_nf

/-- The topological entropy of the left Bernoulli shift on `ℕ → (Fin d → K)` equals `d`. -/
theorem topEntropy_leftBernoulliShift (d : ℕ) :
    let _ : IsLocallyLinearlyCompact K (ℕ → (Fin d → K)) :=
      have _ : IsLinearlyCompact K (Fin d → K) :=
        isLinearlyCompact_iff_finiteDimensional_of_discrete.mpr inferInstance
      (IsLinearlyCompact.pi (K := K) (V := fun _ : ℕ ↦ Fin d → K)).isLocallyLinearlyCompact
    topEntropy (leftBernoulliShift (K := K) (Fin d → K)) = d := by
  have _ : IsLinearlyCompact K (Fin d → K) :=
    isLinearlyCompact_iff_finiteDimensional_of_discrete.mpr inferInstance
  have _ : IsLinearlyCompact K (ℕ → (Fin d → K)) := IsLinearlyCompact.pi
  let _ : IsLocallyLinearlyCompact K (ℕ → (Fin d → K)) :=
    IsLinearlyCompact.isLocallyLinearlyCompact
  have _ : IsLinearlyCompact K ((ℕ × Fin d) → K) := IsLinearlyCompact.pi_field
  let _ : IsLocallyLinearlyCompact K ((ℕ × Fin d) → K) :=
    IsLinearlyCompact.isLocallyLinearlyCompact
  let V := ℕ → (Fin d → K)
  let σ : V →L[K] V := leftBernoulliShift (K := K) (Fin d → K)
  let e : V ≃L[K] ((ℕ × Fin d) → K) :=
    { toLinearEquiv :=
        { toFun := fun v p ↦ v p.1 p.2
          invFun := fun f n i ↦ f (n, i)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      continuous_toFun := continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)
      continuous_invFun := continuous_pi fun n ↦ continuous_pi fun i ↦ continuous_apply (n, i) }
  let σ' : ((ℕ × Fin d) → K) →L[K] ((ℕ × Fin d) → K) :=
    (e.toContinuousLinearMap.comp σ).comp e.symm.toContinuousLinearMap
  have hcongr : topEntropy σ = topEntropy σ' := (topEntropy_congr e σ).symm
  have hσ'_pow : ∀ (j : ℕ) (f : (ℕ × Fin d) → K) (n : ℕ) (i : Fin d),
      (σ' ^ j) f (n, i) = f (n + j, i) := by
    intro j f n i
    induction j generalizing n with
    | zero => simp
    | succ j ih =>
        rw [pow_succ']
        change σ' ((σ' ^ j) f) (n, i) = _
        have h1 : σ' ((σ' ^ j) f) (n, i) = (σ' ^ j) f (n + 1, i) := rfl
        rw [h1, ih]
        ring_nf
  have hB : (𝓝 (0 : (ℕ × Fin d) → K)).HasBasis
      (fun U : OpenLCSubspace K ((ℕ × Fin d) → K) ↦ U ∈ { U | IsGoodSubspace U })
      (fun U ↦ (U.1 : Set ((ℕ × Fin d) → K))) :=
    hasBasis_goodSubspace (K := K) (ℕ × Fin d)
  have hσ'_eq : topEntropy σ' =
      ⨆ (U : OpenLCSubspace K ((ℕ × Fin d) → K)) (_ : IsGoodSubspace U),
        (localEntropy σ' U : ℝ≥0∞) :=
    topEntropy_eq_iSup_basis σ' (B := { U | IsGoodSubspace U }) hB
  have hloc_le : ∀ F : Finset (ℕ × Fin d),
      localEntropy σ' (goodOpenLCSubspace F) ≤ d := by
    intro F
    rcases eq_or_ne F ∅ with rfl | _
    · have h0 : ∀ n : ℕ, cotrajectoryCodim σ' (goodOpenLCSubspace (K := K) ∅).1 n = 0 := by
        intro n
        have htop : (cotrajectory σ' (goodOpenLCSubspace (K := K) ∅).1 n).comap
            (goodOpenLCSubspace (K := K) ∅).1.subtype = ⊤ := by
          rw [eq_top_iff]
          intro ⟨x, _⟩ _
          exact mem_cotrajectory.mpr fun j _ _ hi ↦ by simp at hi
        rw [cotrajectoryCodim_apply, htop]
        exact finrank_quotient_top_zero_er _
      have hloc0 : localEntropy σ' (goodOpenLCSubspace (K := K) ∅) = 0 := by
        ext
        exact localEntropy_eq_of_tendsto σ' _ (tendsto_const_nhds.congr fun n ↦ by simp [h0 n])
      rw [hloc0]
      exact zero_le
    · let M : ℕ := F.sup Prod.fst + 1
      have hcodim_le : ∀ n : ℕ,
          cotrajectoryCodim σ' (goodOpenLCSubspace (K := K) F).1 n ≤ d * (M + n) := by
        intro n
        let U := goodOpenLCSubspace (K := K) F
        let idx : Finset (ℕ × Fin d) := Finset.range (M + n) ×ˢ Finset.univ
        let res : U.1 →ₗ[K] (idx → K) :=
          { toFun := fun p q ↦ p.1 q.1
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        have hker : LinearMap.ker res ≤ (cotrajectory σ' U.1 n).comap U.1.subtype := by
          intro ⟨f, _⟩ hfker
          refine mem_cotrajectory.mpr fun j hj ⟨m, i⟩ hm ↦ ?_
          rw [hσ'_pow]
          have hm_le : m ≤ F.sup Prod.fst := Finset.le_sup (f := Prod.fst) hm
          have hm_lt : m < M := Nat.lt_succ_of_le hm_le
          have hmem_idx : (m + j, i) ∈ idx :=
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_univ _⟩
          exact congrFun hfker ⟨(m + j, i), hmem_idx⟩
        let q : (U.1 ⧸ LinearMap.ker res) →ₗ[K]
            (U.1 ⧸ (cotrajectory σ' U.1 n).comap U.1.subtype) :=
          Submodule.factor hker
        have hinj_res : Function.Injective ((LinearMap.ker res).liftQ res (fun _ h ↦ h)) :=
          LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
        let _ : FiniteDimensional K (idx → K) := inferInstance
        let _ : FiniteDimensional K (U.1 ⧸ LinearMap.ker res) :=
          FiniteDimensional.of_injective _ hinj_res
        have hsurj : Function.Surjective q := Submodule.factor_surjective hker
        have h1 : cotrajectoryCodim σ' U.1 n ≤ Module.finrank K (U.1 ⧸ LinearMap.ker res) :=
          finrank_le_of_surjective_er q hsurj
        have h2 : Module.finrank K (U.1 ⧸ LinearMap.ker res) ≤ Module.finrank K (idx → K) :=
          LinearMap.finrank_le_finrank_of_injective hinj_res
        have hcard : Fintype.card idx = d * (M + n) := by
          simp [idx, Fintype.card_coe, Finset.card_product, mul_comm]
        rw [Module.finrank_pi, hcard] at h2
        exact h1.trans h2
      change ((localEntropy σ' (goodOpenLCSubspace (K := K) F) : ℝ) ≤ (d : ℝ))
      have hrhs : Tendsto (fun n : ℕ ↦ ((d : ℝ) * M) / n + (d : ℝ)) atTop (𝓝 (0 + (d : ℝ))) :=
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
      rw [zero_add] at hrhs
      refine le_of_tendsto_of_tendsto (tendsto_localEntropy σ' _) hrhs ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hcast : ((cotrajectoryCodim σ' (goodOpenLCSubspace (K := K) F).1 n : ℝ)) ≤
          (d : ℝ) * M + (d : ℝ) * n := by
        exact_mod_cast (hcodim_le n).trans_eq (Nat.mul_add d M n)
      calc
        (cotrajectoryCodim σ' (goodOpenLCSubspace (K := K) F).1 n : ℝ) / n
            ≤ ((d : ℝ) * M + (d : ℝ) * n) / n :=
              div_le_div_of_nonneg_right hcast (Nat.cast_nonneg n)
        _ = ((d : ℝ) * M) / n + (d : ℝ) := by
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp
  let F₀ : Finset (ℕ × Fin d) := {0} ×ˢ Finset.univ
  have hloc_F₀ : localEntropy σ' (goodOpenLCSubspace (K := K) F₀) = d := by
    let U₀ := goodOpenLCSubspace (K := K) F₀
    have hcodim_eq : ∀ n : ℕ, 1 ≤ n →
        cotrajectoryCodim σ' U₀.1 n = d * (n - 1) := by
      intro n hn
      let res : U₀.1 →ₗ[K] (Fin (n - 1) × Fin d → K) :=
        { toFun := fun p q ↦ p.1 (q.1.1 + 1, q.2)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hsurj : Function.Surjective res := by
        intro g
        let f : (ℕ × Fin d) → K := fun (m, i) ↦
          if _ : m = 0 then 0 else if hm : m - 1 < n - 1 then g (⟨m - 1, hm⟩, i) else 0
        have hfU : f ∈ U₀.1 := by
          intro ⟨m, i⟩ hm
          have hm0 : m = 0 := (Finset.mem_singleton.mp (Finset.mem_product.mp hm).1)
          simp [f, hm0]
        refine ⟨⟨f, hfU⟩, funext fun ⟨⟨k, hk⟩, i⟩ ↦ ?_⟩
        simp [res, f, hk]
      have hker : LinearMap.ker res = (cotrajectory σ' U₀.1 n).comap U₀.1.subtype := by
        ext ⟨f, hfU⟩
        simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, res]
        constructor
        · intro h
          refine mem_cotrajectory.mpr fun j hj ⟨m, i⟩ hm ↦ ?_
          have hm0 : m = 0 := (Finset.mem_singleton.mp (Finset.mem_product.mp hm).1)
          subst hm0
          rw [hσ'_pow, zero_add]
          rcases Nat.eq_zero_or_pos j with rfl | hj_pos
          · exact hfU (0, i) hm
          · have hj1 : j - 1 < n - 1 := by omega
            have hval : f ((j - 1) + 1, i) = 0 := congrFun h (⟨j - 1, hj1⟩, i)
            have hj_eq : (j - 1) + 1 = j := Nat.sub_add_cancel hj_pos
            rwa [hj_eq] at hval
        · intro hcot
          ext ⟨⟨k, hk⟩, i⟩
          have hmem := mem_cotrajectory.mp hcot (k + 1) (by omega)
          have hF : (0, i) ∈ F₀ := by simp [F₀]
          have h0i := hmem (0, i) hF
          rw [hσ'_pow, zero_add] at h0i
          exact h0i
      have h1 := LinearEquiv.finrank_eq
        ((Submodule.quotEquivOfEq _ _ hker.symm).trans (res.quotKerEquivOfSurjective hsurj))
      rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at h1
      exact h1
    ext
    refine localEntropy_eq_of_tendsto σ' U₀ ?_
    have hlim : Tendsto (fun n : ℕ ↦ ((d : ℝ) * (n - 1 : ℕ)) / n) atTop (𝓝 (d : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (d : ℝ) * (1 - (n : ℝ)⁻¹)) atTop (𝓝 ((d : ℝ) * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_inv_atTop_nhds_zero_nat)
      rw [sub_zero, mul_one] at h1
      refine h1.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      change (d : ℝ) * (1 - (n : ℝ)⁻¹) = ((d : ℝ) * ((n - 1 : ℕ) : ℝ)) / n
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hn, Nat.cast_one]
      field_simp
    refine hlim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    simp [hcodim_eq n hn]
  change topEntropy σ = d
  rw [hcongr, hσ'_eq]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun U ⟨F, hUF⟩ ↦ ?_
    have heqU : U = goodOpenLCSubspace F := Subtype.ext hUF
    rw [heqU]
    exact ENNReal.coe_le_coe.mpr (hloc_le F)
  · have hF₀ := le_iSup₂ (f := fun (U : OpenLCSubspace K ((ℕ × Fin d) → K)) (_ : IsGoodSubspace U) ↦
      (localEntropy σ' U : ℝ≥0∞)) (goodOpenLCSubspace (K := K) F₀) ⟨F₀, rfl⟩
    simpa [hloc_F₀] using hF₀

end GoodSubspacesAndShift

/-! ### Castellano–Giordano Bruno Reduction to Linearly Compact Part -/

section BlockReduction

variable {K : Type v} [Field K]

/-- The product `U × D` of a linearly compact `K`-space `U` and a discrete `K`-space `D` is
locally linearly compact over `K`. -/
theorem isLocallyLinearlyCompact_prod_discrete {U : Type u} {D : Type w}
    [AddCommGroup U] [Module K U] [TopologicalSpace U] [IsLinearlyCompact K U]
    [AddCommGroup D] [Module K D] [TopologicalSpace D] [DiscreteTopology D] :
    IsLocallyLinearlyCompact K (U × D) := by
  refine isLocallyLinearlyCompact_iff_exists_open_isLinearlyCompact.mpr ?_
  refine ⟨LinearMap.range (LinearMap.inl K U D), ?_, ?_⟩
  · have heq : (LinearMap.range (LinearMap.inl K U D) : Set (U × D)) =
        Prod.snd ⁻¹' ({0} : Set D) := by
      ext ⟨u, d⟩
      exact ⟨fun ⟨x, hx⟩ ↦ (Prod.mk.inj hx).2.symm, fun hd ↦ ⟨u, Prod.ext rfl hd.symm⟩⟩
    rw [heq]
    exact (isOpen_discrete _).preimage continuous_snd
  · let e : U ≃L[K] LinearMap.range (LinearMap.inl K U D) :=
      { toLinearEquiv :=
          { toFun := fun u ↦ ⟨(u, 0), u, rfl⟩
            invFun := fun p ↦ p.1.1
            map_add' := fun _ _ ↦ by apply Subtype.ext; ext <;> simp
            map_smul' := fun c u ↦ by apply Subtype.ext; ext <;> simp
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨⟨u, d⟩, ⟨u', hu'⟩⟩ ↦ by cases hu'; rfl }
        continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
        continuous_invFun := continuous_fst.comp continuous_subtype_val }
    exact IsLinearlyCompact.of_continuousLinearEquiv e

/-- On a product `U × D` of a linearly compact `K`-space `U` and a discrete `K`-space `D`, every
continuous `K`-linear endomorphism `φ : (U × D) →L[K] (U × D)` has the same topological entropy as
its `(c, c)` block `φ_cc = fst ∘ φ ∘ inl : U →L[K] U`. -/
theorem topEntropy_prod_discrete_eq_blockCC {U : Type u} {D : Type w}
    [AddCommGroup U] [Module K U] [TopologicalSpace U] [IsLinearlyCompact K U]
    [AddCommGroup D] [Module K D] [TopologicalSpace D] [DiscreteTopology D]
    (φ : (U × D) →L[K] (U × D)) :
    topEntropy φ = topEntropy ((ContinuousLinearMap.fst K U D).comp
      (φ.comp (ContinuousLinearMap.inl K U D))) := by
  let _ : IsLocallyLinearlyCompact K U := IsLinearlyCompact.isLocallyLinearlyCompact
  let hProd : IsLocallyLinearlyCompact K (U × D) := isLocallyLinearlyCompact_prod_discrete
  let φ_cc : U →L[K] U := (ContinuousLinearMap.fst K U D).comp
    (φ.comp (ContinuousLinearMap.inl K U D))
  let _ : T2Space U := inferInstance
  let _ : IsLinearTopology K U := inferInstance
  let _ : T2Space (U × D) := hProd.t2Space
  let _ : IsLinearTopology K (U × D) := hProd.isLinearTopology
  let φ_cd : U →L[K] D := (ContinuousLinearMap.snd K U D).comp
    (φ.comp (ContinuousLinearMap.inl K U D))
  have hker_open : IsOpen (LinearMap.ker (φ_cd : U →ₗ[K] D) : Set U) :=
    (isOpen_discrete ({0} : Set D)).preimage φ_cd.continuous
  let K₀ : Submodule K U := LinearMap.ker (φ_cd : U →ₗ[K] D)
  let BU : Set (OpenLCSubspace K U) := { U₀ | U₀.1 ≤ K₀ }
  have hBU : (𝓝 (0 : U)).HasBasis (fun U₀ : OpenLCSubspace K U ↦ U₀ ∈ BU)
      (fun U₀ ↦ (U₀.1 : Set U)) := by
    refine Filter.hasBasis_iff.mpr fun t ↦ ?_
    constructor
    · intro ht
      have ht' : t ∩ (K₀ : Set U) ∈ 𝓝 (0 : U) :=
        Filter.inter_mem ht (hker_open.mem_nhds K₀.zero_mem)
      rcases (IsLocallyLinearlyCompact.hasBasis_open_isLinearlyCompact (K := K) (V := U)).mem_iff.mp
        ht' with ⟨U₀, ⟨hU₀_open, hU₀_lc⟩, hU₀_sub⟩
      refine ⟨⟨U₀, hU₀_open, hU₀_lc⟩, ?_, fun u hu ↦ (hU₀_sub hu).1⟩
      intro u hu
      exact (hU₀_sub hu).2
    · rintro ⟨U₀, _, hU₀t⟩
      exact Filter.mem_of_superset (U₀.2.1.mem_nhds U₀.1.zero_mem) hU₀t
  let prodSub : OpenLCSubspace K U → OpenLCSubspace K (U × D) := fun U₀ ↦
    ⟨U₀.1.map (LinearMap.inl K U D),
     by
       have heq : (U₀.1.map (LinearMap.inl K U D) : Set (U × D)) =
           (U₀.1 : Set U) ×ˢ ({0} : Set D) := by
         ext ⟨u, d⟩
         simp only [SetLike.mem_coe, Submodule.mem_map, LinearMap.inl_apply, Prod.mk.injEq,
           Set.mem_prod, Set.mem_singleton_iff]
         exact ⟨fun ⟨u', hu', h1, h2⟩ ↦ ⟨h1 ▸ hu', h2.symm⟩, fun ⟨hu, hd⟩ ↦ ⟨u, hu, rfl, hd.symm⟩⟩
       rw [heq]
       exact U₀.2.1.prod (isOpen_discrete _),
     by
       let _ : IsLinearlyCompact K U₀.1 := U₀.2.2
       let eU : U₀.1 ≃L[K] (U₀.1.map (LinearMap.inl K U D)) :=
         { toLinearEquiv :=
             { toFun := fun p ↦ ⟨(p.1, 0), Submodule.mem_map_of_mem p.2⟩
               invFun := fun p ↦ ⟨p.1.1, by
                 rcases Submodule.mem_map.mp p.2 with ⟨u', hu', h⟩
                 have h1 := (Prod.mk.inj h).1
                 rwa [← h1]⟩
               map_add' := fun _ _ ↦ by apply Subtype.ext; ext <;> simp
               map_smul' := fun _ _ ↦ by apply Subtype.ext; ext <;> simp
               left_inv := fun _ ↦ rfl
               right_inv := fun ⟨⟨u, d⟩, hp⟩ ↦ by
                 rcases Submodule.mem_map.mp hp with ⟨u', hu', h⟩
                 cases h
                 rfl }
           continuous_toFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
           continuous_invFun := (continuous_fst.comp continuous_subtype_val).subtype_mk (fun p ↦ by
             rcases Submodule.mem_map.mp p.2 with ⟨u', hu', h⟩
             have h1 : u' = p.1.1 := (Prod.mk.inj h).1
             change p.1.1 ∈ U₀.1
             rwa [← h1]) }
       exact @IsLinearlyCompact.of_continuousLinearEquiv K U₀.1 _ _ _ _
         (U₀.1.map (LinearMap.inl K U D)) _ _ _ U₀.2.2 eU⟩
  let BProd : Set (OpenLCSubspace K (U × D)) := prodSub '' BU
  have hBProd : (𝓝 (0 : U × D)).HasBasis
      (fun W₀ : OpenLCSubspace K (U × D) ↦ W₀ ∈ BProd) (fun W₀ ↦ (W₀.1 : Set (U × D))) := by
    refine Filter.hasBasis_iff.mpr fun t ↦ ?_
    constructor
    · intro ht
      rw [nhds_prod_eq] at ht
      rcases Filter.mem_prod_iff.mp ht with ⟨sU, hsU, sD, hsD, hs_sub⟩
      rcases hBU.mem_iff.mp hsU with ⟨U₀, hU₀_mem, hU₀_sub⟩
      refine ⟨prodSub U₀, ⟨U₀, hU₀_mem, rfl⟩, ?_⟩
      rintro ⟨u, d⟩ ⟨u', hu', h⟩
      cases h
      exact hs_sub (Set.mk_mem_prod (hU₀_sub hu') (mem_of_mem_nhds hsD))
    · rintro ⟨W₀, ⟨U₀, _, rfl⟩, hW₀t⟩
      exact Filter.mem_of_superset ((prodSub U₀).2.1.mem_nhds (prodSub U₀).1.zero_mem) hW₀t
  have hloc_eq : ∀ U₀ ∈ BU, localEntropy φ (prodSub U₀) = localEntropy φ_cc U₀ := by
    intro U₀ hU₀
    have hpow_in_U₀ : ∀ (n : ℕ) (u : U), (∀ j < n, (φ_cc ^ j) u ∈ U₀.1) →
        ∀ j ≤ n, (φ ^ j) (u, (0 : D)) = ((φ_cc ^ j) u, 0) := by
      intro n u hu j hj
      induction j with
      | zero => simp
      | succ j ih =>
          have hj_lt : j < n := Nat.lt_of_succ_le hj
          have hih := ih (Nat.le_of_lt hj_lt)
          rw [pow_succ']
          change φ ((φ ^ j) (u, 0)) = ((φ_cc ^ (j + 1)) u, 0)
          rw [hih]
          have hmem : (φ_cc ^ j) u ∈ U₀.1 := hu j hj_lt
          have hker : φ_cd ((φ_cc ^ j) u) = 0 := LinearMap.mem_ker.mp (hU₀ hmem)
          rw [pow_succ']
          change φ ((φ_cc ^ j) u, 0) = (φ_cc ((φ_cc ^ j) u), 0)
          ext
          · rfl
          · exact hker
    have hmem_cot : ∀ (n : ℕ) (u : U),
        (u, (0 : D)) ∈ cotrajectory φ (prodSub U₀).1 n ↔ u ∈ cotrajectory φ_cc U₀.1 n := by
      intro n u
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · constructor
        · intro h
          have hrec : ∀ j ≤ n, j ≠ 0 →
              (∀ r < j, (φ_cc ^ r) u ∈ U₀.1) ∧
                (φ ^ (j - 1)) (u, (0 : D)) = ((φ_cc ^ (j - 1)) u, 0) := by
            intro j hj _
            induction j with
            | zero => contradiction
            | succ j ihj =>
                rcases eq_or_ne j 0 with rfl | hj0
                · refine ⟨fun r hr ↦ ?_, by simp⟩
                  have hr0 : r = 0 := Nat.lt_one_iff.mp hr
                  subst hr0
                  have h0 := mem_cotrajectory.mp h 0 (Nat.pos_of_ne_zero hn0)
                  rcases Submodule.mem_map.mp h0 with ⟨u', hu', hmk⟩
                  have h1 : u' = u := (Prod.mk.inj hmk).1
                  rwa [← h1]
                · obtain ⟨ih1, _⟩ := ihj (Nat.le_of_lt hj) hj0
                  have hj_lt : j < n := Nat.lt_of_succ_le hj
                  have hpow_j := hpow_in_U₀ j u ih1 j le_rfl
                  have hj_mem := mem_cotrajectory.mp h j hj_lt
                  rw [hpow_j] at hj_mem
                  rcases Submodule.mem_map.mp hj_mem with ⟨u', hu', hmk⟩
                  have hu'_eq : u' = (φ_cc ^ j) u := (Prod.mk.inj hmk).1
                  have hφ_cc_j : (φ_cc ^ j) u ∈ U₀.1 := hu'_eq ▸ hu'
                  refine ⟨fun r hr ↦ ?_, hpow_j⟩
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hrlt | rfl
                  · exact ih1 r hrlt
                  · exact hφ_cc_j
          exact mem_cotrajectory.mpr (hrec n le_rfl hn0).1
        · intro hu
          refine mem_cotrajectory.mpr fun j hj ↦ ?_
          rw [hpow_in_U₀ n u (mem_cotrajectory.mp hu) j (Nat.le_of_lt hj)]
          exact Submodule.mem_map_of_mem (mem_cotrajectory.mp hu j hj)
    have hcodim : ∀ n : ℕ,
        cotrajectoryCodim φ (prodSub U₀).1 n = cotrajectoryCodim φ_cc U₀.1 n := by
      intro n
      let iso : (prodSub U₀).1 ≃ₗ[K] U₀.1 :=
        { toFun := fun p ↦ ⟨p.1.1, by
            rcases Submodule.mem_map.mp p.2 with ⟨u', hu', h⟩
            rwa [← (Prod.mk.inj h).1]⟩
          invFun := fun p ↦ ⟨(p.1, 0), Submodule.mem_map_of_mem p.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun ⟨⟨u, d⟩, hp⟩ ↦ by
            rcases Submodule.mem_map.mp hp with ⟨u', hu', h⟩
            cases h; rfl
          right_inv := fun _ ↦ rfl }
      have heq_sub : ((cotrajectory φ (prodSub U₀).1 n).comap (prodSub U₀).1.subtype).map
          (iso : (prodSub U₀).1 →ₗ[K] U₀.1) =
          (cotrajectory φ_cc U₀.1 n).comap U₀.1.subtype := by
        ext ⟨u, hu⟩
        simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, iso]
        constructor
        · rintro ⟨⟨⟨u', d'⟩, hp'⟩, hcot, hEq⟩
          have hu'_eq : u' = u := congrArg Subtype.val hEq
          subst hu'_eq
          rcases Submodule.mem_map.mp hp' with ⟨u'', _, h⟩
          have hd'0 : d' = 0 := (Prod.mk.inj h).2.symm
          change (u', d') ∈ cotrajectory φ (prodSub U₀).1 n at hcot
          rw [hd'0] at hcot
          exact (hmem_cot n u').mp hcot
        · intro hcot
          exact ⟨⟨(u, 0), Submodule.mem_map_of_mem hu⟩, (hmem_cot n u).mpr hcot, rfl⟩
      exact LinearEquiv.finrank_eq (Submodule.Quotient.equiv _ _ iso heq_sub)
    ext
    exact localEntropy_eq_of_tendsto φ (prodSub U₀)
      ((tendsto_localEntropy φ_cc U₀).congr fun n ↦ by simp [hcodim n])
  have h1 := topEntropy_eq_iSup_basis φ hBProd
  have h2 := topEntropy_eq_iSup_basis (K := K) φ_cc hBU
  change topEntropy φ = topEntropy φ_cc
  rw [h1, h2]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun W₀ ⟨U₀, hU₀, hW₀⟩ ↦ ?_
    rw [← hW₀, hloc_eq U₀ hU₀]
    exact le_iSup₂ (f := fun (U₁ : OpenLCSubspace K U) (_ : U₁ ∈ BU) ↦
      (localEntropy φ_cc U₁ : ℝ≥0∞)) U₀ hU₀
  · refine iSup₂_le fun U₀ hU₀ ↦ ?_
    rw [← hloc_eq U₀ hU₀]
    exact le_iSup₂ (f := fun (W₀ : OpenLCSubspace K (U × D)) (_ : W₀ ∈ BProd) ↦
      (localEntropy φ W₀ : ℝ≥0∞)) (prodSub U₀) ⟨U₀, hU₀, rfl⟩

end BlockReduction

end Papers.arxiv_1809_02144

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

public import Mathlib.Analysis.Subadditive
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_1809_02144.LinearlyCompactDuality

import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Topological Entropy for Locally Linearly Compact Vector Spaces

This module formalizes the topological entropy $\mathrm{ent}_K^*(V, \phi)$ of continuous
`K`-linear endomorphisms on locally linearly compact `K`-vector spaces under standard Lean axioms,
proving Fekete convergence of the local entropy sequence and properties `(eP1)`–`(eP5)`. Good
neighborhood bases, the left Bernoulli shift computation, and the block-reduction theorem are in
`Papers.arxiv_1809_02144.EntropyReduction`.

## Main declarations

* `Papers.arxiv_1809_02144.cotrajectory`,
  `Papers.arxiv_1809_02144.cotrajectory_antitone`,
  `Papers.arxiv_1809_02144.cotrajectory_isOpen`,
  `Papers.arxiv_1809_02144.cotrajectory_isLinearlyCompact`,
  `Papers.arxiv_1809_02144.finiteDimensional_quotient_cotrajectory`: the $n$-cotrajectory
  $C_n^K(\phi, U) = \bigcap_{j=0}^{n-1} \phi^{-j}(U)$ and its finite-codimensional quotient.
* `Papers.arxiv_1809_02144.localEntropy`,
  `Papers.arxiv_1809_02144.tendsto_localEntropy`,
  `Papers.arxiv_1809_02144.topEntropy`: local entropy $H_K^*(\phi, U)$ and topological entropy
  $\mathrm{ent}_K^*(V, \phi) : \mathbb{R}_{\ge 0}^\infty$ (`ENNReal`).
* `Papers.arxiv_1809_02144.topEntropy_congr`,
  `Papers.arxiv_1809_02144.topEntropy_ge_submodule`,
  `Papers.arxiv_1809_02144.topEntropy_ge_quotient`,
  `Papers.arxiv_1809_02144.topEntropy_iterate`,
  `Papers.arxiv_1809_02144.quotientSystem`,
  `Papers.arxiv_1809_02144.topEntropy_invLim_of_equiv`,
  `Papers.arxiv_1809_02144.topEntropy_invLim`,
  `Papers.arxiv_1809_02144.topEntropy_eq_iSup_basis`: properties `(eP1)`–`(eP5)`
  (conjugation invariance, monotonicity on closed invariant subspaces and quotients, logarithmic
  law, continuity on inverse limits, and change of local basis).

## Source correspondence

* `arXiv:1809.02144v1`, Section 2.3:
  - `eq:top`: `cotrajectory`, `localEntropy`, `tendsto_localEntropy`, `topEntropy`.
  - `(eP1)`–`(eP5)`: `topEntropy_congr`, `topEntropy_ge_submodule`, `topEntropy_ge_quotient`,
    `topEntropy_iterate`, `topEntropy_invLim_of_equiv`, `topEntropy_invLim`,
    `topEntropy_eq_iSup_basis`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology Pointwise ENNReal NNReal

namespace Papers.arxiv_1809_02144

universe u v w

/-! ### Helper Dimension Lemmas -/

section Helpers

variable {K : Type v} [Field K]

private theorem finrank_le_of_surjective' {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K M]
    (f : M →ₗ[K] N) (hf : Function.Surjective f) :
    Module.finrank K N ≤ Module.finrank K M := by
  have heq : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hf
  have hle := LinearMap.finrank_range_le f
  rwa [heq, finrank_top] at hle

private theorem finrank_quotient_top_zero (M : Type*) [AddCommGroup M] [Module K M] :
    Module.finrank K (M ⧸ (⊤ : Submodule K M)) = 0 := by
  let _ : Subsingleton (M ⧸ (⊤ : Submodule K M)) :=
    Submodule.Quotient.subsingleton_iff.mpr rfl
  exact Module.finrank_zero_of_subsingleton

private theorem finrank_quotient_tower {M : Type*} [AddCommGroup M] [Module K M]
    (A B : Submodule K M) (hAB : A ≤ B) [FiniteDimensional K (M ⧸ A)] :
    Module.finrank K (M ⧸ A) =
      Module.finrank K (M ⧸ B) + Module.finrank K (B ⧸ A.comap B.subtype) := by
  let S_sub : Submodule K (M ⧸ A) := B.map A.mkQ
  have hquot_equiv : ((M ⧸ A) ⧸ S_sub) ≃ₗ[K] (M ⧸ B) :=
    Submodule.quotientQuotientEquivQuotient A B hAB
  have hrank_add := Submodule.finrank_quotient_add_finrank S_sub
  rw [LinearEquiv.finrank_eq hquot_equiv] at hrank_add
  have heq : S_sub = LinearMap.range (A.mkQ.comp B.subtype) := by
    ext y; simp [S_sub]
  have h2 : (B ⧸ A.comap B.subtype) ≃ₗ[K] LinearMap.range (A.mkQ.comp B.subtype) :=
    { toLinearMap := (A.comap B.subtype).liftQ
        (LinearMap.rangeRestrict (A.mkQ.comp B.subtype))
        (fun x hx ↦ by
          apply Subtype.ext
          change A.mkQ (x : M) = 0
          exact (Submodule.Quotient.mk_eq_zero A).mpr hx)
      invFun := fun y ↦ (A.comap B.subtype).mkQ (Classical.choose y.2)
      left_inv := fun q ↦ by
        rcases (A.comap B.subtype).mkQ_surjective q with ⟨x, rfl⟩
        have hmem : (⟨A.mkQ (x : M), x, rfl⟩ :
            LinearMap.range (A.mkQ.comp B.subtype)).1 ∈
              LinearMap.range (A.mkQ.comp B.subtype) := ⟨x, rfl⟩
        have hx := Classical.choose_spec hmem
        have hsub : (Classical.choose hmem - x : M) ∈ A :=
          (Submodule.Quotient.eq A).mp hx
        exact (Submodule.Quotient.eq (A.comap B.subtype)).mpr hsub
      right_inv := fun ⟨y, hy⟩ ↦ by
        apply Subtype.ext
        exact Classical.choose_spec hy }
  rw [heq, ← LinearEquiv.finrank_eq h2] at hrank_add
  exact hrank_add.symm

end Helpers

/-! ### Cotrajectories and Local Entropy -/

section Cotrajectory

variable {K : Type v} {V : Type u} [Field K] [AddCommGroup V] [Module K V] [TopologicalSpace V]

/-- The $n$-cotrajectory $C_n^K(\phi, U) = \bigcap_{j=0}^{n-1} \phi^{-j}(U)$ of a continuous
`K`-linear endomorphism `φ : V →L[K] V` inside a `K`-submodule `U ≤ V`. For `n = 0`,
`cotrajectory φ U 0 = ⊤`. -/
def cotrajectory (φ : V →L[K] V) (U : Submodule K V) : ℕ → Submodule K V
  | 0 => ⊤
  | n + 1 => U.comap (φ ^ n : V →L[K] V).toLinearMap ⊓ cotrajectory φ U n

@[simp]
theorem cotrajectory_zero (φ : V →L[K] V) (U : Submodule K V) :
    cotrajectory φ U 0 = ⊤ := rfl

@[simp]
theorem cotrajectory_one (φ : V →L[K] V) (U : Submodule K V) :
    cotrajectory φ U 1 = U := by
  ext v
  simp [cotrajectory, pow_zero]

theorem mem_cotrajectory {φ : V →L[K] V} {U : Submodule K V} {n : ℕ} {v : V} :
    v ∈ cotrajectory φ U n ↔ ∀ j < n, (φ ^ j) v ∈ U := by
  induction n with
  | zero => simp [cotrajectory]
  | succ n ih =>
      simp only [cotrajectory, Submodule.mem_inf, Submodule.mem_comap,
        ContinuousLinearMap.coe_coe]
      rw [ih]
      constructor
      · rintro ⟨hn, hlt⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        · exact hlt j h
        · exact hn
      · intro h
        exact ⟨h n (Nat.lt_succ_self n), fun j hj ↦ h j (Nat.lt_succ_of_lt hj)⟩

theorem cotrajectory_succ_eq_inf_comap (φ : V →L[K] V) (U : Submodule K V) (n : ℕ) :
    cotrajectory φ U (n + 1) = U ⊓ (cotrajectory φ U n).comap (φ : V →ₗ[K] V) := by
  ext v
  simp only [mem_cotrajectory, Submodule.mem_inf, Submodule.mem_comap]
  constructor
  · intro h
    refine ⟨by simpa using h 0 (Nat.succ_pos n), fun j hj ↦ ?_⟩
    change (φ ^ j) (φ v) ∈ U
    have hpow : (φ ^ j) (φ v) = (φ ^ (j + 1)) v := by
      change (φ ^ j * φ) v = (φ ^ (j + 1)) v
      rw [← pow_succ]
    rw [hpow]
    exact h (j + 1) (Nat.succ_lt_succ hj)
  · rintro ⟨hv, hφv⟩ j hj
    cases j with
    | zero => simpa using hv
    | succ j =>
        have hpow : (φ ^ (j + 1)) v = (φ ^ j) (φ v) := by
          rw [pow_succ]
          rfl
        rw [hpow]
        exact hφv j (Nat.lt_of_succ_lt_succ hj)

theorem cotrajectory_le_self (φ : V →L[K] V) (U : Submodule K V) {n : ℕ} (hn : 1 ≤ n) :
    cotrajectory φ U n ≤ U := by
  intro v hv
  simpa using mem_cotrajectory.mp hv 0 hn

theorem cotrajectory_antitone (φ : V →L[K] V) (U : Submodule K V) :
    Antitone (cotrajectory φ U) := by
  intro m n hmn v hv
  exact mem_cotrajectory.mpr fun j hj ↦ mem_cotrajectory.mp hv j (lt_of_lt_of_le hj hmn)

theorem cotrajectory_add_one (φ : V →L[K] V) (U : Submodule K V) (m n : ℕ) :
    cotrajectory φ U (m + n + 1) =
      cotrajectory φ U (m + 1) ⊓
        (cotrajectory φ U (n + 1)).comap (φ ^ m : V →L[K] V).toLinearMap := by
  ext v
  simp only [mem_cotrajectory, Submodule.mem_inf, Submodule.mem_comap,
    ContinuousLinearMap.coe_coe]
  constructor
  · intro h
    refine ⟨fun j hj ↦ h j (by omega), fun j hj ↦ ?_⟩
    have hsum : (φ ^ j) ((φ ^ m) v) = (φ ^ (m + j)) v := by
      change (φ ^ j * φ ^ m) v = (φ ^ (m + j)) v
      rw [← pow_add, add_comm]
    rw [hsum]
    exact h (m + j) (by omega)
  · rintro ⟨hm, hn⟩ k hk
    rcases le_or_gt k m with hle | hgt
    · exact hm k (by omega)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_lt hgt)
      have hsum : (φ ^ (j + m)) v = (φ ^ j) ((φ ^ m) v) := by
        change (φ ^ (j + m)) v = (φ ^ j * φ ^ m) v
        rw [← pow_add]
      rw [hsum]
      exact hn j (by omega)

theorem cotrajectory_iterate (φ : V →L[K] V) (U : Submodule K V) (k n : ℕ) :
    cotrajectory (φ ^ k) (cotrajectory φ U k) n = cotrajectory φ U (k * n) := by
  induction n with
  | zero => simp [cotrajectory]
  | succ n ih =>
      ext v
      simp only [cotrajectory, Submodule.mem_inf, Submodule.mem_comap,
        ContinuousLinearMap.coe_coe]
      rw [ih]
      simp only [mem_cotrajectory]
      rw [Nat.mul_succ]
      constructor
      · rintro ⟨hk, hkn⟩ j hj
        rcases lt_or_ge j (k * n) with h1 | h2
        · exact hkn j h1
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h2
          have hr : r < k := Nat.lt_of_add_lt_add_right (by omega : r + k * n < k + k * n)
          have hpow : (φ ^ (r + k * n)) v = (φ ^ r) (((φ ^ k) ^ n) v) := by
            change (φ ^ (r + k * n)) v = (φ ^ r * (φ ^ k) ^ n) v
            rw [← pow_mul, ← pow_add]
          rw [hpow]
          exact hk r hr
      · intro h
        refine ⟨fun r hr ↦ ?_, fun j hj ↦ h j (lt_of_lt_of_le hj (Nat.le_add_right _ _))⟩
        have hpow : (φ ^ r) (((φ ^ k) ^ n) v) = (φ ^ (r + k * n)) v := by
          change (φ ^ r * (φ ^ k) ^ n) v = (φ ^ (r + k * n)) v
          rw [← pow_mul, ← pow_add]
        rw [hpow]
        exact h (r + k * n) (by omega)

theorem cotrajectory_isOpen (φ : V →L[K] V) {U : Submodule K V} (hU : IsOpen (U : Set V))
    (n : ℕ) : IsOpen (cotrajectory φ U n : Set V) := by
  induction n with
  | zero => simp [cotrajectory]
  | succ n ih =>
      have heq : (cotrajectory φ U (n + 1) : Set V) =
          ((φ ^ n) ⁻¹' (U : Set V)) ∩ (cotrajectory φ U n : Set V) := by
        ext v
        simp only [SetLike.mem_coe, cotrajectory, Submodule.mem_inf, Submodule.mem_comap,
          ContinuousLinearMap.coe_coe, Set.mem_inter_iff, Set.mem_preimage]
      rw [heq]
      exact (hU.preimage (φ ^ n).continuous).inter ih

theorem cotrajectory_isLinearlyCompact [T2Space V] [IsTopologicalAddGroup V] [IsLinearTopology K V]
    (φ : V →L[K] V) {U : Submodule K V} (hU_lc : IsLinearlyCompact K U)
    {n : ℕ} (hn : 1 ≤ n) :
    IsLinearlyCompact K (cotrajectory φ U n) := by
  have hU_cl : IsClosed (U : Set V) := IsLinearlyCompact.isClosed_submodule hU_lc
  have hcl_n : IsClosed (cotrajectory φ U n : Set V) := by
    have heq : (cotrajectory φ U n : Set V) =
        ⋂ j ∈ Finset.range n, (φ ^ j) ⁻¹' (U : Set V) := by
      ext v
      simp [mem_cotrajectory]
    rw [heq]
    exact isClosed_biInter fun j _ ↦ hU_cl.preimage (φ ^ j).continuous
  let C_in_U : Submodule K U := (cotrajectory φ U n).comap U.subtype
  have hCU_cl : IsClosed (C_in_U : Set U) := hcl_n.preimage continuous_subtype_val
  have hCU_lc : IsLinearlyCompact K C_in_U := IsLinearlyCompact.submodule_of_isClosed hCU_cl
  have hle : cotrajectory φ U n ≤ U := cotrajectory_le_self φ U hn
  let e : C_in_U ≃L[K] cotrajectory φ U n :=
    { toLinearEquiv :=
        { toFun := fun p ↦ ⟨p.1.1, p.2⟩
          invFun := fun p ↦ ⟨⟨p.1, hle p.2⟩, p.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact IsLinearlyCompact.of_continuousLinearEquiv e

theorem finiteDimensional_quotient_cotrajectory (φ : V →L[K] V) {U : Submodule K V}
    (hU_open : IsOpen (U : Set V)) (hU_lc : IsLinearlyCompact K U) (n : ℕ) :
    FiniteDimensional K (U ⧸ (cotrajectory φ U n).comap U.subtype) := by
  have hopen : IsOpen ((cotrajectory φ U n).comap U.subtype : Set U) :=
    (cotrajectory_isOpen φ hU_open n).preimage continuous_subtype_val
  exact IsLinearlyCompact.finiteDimensional_quotient_of_isOpen hopen

/-- The codimension sequence $u_n = \dim_K(U / C_n^K(\phi, U))$ as a natural number. -/
noncomputable def cotrajectoryCodim (φ : V →L[K] V) (U : Submodule K V) (n : ℕ) : ℕ :=
  Module.finrank K (U ⧸ (cotrajectory φ U n).comap U.subtype)

theorem cotrajectoryCodim_apply (φ : V →L[K] V) (U : Submodule K V) (n : ℕ) :
    cotrajectoryCodim φ U n = Module.finrank K (U ⧸ (cotrajectory φ U n).comap U.subtype) := rfl

@[simp]
theorem cotrajectoryCodim_zero (φ : V →L[K] V) (U : Submodule K V) :
    cotrajectoryCodim φ U 0 = 0 := by
  simp only [cotrajectoryCodim, cotrajectory_zero, Submodule.comap_top]
  exact finrank_quotient_top_zero U

@[simp]
theorem cotrajectoryCodim_one (φ : V →L[K] V) (U : Submodule K V) :
    cotrajectoryCodim φ U 1 = 0 := by
  have htop : (cotrajectory φ U 1).comap U.subtype = ⊤ := by
    rw [cotrajectory_one, Submodule.comap_subtype_eq_top]
  rw [cotrajectoryCodim, htop]
  exact finrank_quotient_top_zero U

theorem cotrajectoryCodim_monotone (φ : V →L[K] V) {U : Submodule K V}
    (hU_open : IsOpen (U : Set V)) (hU_lc : IsLinearlyCompact K U) :
    Monotone (cotrajectoryCodim φ U) := by
  intro m n hmn
  let _ := finiteDimensional_quotient_cotrajectory φ hU_open hU_lc n
  have hle : (cotrajectory φ U n).comap U.subtype ≤ (cotrajectory φ U m).comap U.subtype :=
    Submodule.comap_mono (cotrajectory_antitone φ U hmn)
  exact finrank_le_of_surjective' (Submodule.factor hle) (Submodule.factor_surjective hle)

theorem cotrajectoryCodim_add_one_subadditive (φ : V →L[K] V) {U : Submodule K V}
    (hU_open : IsOpen (U : Set V)) (hU_lc : IsLinearlyCompact K U) :
    Subadditive (fun n ↦ (cotrajectoryCodim φ U (n + 1) : ℝ)) := by
  intro m n
  let Cm1 : Submodule K U := (cotrajectory φ U (m + 1)).comap U.subtype
  let Cmn1 : Submodule K U := (cotrajectory φ U (m + n + 1)).comap U.subtype
  let Cn1 : Submodule K U := (cotrajectory φ U (n + 1)).comap U.subtype
  have hle_sub : Cmn1 ≤ Cm1 :=
    Submodule.comap_mono (cotrajectory_antitone φ U (by omega))
  let _ : FiniteDimensional K (U ⧸ Cmn1) :=
    finiteDimensional_quotient_cotrajectory φ hU_open hU_lc (m + n + 1)
  let _ : FiniteDimensional K (U ⧸ Cn1) :=
    finiteDimensional_quotient_cotrajectory φ hU_open hU_lc (n + 1)
  let f : Cm1 →ₗ[K] (U ⧸ Cn1) :=
    { toFun := fun p ↦
        have hφu : (φ ^ m) p.1.1 ∈ U := mem_cotrajectory.mp p.2 m (Nat.lt_succ_self m)
        Cn1.mkQ ⟨(φ ^ m) p.1.1, hφu⟩
      map_add' := fun p₁ p₂ ↦ by
        change Cn1.mkQ ⟨(φ ^ m) (p₁ + p₂).1.1, _⟩ =
          Cn1.mkQ ⟨(φ ^ m) p₁.1.1, _⟩ + Cn1.mkQ ⟨(φ ^ m) p₂.1.1, _⟩
        rw [← map_add]
        congr 1
        apply Subtype.ext
        exact map_add (φ ^ m) p₁.1.1 p₂.1.1
      map_smul' := fun c p ↦ by
        change Cn1.mkQ ⟨(φ ^ m) (c • p).1.1, _⟩ = c • Cn1.mkQ ⟨(φ ^ m) p.1.1, _⟩
        rw [← map_smul]
        congr 1
        apply Subtype.ext
        exact map_smul (φ ^ m) c p.1.1 }
  have hker_eq : LinearMap.ker f = Cmn1.comap Cm1.subtype := by
    ext ⟨⟨u, hu⟩, hum⟩
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
    have h0 : f ⟨⟨u, hu⟩, hum⟩ = Cn1.mkQ ⟨(φ ^ m) u,
        mem_cotrajectory.mp hum m (Nat.lt_succ_self m)⟩ := rfl
    rw [h0]
    have hmem_iff : Cn1.mkQ ⟨(φ ^ m) u, mem_cotrajectory.mp hum m (Nat.lt_succ_self m)⟩ = 0 ↔
        ⟨(φ ^ m) u, mem_cotrajectory.mp hum m (Nat.lt_succ_self m)⟩ ∈ Cn1 :=
      Submodule.Quotient.mk_eq_zero Cn1
    rw [hmem_iff]
    change (φ ^ m) u ∈ cotrajectory φ U (n + 1) ↔ u ∈ cotrajectory φ U (m + n + 1)
    rw [cotrajectory_add_one]
    simp only [Submodule.mem_inf, Submodule.mem_comap, ContinuousLinearMap.coe_coe]
    exact ⟨fun h ↦ ⟨hum, h⟩, fun ⟨_, h⟩ ↦ h⟩
  have hdim_ker : Module.finrank K (Cm1 ⧸ Cmn1.comap Cm1.subtype) ≤ Module.finrank K (U ⧸ Cn1) := by
    rw [← hker_eq]
    have hinj : Function.Injective ((LinearMap.ker f).liftQ f (fun _ hx ↦ hx)) :=
      LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have htower := finrank_quotient_tower Cmn1 Cm1 hle_sub
  change ((cotrajectoryCodim φ U (m + n + 1) : ℕ) : ℝ) ≤
    ((cotrajectoryCodim φ U (m + 1) : ℕ) : ℝ) + ((cotrajectoryCodim φ U (n + 1) : ℕ) : ℝ)
  exact_mod_cast htower.trans_le (Nat.add_le_add_left hdim_ker _)

/-- The local topological entropy $H_K^*(\phi, U) = \lim_{n \to \infty} \frac{1}{n}
\dim_K(U / C_n^K(\phi, U))$ for a continuous `K`-linear endomorphism `φ` and an open linearly
compact subspace `U ≤ V`. -/
noncomputable def localEntropy (φ : V →L[K] V) (U : OpenLCSubspace K V) : ℝ≥0 :=
  ⟨sInf ((fun n : ℕ ↦ (cotrajectoryCodim φ U.1 (n + 1) : ℝ) / (n : ℝ)) ''
      Set.Ici (1 : ℕ)), by
    refine Real.sInf_nonneg ?_
    rintro _ ⟨n, _, rfl⟩
    positivity⟩

theorem localEntropy_nonneg (φ : V →L[K] V) (U : OpenLCSubspace K V) :
    0 ≤ (localEntropy φ U : ℝ) :=
  (localEntropy φ U).2

theorem tendsto_localEntropy_shift (φ : V →L[K] V) (U : OpenLCSubspace K V) :
    Tendsto (fun n : ℕ ↦ (cotrajectoryCodim φ U.1 (n + 1) : ℝ) / n) atTop
      (𝓝 (localEntropy φ U : ℝ)) := by
  have hsub := cotrajectoryCodim_add_one_subadditive φ U.2.1 U.2.2
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ (cotrajectoryCodim φ U.1 (n + 1) : ℝ) / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    positivity
  have ht := hsub.tendsto_lim hbdd
  have heq : hsub.lim = (localEntropy φ U : ℝ) := by
    rw [Subadditive.lim]
    rfl
  exact heq ▸ ht

/-- Fekete convergence of the local entropy sequence `n ↦ dim_K(U / C_n^K(φ, U)) / n` to
`localEntropy φ U` (`Section 2.3`). -/
theorem tendsto_localEntropy (φ : V →L[K] V) (U : OpenLCSubspace K V) :
    Tendsto (fun n : ℕ ↦ (cotrajectoryCodim φ U.1 n : ℝ) / n) atTop
      (𝓝 (localEntropy φ U : ℝ)) := by
  have hshift := tendsto_localEntropy_shift φ U
  have hrat : Tendsto (fun n : ℕ ↦ ((n : ℝ) / (n + 1 : ℕ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_inv_atTop_nhds_zero_nat
    rw [add_zero] at h1
    have h2 : Tendsto (fun n : ℕ ↦ ((1 : ℝ) + (n : ℝ)⁻¹)⁻¹) atTop (𝓝 1) := by
      simpa using h1.inv₀ (by norm_num)
    refine h2.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    push_cast
    field_simp
  have hmul : Tendsto (fun n : ℕ ↦
      ((cotrajectoryCodim φ U.1 (n + 1) : ℝ) / n) * ((n : ℝ) / (n + 1 : ℕ)))
      atTop (𝓝 ((localEntropy φ U : ℝ) * 1)) :=
    hshift.mul hrat
  rw [mul_one] at hmul
  have hsucc : Tendsto (fun n : ℕ ↦ (cotrajectoryCodim φ U.1 (n + 1) : ℝ) / (n + 1 : ℕ))
      atTop (𝓝 (localEntropy φ U : ℝ)) := by
    refine hmul.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [div_mul_div_cancel₀ hn']
  exact (tendsto_add_atTop_iff_nat 1).mp hsucc

theorem localEntropy_eq_of_tendsto (φ : V →L[K] V) (U : OpenLCSubspace K V) {r : ℝ}
    (hr : Tendsto (fun n : ℕ ↦ (cotrajectoryCodim φ U.1 n : ℝ) / n) atTop (𝓝 r)) :
    (localEntropy φ U : ℝ) = r :=
  tendsto_nhds_unique (tendsto_localEntropy φ U) hr

theorem localEntropy_le_of_le (φ : V →L[K] V) {U W : OpenLCSubspace K V} (hUW : U.1 ≤ W.1) :
    localEntropy φ W ≤ localEntropy φ U := by
  have hUW_open : IsOpen (U.1.comap W.1.subtype : Set W.1) :=
    U.2.1.preimage continuous_subtype_val
  let _ : FiniteDimensional K (W.1 ⧸ U.1.comap W.1.subtype) :=
    @IsLinearlyCompact.finiteDimensional_quotient_of_isOpen K W.1 _ _ _ _ W.2.2 _ hUW_open
  let d : ℕ := Module.finrank K (W.1 ⧸ U.1.comap W.1.subtype)
  have hle_n : ∀ {n : ℕ}, 1 ≤ n →
      cotrajectoryCodim φ W.1 n ≤ d + cotrajectoryCodim φ U.1 n := by
    intro n hn
    let CW_in_W : Submodule K W.1 := (cotrajectory φ W.1 n).comap W.1.subtype
    let CU_in_W : Submodule K W.1 := (cotrajectory φ U.1 n).comap W.1.subtype
    let U_in_W : Submodule K W.1 := U.1.comap W.1.subtype
    have hCU_le_CW : CU_in_W ≤ CW_in_W := by
      intro ⟨w, _⟩ hmem
      exact mem_cotrajectory.mpr fun j hj ↦ hUW (mem_cotrajectory.mp hmem j hj)
    have hCU_le_U : CU_in_W ≤ U_in_W := by
      intro ⟨w, _⟩ hmem
      exact cotrajectory_le_self φ U.1 hn hmem
    let _ : FiniteDimensional K (W.1 ⧸ CW_in_W) :=
      finiteDimensional_quotient_cotrajectory φ W.2.1 W.2.2 n
    have hCU_open_W : IsOpen (CU_in_W : Set W.1) :=
      (cotrajectory_isOpen φ U.2.1 n).preimage continuous_subtype_val
    let _ : FiniteDimensional K (W.1 ⧸ CU_in_W) :=
      @IsLinearlyCompact.finiteDimensional_quotient_of_isOpen K W.1 _ _ _ _ W.2.2 _ hCU_open_W
    have h1 : Module.finrank K (W.1 ⧸ CW_in_W) ≤ Module.finrank K (W.1 ⧸ CU_in_W) :=
      finrank_le_of_surjective' (Submodule.factor hCU_le_CW) (Submodule.factor_surjective hCU_le_CW)
    have htower := finrank_quotient_tower CU_in_W U_in_W hCU_le_U
    let iso : U_in_W ≃ₗ[K] U.1 :=
      { toFun := fun p ↦ ⟨p.1.1, p.2⟩
        invFun := fun p ↦ ⟨⟨p.1, hUW p.2⟩, p.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have heq_map : (CU_in_W.comap U_in_W.subtype).map (iso : U_in_W →ₗ[K] U.1) =
        (cotrajectory φ U.1 n).comap U.1.subtype := by
      ext ⟨x, hx⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, iso]
      exact ⟨fun ⟨⟨⟨y, _⟩, _⟩, hy, hyx⟩ ↦ by
        have h : y = x := congrArg Subtype.val hyx
        rwa [← h],
        fun hx_cot ↦ ⟨⟨⟨x, hUW hx⟩, hx⟩, hx_cot, rfl⟩⟩
    have e_sub : (U_in_W ⧸ CU_in_W.comap U_in_W.subtype) ≃ₗ[K]
        (U.1 ⧸ (cotrajectory φ U.1 n).comap U.1.subtype) :=
      Submodule.Quotient.equiv _ _ iso heq_map
    rw [LinearEquiv.finrank_eq e_sub] at htower
    have h2 : Module.finrank K (W.1 ⧸ CU_in_W) = d + cotrajectoryCodim φ U.1 n := htower
    change Module.finrank K (W.1 ⧸ CW_in_W) ≤ d + cotrajectoryCodim φ U.1 n
    omega
  have hrhs : Tendsto (fun n : ℕ ↦ (d : ℝ) / n + (cotrajectoryCodim φ U.1 n : ℝ) / n)
      atTop (𝓝 (0 + (localEntropy φ U : ℝ))) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add (tendsto_localEntropy φ U)
  rw [zero_add] at hrhs
  have hle_real : (localEntropy φ W : ℝ) ≤ (localEntropy φ U : ℝ) := by
    refine le_of_tendsto_of_tendsto (tendsto_localEntropy φ W) hrhs ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hle' : ((cotrajectoryCodim φ W.1 n : ℝ)) ≤ (d : ℝ) + (cotrajectoryCodim φ U.1 n : ℝ) := by
      exact_mod_cast hle_n hn
    rw [← add_div]
    exact div_le_div_of_nonneg_right hle' (Nat.cast_nonneg n)
  exact NNReal.coe_le_coe.mp hle_real

/-- The topological entropy $\mathrm{ent}_K^*(V, \phi) = \sup_{U \in \mathcal{B}(V)}
H_K^*(\phi, U) \in [0, \infty]$ of a continuous `K`-linear endomorphism `φ : V →L[K] V` on a
topological `K`-space `V` (`eq:top`). -/
noncomputable def topEntropy (φ : V →L[K] V) : ℝ≥0∞ :=
  ⨆ U : OpenLCSubspace K V, (localEntropy φ U : ℝ≥0∞)

theorem localEntropy_le_topEntropy (φ : V →L[K] V) (U : OpenLCSubspace K V) :
    (localEntropy φ U : ℝ≥0∞) ≤ topEntropy φ :=
  le_iSup (fun U : OpenLCSubspace K V ↦ (localEntropy φ U : ℝ≥0∞)) U

end Cotrajectory

/-! ### Properties `(eP1)`–`(eP5)` of Topological Entropy -/

section EntropyProperties

variable {K : Type v} [Field K]

/-- `(eP5)` Change of local basis: for any local basis `B` at `0` consisting of open linearly
compact `K`-subspaces of `V`, `topEntropy φ = ⨆ U ∈ B, (localEntropy φ U : ℝ≥0∞)`. -/
theorem topEntropy_eq_iSup_basis {V : Type u} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    (φ : V →L[K] V)
    {B : Set (OpenLCSubspace K V)}
    (hB : (𝓝 (0 : V)).HasBasis (fun U : OpenLCSubspace K V ↦ U ∈ B) (fun U ↦ (U.1 : Set V))) :
    topEntropy φ = ⨆ (U : OpenLCSubspace K V) (_ : U ∈ B), (localEntropy φ U : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun U ↦ ?_
    rcases hB.mem_iff.mp (U.2.1.mem_nhds U.1.zero_mem) with ⟨W, hWB, hWU⟩
    have hle : (localEntropy φ U : ℝ≥0∞) ≤ (localEntropy φ W : ℝ≥0∞) :=
      ENNReal.coe_le_coe.mpr (localEntropy_le_of_le φ hWU)
    exact hle.trans (le_iSup₂ (f := fun (U : OpenLCSubspace K V) (_ : U ∈ B) ↦
      (localEntropy φ U : ℝ≥0∞)) W hWB)
  · exact iSup₂_le fun U _ ↦ localEntropy_le_topEntropy φ U

/-- `(eP1)` Invariance under conjugation: for any topological `K`-linear isomorphism
`e : V ≃L[K] W` between locally linearly compact `K`-spaces,
`topEntropy (e ∘L φ ∘L e⁻¹) = topEntropy φ`. -/
theorem topEntropy_congr {V : Type u} {W : Type w} [AddCommGroup V] [Module K V]
    [TopologicalSpace V] [hV : IsLocallyLinearlyCompact K V] [AddCommGroup W] [Module K W]
    [TopologicalSpace W] [hW : IsLocallyLinearlyCompact K W] (e : V ≃L[K] W) (φ : V →L[K] V) :
    topEntropy ((e.toContinuousLinearMap.comp φ).comp e.symm.toContinuousLinearMap) =
      topEntropy φ := by
  let _ : T2Space V := hV.t2Space
  let _ : IsLinearTopology K V := hV.isLinearTopology
  let _ : T2Space W := hW.t2Space
  let _ : IsLinearTopology K W := hW.isLinearTopology
  let ψ : W →L[K] W := (e.toContinuousLinearMap.comp φ).comp e.symm.toContinuousLinearMap
  let mapSub : OpenLCSubspace K V → OpenLCSubspace K W := fun U ↦
    ⟨U.1.map (e.toLinearEquiv : V →ₗ[K] W),
     by
       have heq : (U.1.map (e.toLinearEquiv : V →ₗ[K] W) : Set W) = e.symm ⁻¹' (U.1 : Set V) := by
         ext w
         simp only [Submodule.mem_map, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
           Set.mem_preimage, SetLike.mem_coe]
         exact ⟨fun ⟨v, hv, hvw⟩ ↦ by rw [← hvw]; simpa using hv,
           fun hw ↦ ⟨e.symm w, hw, e.apply_symm_apply w⟩⟩
       rw [heq]
       exact U.2.1.preimage e.symm.continuous,
     by
       let eU : U.1 ≃L[K] (U.1.map (e.toLinearEquiv : V →ₗ[K] W)) :=
         { toLinearEquiv :=
             { toFun := fun p ↦ ⟨e p.1, Submodule.mem_map_of_mem p.2⟩
               invFun := fun p ↦ ⟨e.symm p.1, by
                 rcases Submodule.mem_map.mp p.2 with ⟨v, hv, hvw⟩
                 rw [← hvw]; simpa using hv⟩
               map_add' := fun _ _ ↦ by apply Subtype.ext; simp
               map_smul' := fun _ _ ↦ by apply Subtype.ext; simp
               left_inv := fun ⟨_, _⟩ ↦ by apply Subtype.ext; simp
               right_inv := fun ⟨_, _⟩ ↦ by apply Subtype.ext; simp }
           continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
           continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk
             fun p ↦ by
               rcases Submodule.mem_map.mp p.2 with ⟨v, hv, hvw⟩
               change e.symm p.1 ∈ U.1
               rw [← hvw]
               simpa using hv }
       exact @IsLinearlyCompact.of_continuousLinearEquiv K U.1 _ _ _ _
         (U.1.map (e.toLinearEquiv : V →ₗ[K] W)) _ _ _ U.2.2 eU⟩
  have hcodim : ∀ (U : OpenLCSubspace K V) (n : ℕ),
      cotrajectoryCodim ψ (mapSub U).1 n = cotrajectoryCodim φ U.1 n := by
    intro U n
    have hpow_all : ∀ (j : ℕ) (v : V), (ψ ^ j) (e v) = e ((φ ^ j) v) := by
      intro j v
      induction j with
      | zero => simp
      | succ j ih =>
          calc (ψ ^ (j + 1)) (e v) = ψ ((ψ ^ j) (e v)) := by rw [pow_succ']; rfl
            _ = ψ (e ((φ ^ j) v)) := by rw [ih]
            _ = e (φ ((φ ^ j) v)) := by simp [ψ]
            _ = e ((φ ^ (j + 1)) v) := by rw [pow_succ']; rfl
    have heq_cot : ∀ v : V, e v ∈ cotrajectory ψ (mapSub U).1 n ↔ v ∈ cotrajectory φ U.1 n := by
      intro v
      simp only [mem_cotrajectory]
      refine forall₂_congr fun j _ ↦ ?_
      rw [hpow_all j v]
      simp [mapSub]
    let eU : U.1 ≃ₗ[K] (mapSub U).1 :=
      { toFun := fun p ↦ ⟨e p.1, Submodule.mem_map_of_mem p.2⟩
        invFun := fun p ↦ ⟨e.symm p.1, by
          rcases Submodule.mem_map.mp p.2 with ⟨v, hv, hvw⟩
          rw [← hvw]; simpa using hv⟩
        map_add' := fun _ _ ↦ by apply Subtype.ext; simp
        map_smul' := fun _ _ ↦ by apply Subtype.ext; simp
        left_inv := fun ⟨_, _⟩ ↦ by apply Subtype.ext; simp
        right_inv := fun ⟨_, _⟩ ↦ by apply Subtype.ext; simp }
    have heq_map : ((cotrajectory φ U.1 n).comap U.1.subtype).map (eU : U.1 →ₗ[K] (mapSub U).1) =
        (cotrajectory ψ (mapSub U).1 n).comap (mapSub U).1.subtype := by
      ext ⟨w, hw⟩
      rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_coe,
        Submodule.coe_subtype, eU]
      constructor
      · rintro ⟨⟨v', hv'⟩, hcot, hvv'⟩
        have hv_eq : v' = v := e.injective (congrArg Subtype.val hvv')
        change v' ∈ cotrajectory φ U.1 n at hcot
        rw [hv_eq] at hcot
        exact (heq_cot v).mpr hcot
      · intro hcot
        exact ⟨⟨v, hv⟩, (heq_cot v).mp hcot, rfl⟩
    exact (LinearEquiv.finrank_eq (Submodule.Quotient.equiv _ _ eU heq_map)).symm
  have hloc : ∀ U : OpenLCSubspace K V, localEntropy ψ (mapSub U) = localEntropy φ U := by
    intro U
    ext
    exact localEntropy_eq_of_tendsto ψ (mapSub U)
      ((tendsto_localEntropy φ U).congr fun n ↦ by simp [hcodim U n])
  refine le_antisymm ?_ ?_
  · refine iSup_le fun W_sub ↦ ?_
    let U : OpenLCSubspace K V :=
      ⟨W_sub.1.comap (e.toLinearEquiv : V →ₗ[K] W),
       W_sub.2.1.preimage e.continuous,
       by
         let eU : (W_sub.1.comap (e.toLinearEquiv : V →ₗ[K] W)) ≃L[K] W_sub.1 :=
           { toLinearEquiv :=
               { toFun := fun p ↦ ⟨e p.1, p.2⟩
                 invFun := fun p ↦ ⟨e.symm p.1, by simp [p.2]⟩
                 map_add' := fun _ _ ↦ by apply Subtype.ext; simp
                 map_smul' := fun _ _ ↦ by apply Subtype.ext; simp
                 left_inv := fun ⟨_, _⟩ ↦ by apply Subtype.ext; simp
                 right_inv := fun ⟨_, _⟩ ↦ by apply Subtype.ext; simp }
             continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
             continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk
               fun p ↦ by
                 change e (e.symm p.1) ∈ W_sub.1
                 simp [p.2] }
         exact @IsLinearlyCompact.of_continuousLinearEquiv K _ _ _ _ _ _ _ _ _ W_sub.2.2 eU.symm⟩
    have hmapU : (mapSub U).1 = W_sub.1 := by
      ext w
      simp [mapSub, U]
    have hle : localEntropy ψ W_sub ≤ localEntropy ψ (mapSub U) :=
      localEntropy_le_of_le ψ hmapU.le
    rw [hloc U] at hle
    exact (ENNReal.coe_le_coe.mpr hle).trans (localEntropy_le_topEntropy φ U)
  · refine iSup_le fun U ↦ ?_
    have hle : (localEntropy φ U : ℝ≥0∞) ≤ topEntropy ψ := by
      rw [← hloc U]
      exact localEntropy_le_topEntropy ψ (mapSub U)
    exact hle

/-- Helper: for a closed `φ`-invariant `K`-subspace `W ≤ V`, `W` is locally linearly compact. -/
theorem isLocallyLinearlyCompact_submodule_of_isClosed {V : Type u} [AddCommGroup V] [Module K V]
    [TopologicalSpace V] [hV : IsLocallyLinearlyCompact K V] {W : Submodule K V}
    (hW_cl : IsClosed (W : Set V)) : IsLocallyLinearlyCompact K W := by
  let _ : T2Space V := hV.t2Space
  let _ : IsLinearTopology K V := hV.isLinearTopology
  obtain ⟨U₀⟩ := (inferInstance : Nonempty (OpenLCSubspace K V))
  refine isLocallyLinearlyCompact_iff_exists_open_isLinearlyCompact.mpr ?_
  refine ⟨U₀.1.comap W.subtype, U₀.2.1.preimage continuous_subtype_val, ?_⟩
  let e : (U₀.1.comap W.subtype) ≃L[K] (W.comap U₀.1.subtype) :=
    { toLinearEquiv :=
        { toFun := fun p ↦ ⟨⟨p.1.1, p.2⟩, p.1.2⟩
          invFun := fun p ↦ ⟨⟨p.1.1, p.2⟩, p.1.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  have hcl_in_U₀ : IsClosed ((W.comap U₀.1.subtype : Submodule K U₀.1) : Set U₀.1) :=
    hW_cl.preimage continuous_subtype_val
  have hlc_in_U₀ : IsLinearlyCompact K (W.comap U₀.1.subtype) :=
    @IsLinearlyCompact.submodule_of_isClosed K U₀.1 _ _ _ _ U₀.2.2 _ hcl_in_U₀
  exact @IsLinearlyCompact.of_continuousLinearEquiv K _ _ _ _ _ _ _ _ _ hlc_in_U₀ e.symm

/-- Helper: for a closed `K`-subspace `W ≤ V` of a locally linearly compact `K`-space `V`,
the quotient `V ⧸ W` is locally linearly compact. -/
theorem isLocallyLinearlyCompact_quotient_of_isClosed {V : Type u} [AddCommGroup V] [Module K V]
    [TopologicalSpace V] [hV : IsLocallyLinearlyCompact K V] {W : Submodule K V}
    (hW_cl : IsClosed (W : Set V)) : IsLocallyLinearlyCompact K (V ⧸ W) := by
  let _ : T2Space V := hV.t2Space
  let _ : IsLinearTopology K V := hV.isLinearTopology
  have hT2Q : T2Space (V ⧸ W) := by
    have : IsClosed (W : Set V) := hW_cl
    infer_instance
  obtain ⟨U₀⟩ := (inferInstance : Nonempty (OpenLCSubspace K V))
  refine isLocallyLinearlyCompact_iff_exists_open_isLinearlyCompact.mpr ?_
  let Q₀ : Submodule K (V ⧸ W) := U₀.1.map W.mkQ
  have hQ₀_open : IsOpen (Q₀ : Set (V ⧸ W)) :=
    W.isOpenQuotientMap_mkQ.isOpenMap _ U₀.2.1
  have hQ₀_lc : IsLinearlyCompact K Q₀ := by
    have hlinQ : IsLinearTopology K (V ⧸ W) := isLinearTopology_quotient W
    let f : U₀.1 →L[K] (V ⧸ W) := W.mkQL.comp U₀.1.subtypeL
    have hrange_lc : IsLinearlyCompact K (LinearMap.range (f : U₀.1 →ₗ[K] (V ⧸ W))) :=
      @IsLinearlyCompact.range_continuousLinearMap K U₀.1 _ _ _ _ (V ⧸ W) _ _ _
        hT2Q inferInstance hlinQ U₀.2.2 f
    have heq : LinearMap.range (f : U₀.1 →ₗ[K] (V ⧸ W)) = Q₀ := by
      ext q; simp [f, Q₀]
    have e : LinearMap.range (f : U₀.1 →ₗ[K] (V ⧸ W)) ≃L[K] Q₀ :=
      { toLinearEquiv := LinearEquiv.ofEq _ _ heq
        continuous_toFun := continuous_subtype_val.subtype_mk _
        continuous_invFun := continuous_subtype_val.subtype_mk _ }
    exact @IsLinearlyCompact.of_continuousLinearEquiv K _ _ _ _ _ _ _ _ _ hrange_lc e
  exact ⟨Q₀, hQ₀_open, hQ₀_lc⟩

/-- `(eP2)` Monotonicity on closed `φ`-invariant subspaces: if `W ≤ V` is closed and `φ(W) ≤ W`,
then `topEntropy (φ.restrict hW_inv) ≤ topEntropy φ`. -/
theorem topEntropy_ge_submodule {V : Type u} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [hV : IsLocallyLinearlyCompact K V] (φ : V →L[K] V) {W : Submodule K V}
    (hW_cl : IsClosed (W : Set V)) (hW_inv : ∀ w ∈ W, φ w ∈ W) :
    let _ := isLocallyLinearlyCompact_submodule_of_isClosed (K := K) hW_cl
    topEntropy (φ.restrict hW_inv) ≤ topEntropy φ := by
  let hW := isLocallyLinearlyCompact_submodule_of_isClosed (K := K) hW_cl
  let _ : T2Space V := hV.t2Space
  let _ : IsLinearTopology K V := hV.isLinearTopology
  let _ : T2Space W := hW.t2Space
  let _ : IsLinearTopology K W := hW.isLinearTopology
  let φW : W →L[K] W := φ.restrict hW_inv
  have hB : (𝓝 (0 : W)).HasBasis
      (fun U : OpenLCSubspace K W ↦ ∃ U₀ : OpenLCSubspace K V, U.1 = U₀.1.comap W.subtype)
      (fun U ↦ (U.1 : Set W)) := by
    refine Filter.hasBasis_iff.mpr fun t ↦ ?_
    constructor
    · intro ht
      rw [nhds_subtype_eq_comap, Filter.mem_comap] at ht
      rcases ht with ⟨s, hs, hst⟩
      rcases (IsLocallyLinearlyCompact.hasBasis_open_isLinearlyCompact (K := K) (V := V)).mem_iff.mp
        hs with ⟨U₀, ⟨hU₀_open, hU₀_lc⟩, hU₀_sub⟩
      let UW : Submodule K W := U₀.comap W.subtype
      have hUW_open : IsOpen (UW : Set W) := hU₀_open.preimage continuous_subtype_val
      have hUW_lc : IsLinearlyCompact K UW := by
        let e : UW ≃L[K] (W.comap U₀.subtype) :=
          { toLinearEquiv :=
              { toFun := fun p ↦ ⟨⟨p.1.1, p.2⟩, p.1.2⟩
                invFun := fun p ↦ ⟨⟨p.1.1, p.2⟩, p.1.2⟩
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl
                left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
                right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
            continuous_toFun :=
              ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
            continuous_invFun :=
              ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
        have hcl : IsClosed ((W.comap U₀.subtype : Submodule K U₀) : Set U₀) :=
          hW_cl.preimage continuous_subtype_val
        have hlc := @IsLinearlyCompact.submodule_of_isClosed K U₀ _ _ _ _ hU₀_lc _ hcl
        exact @IsLinearlyCompact.of_continuousLinearEquiv K _ _ _ _ _ _ _ _ _ hlc e.symm
      refine ⟨⟨UW, hUW_open, hUW_lc⟩, ⟨⟨U₀, hU₀_open, hU₀_lc⟩, rfl⟩, ?_⟩
      intro ⟨w, hwW⟩ hwU
      exact hst (hU₀_sub hwU)
    · rintro ⟨U, _, hUt⟩
      exact Filter.mem_of_superset (U.2.1.mem_nhds U.1.zero_mem) hUt
  have htop_eq := topEntropy_eq_iSup_basis φW
    (B := { U : OpenLCSubspace K W | ∃ U₀ : OpenLCSubspace K V, U.1 = U₀.1.comap W.subtype }) hB
  change topEntropy φW ≤ topEntropy φ
  rw [htop_eq]
  refine iSup₂_le fun U ⟨U₀, hUU₀⟩ ↦ ?_
  have hcodim : ∀ n : ℕ, cotrajectoryCodim φW U.1 n ≤ cotrajectoryCodim φ U₀.1 n := by
    intro n
    let _ := finiteDimensional_quotient_cotrajectory φ U₀.2.1 U₀.2.2 n
    have hpow : ∀ (j : ℕ) (w : W), ((φW ^ j) w : V) = (φ ^ j) (w : V) := by
      intro j w
      induction j with
      | zero => simp
      | succ j ih =>
          calc ((φW ^ (j + 1)) w : V) = (φW ((φW ^ j) w) : V) := by rw [pow_succ']; rfl
            _ = φ (((φW ^ j) w : V)) := rfl
            _ = φ ((φ ^ j) (w : V)) := by rw [ih]
            _ = (φ ^ (j + 1)) (w : V) := by rw [pow_succ']; rfl
    let ι : U.1 →ₗ[K] U₀.1 :=
      { toFun := fun ⟨w, hwU⟩ ↦ ⟨w.1, Submodule.mem_comap.mp (hUU₀ ▸ hwU)⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let f : (U.1 ⧸ (cotrajectory φW U.1 n).comap U.1.subtype) →ₗ[K]
        (U₀.1 ⧸ (cotrajectory φ U₀.1 n).comap U₀.1.subtype) :=
      ((cotrajectory φW U.1 n).comap U.1.subtype).liftQ
        (((cotrajectory φ U₀.1 n).comap U₀.1.subtype).mkQ.comp ι)
        (fun ⟨⟨w, hwW⟩, hwU⟩ hcot ↦ by
          change ((cotrajectory φ U₀.1 n).comap U₀.1.subtype).mkQ (ι ⟨⟨w, hwW⟩, hwU⟩) = 0
          refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
          refine mem_cotrajectory.mpr fun j hj ↦ ?_
          change (φ ^ j) w ∈ U₀.1
          rw [← hpow j ⟨w, hwW⟩]
          have hmem := mem_cotrajectory.mp hcot j hj
          change (φW ^ j) ⟨w, hwW⟩ ∈ U.1 at hmem
          rw [hUU₀] at hmem
          exact hmem)
    have hinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      rcases ((cotrajectory φW U.1 n).comap U.1.subtype).mkQ_surjective q with
        ⟨⟨⟨w, hwW⟩, hwU⟩, rfl⟩
      have h0 : ι ⟨⟨w, hwW⟩, hwU⟩ ∈ (cotrajectory φ U₀.1 n).comap U₀.1.subtype :=
        (Submodule.Quotient.mk_eq_zero _).mp hq
      have hmk : ((cotrajectory φW U.1 n).comap U.1.subtype).mkQ ⟨⟨w, hwW⟩, hwU⟩ = 0 ↔
          ⟨⟨w, hwW⟩, hwU⟩ ∈ (cotrajectory φW U.1 n).comap U.1.subtype :=
        Submodule.Quotient.mk_eq_zero _
      rw [hmk]
      refine mem_cotrajectory.mpr fun j hj ↦ ?_
      change (φW ^ j) ⟨w, hwW⟩ ∈ U.1
      rw [hUU₀]
      change ((φW ^ j) ⟨w, hwW⟩ : V) ∈ U₀.1
      rw [hpow j ⟨w, hwW⟩]
      exact mem_cotrajectory.mp h0 j hj
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hloc : localEntropy φW U ≤ localEntropy φ U₀ := by
    change (localEntropy φW U : ℝ) ≤ (localEntropy φ U₀ : ℝ)
    refine le_of_tendsto_of_tendsto (tendsto_localEntropy φW U) (tendsto_localEntropy φ U₀) ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hcodim n)) (Nat.cast_nonneg n)
  exact (ENNReal.coe_le_coe.mpr hloc).trans (localEntropy_le_topEntropy φ U₀)

/-- The continuous `K`-linear endomorphism $\overline{\phi} : V / W \to V / W$ induced by a
continuous endomorphism $\phi : V \to V$ preserving a `K`-subspace $W \le V$. -/
def quotientEndo {V : Type u} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    (φ : V →L[K] V) (W : Submodule K V)
    (hW_inv : ∀ w ∈ W, φ w ∈ W) : (V ⧸ W) →L[K] (V ⧸ W) :=
  W.liftQL (W.mkQL.comp φ) fun w hw ↦ by
    change W.mkQ (φ w) = 0
    exact (Submodule.Quotient.mk_eq_zero W).mpr (hW_inv w hw)

@[simp]
theorem quotientEndo_mk {V : Type u} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    (φ : V →L[K] V) (W : Submodule K V)
    (hW_inv : ∀ w ∈ W, φ w ∈ W) (v : V) :
    quotientEndo φ W hW_inv (Submodule.Quotient.mk v) = Submodule.Quotient.mk (φ v) := rfl

/-- `(eP2)` Monotonicity on quotients by closed `φ`-invariant subspaces: if `W ≤ V` is closed and
`φ(W) ≤ W`, then `topEntropy (quotientEndo φ W hW_inv) ≤ topEntropy φ`. -/
theorem topEntropy_ge_quotient {V : Type u} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [hV : IsLocallyLinearlyCompact K V] (φ : V →L[K] V) {W : Submodule K V}
    (hW_cl : IsClosed (W : Set V)) (hW_inv : ∀ w ∈ W, φ w ∈ W) :
    let _ := isLocallyLinearlyCompact_quotient_of_isClosed (K := K) hW_cl
    topEntropy (quotientEndo φ W hW_inv) ≤ topEntropy φ := by
  let hQ := isLocallyLinearlyCompact_quotient_of_isClosed (K := K) hW_cl
  let _ : T2Space V := hV.t2Space
  let _ : IsLinearTopology K V := hV.isLinearTopology
  let _ : T2Space (V ⧸ W) := hQ.t2Space
  let _ : IsLinearTopology K (V ⧸ W) := hQ.isLinearTopology
  let φBar : (V ⧸ W) →L[K] (V ⧸ W) := quotientEndo φ W hW_inv
  have hpow : ∀ (j : ℕ) (v : V), (φBar ^ j) (W.mkQ v) = W.mkQ ((φ ^ j) v) := by
    intro j v
    induction j with
    | zero => simp
    | succ j ih =>
        calc (φBar ^ (j + 1)) (W.mkQ v) = φBar ((φBar ^ j) (W.mkQ v)) := by
              rw [pow_succ']; rfl
          _ = φBar (W.mkQ ((φ ^ j) v)) := by rw [ih]
          _ = W.mkQ (φ ((φ ^ j) v)) := rfl
          _ = W.mkQ ((φ ^ (j + 1)) v) := by rw [pow_succ']; rfl
  have hB : (𝓝 (0 : V ⧸ W)).HasBasis
      (fun Q : OpenLCSubspace K (V ⧸ W) ↦ ∃ U₀ : OpenLCSubspace K V, Q.1 = U₀.1.map W.mkQ)
      (fun Q ↦ (Q.1 : Set (V ⧸ W))) := by
    refine Filter.hasBasis_iff.mpr fun t ↦ ?_
    constructor
    · intro ht
      have h0 : W.mkQ ⁻¹' t ∈ 𝓝 (0 : V) :=
        W.continuous_mkQ.continuousAt.preimage_mem_nhds (by simpa using ht)
      rcases (IsLocallyLinearlyCompact.hasBasis_open_isLinearlyCompact (K := K) (V := V)).mem_iff.mp
        h0 with ⟨U₀, ⟨hU₀_open, hU₀_lc⟩, hU₀_sub⟩
      let Q₀ : Submodule K (V ⧸ W) := U₀.map W.mkQ
      have hQ₀_open : IsOpen (Q₀ : Set (V ⧸ W)) :=
        W.isOpenQuotientMap_mkQ.isOpenMap _ hU₀_open
      have hQ₀_lc : IsLinearlyCompact K Q₀ := by
        let f : U₀ →L[K] (V ⧸ W) := W.mkQL.comp U₀.subtypeL
        have hrange_lc : IsLinearlyCompact K (LinearMap.range (f : U₀ →ₗ[K] (V ⧸ W))) :=
          @IsLinearlyCompact.range_continuousLinearMap K U₀ _ _ _ _ (V ⧸ W) _ _ _
            inferInstance inferInstance inferInstance hU₀_lc f
        have heq : LinearMap.range (f : U₀ →ₗ[K] (V ⧸ W)) = Q₀ := by
          ext q; simp [f, Q₀]
        have e : LinearMap.range (f : U₀ →ₗ[K] (V ⧸ W)) ≃L[K] Q₀ :=
          { toLinearEquiv := LinearEquiv.ofEq _ _ heq
            continuous_toFun := continuous_subtype_val.subtype_mk _
            continuous_invFun := continuous_subtype_val.subtype_mk _ }
        exact @IsLinearlyCompact.of_continuousLinearEquiv K _ _ _ _ _ _ _ _ _ hrange_lc e
      refine ⟨⟨Q₀, hQ₀_open, hQ₀_lc⟩, ⟨⟨U₀, hU₀_open, hU₀_lc⟩, rfl⟩, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      exact hU₀_sub hv
    · rintro ⟨Q, _, hQt⟩
      exact Filter.mem_of_superset (Q.2.1.mem_nhds Q.1.zero_mem) hQt
  have htop_eq := topEntropy_eq_iSup_basis φBar
    (B := { Q : OpenLCSubspace K (V ⧸ W) | ∃ U₀ : OpenLCSubspace K V, Q.1 = U₀.1.map W.mkQ }) hB
  change topEntropy φBar ≤ topEntropy φ
  rw [htop_eq]
  refine iSup₂_le fun Q ⟨U₀, hQU₀⟩ ↦ ?_
  have hcodim : ∀ n : ℕ, cotrajectoryCodim φBar Q.1 n ≤ cotrajectoryCodim φ U₀.1 n := by
    intro n
    let _ := finiteDimensional_quotient_cotrajectory φ U₀.2.1 U₀.2.2 n
    let _ := finiteDimensional_quotient_cotrajectory φBar Q.2.1 Q.2.2 n
    let mapQ : U₀.1 →ₗ[K] Q.1 :=
      { toFun := fun p ↦ ⟨W.mkQ p.1, by rw [hQU₀]; exact Submodule.mem_map_of_mem p.2⟩
        map_add' := fun _ _ ↦ by apply Subtype.ext; exact map_add W.mkQ _ _
        map_smul' := fun c p ↦ by apply Subtype.ext; exact map_smul W.mkQ c p.1 }
    let f : U₀.1 →ₗ[K] (Q.1 ⧸ (cotrajectory φBar Q.1 n).comap Q.1.subtype) :=
      ((cotrajectory φBar Q.1 n).comap Q.1.subtype).mkQ.comp mapQ
    have hsurj : Function.Surjective f := by
      intro q
      rcases ((cotrajectory φBar Q.1 n).comap Q.1.subtype).mkQ_surjective q with ⟨⟨x, hx⟩, rfl⟩
      rw [hQU₀] at hx
      rcases Submodule.mem_map.mp hx with ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
    have hker : (cotrajectory φ U₀.1 n).comap U₀.1.subtype ≤ LinearMap.ker f := by
      intro ⟨v, hv⟩ hcot
      have hmk : ((cotrajectory φBar Q.1 n).comap Q.1.subtype).mkQ (mapQ ⟨v, hv⟩) = 0 ↔
          mapQ ⟨v, hv⟩ ∈ (cotrajectory φBar Q.1 n).comap Q.1.subtype :=
        Submodule.Quotient.mk_eq_zero _
      change ((cotrajectory φBar Q.1 n).comap Q.1.subtype).mkQ (mapQ ⟨v, hv⟩) = 0
      rw [hmk]
      refine mem_cotrajectory.mpr fun j hj ↦ ?_
      change (φBar ^ j) (W.mkQ v) ∈ Q.1
      rw [hpow j v, hQU₀]
      exact Submodule.mem_map_of_mem (mem_cotrajectory.mp hcot j hj)
    let fBar := ((cotrajectory φ U₀.1 n).comap U₀.1.subtype).liftQ f hker
    have hsurjBar : Function.Surjective fBar := by
      intro q
      rcases hsurj q with ⟨u, rfl⟩
      exact ⟨((cotrajectory φ U₀.1 n).comap U₀.1.subtype).mkQ u, rfl⟩
    exact finrank_le_of_surjective' fBar hsurjBar
  have hloc : localEntropy φBar Q ≤ localEntropy φ U₀ := by
    change (localEntropy φBar Q : ℝ) ≤ (localEntropy φ U₀ : ℝ)
    refine le_of_tendsto_of_tendsto (tendsto_localEntropy φBar Q) (tendsto_localEntropy φ U₀) ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hcodim n)) (Nat.cast_nonneg n)
  exact (ENNReal.coe_le_coe.mpr hloc).trans (localEntropy_le_topEntropy φ U₀)

/-- `(eP3)` Logarithmic law: for every `k : ℕ`, `topEntropy (φ ^ k) = k * topEntropy φ`. -/
theorem topEntropy_iterate {V : Type u} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [hV : IsLocallyLinearlyCompact K V] (φ : V →L[K] V) (k : ℕ) :
    topEntropy (φ ^ k) = (k : ℝ≥0∞) * topEntropy φ := by
  let _ : T2Space V := hV.t2Space
  let _ : IsLinearTopology K V := hV.isLinearTopology
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [pow_zero, Nat.cast_zero, zero_mul]
    have h1 : ∀ (U : OpenLCSubspace K V) (n : ℕ),
        cotrajectoryCodim (1 : V →L[K] V) U.1 n = 0 := by
      intro U n
      have htop : (cotrajectory (1 : V →L[K] V) U.1 n).comap U.1.subtype = ⊤ := by
        rw [eq_top_iff]
        intro ⟨v, hv⟩ _
        exact mem_cotrajectory.mpr fun j _ ↦ by simpa using hv
      rw [cotrajectoryCodim, htop]
      exact finrank_quotient_top_zero U.1
    have hloc0 : ∀ U : OpenLCSubspace K V, localEntropy (1 : V →L[K] V) U = 0 := by
      intro U
      ext
      exact localEntropy_eq_of_tendsto _ U
        (tendsto_const_nhds.congr fun n ↦ by simp [h1 U n])
    refine le_antisymm ?_ (bot_le : (0 : ℝ≥0∞) ≤ _)
    refine iSup_le fun U ↦ ?_
    simp [hloc0 U]
  · have hloc_iter : ∀ U : OpenLCSubspace K V,
        let Ck : OpenLCSubspace K V :=
          ⟨cotrajectory φ U.1 k, cotrajectory_isOpen φ U.2.1 k,
            cotrajectory_isLinearlyCompact φ U.2.2 hk_pos⟩
        localEntropy (φ ^ k) Ck = k * localEntropy φ U := by
      intro U Ck
      have hcodim : ∀ n : ℕ, 1 ≤ n →
          cotrajectoryCodim (φ ^ k) Ck.1 n + Module.finrank K (U.1 ⧸ Ck.1.comap U.1.subtype) =
            cotrajectoryCodim φ U.1 (k * n) := by
        intro n hn
        have hle : (cotrajectory φ U.1 (k * n)).comap U.1.subtype ≤ Ck.1.comap U.1.subtype :=
          Submodule.comap_mono (cotrajectory_antitone φ U.1 (Nat.le_mul_of_pos_right k hn))
        let _ : FiniteDimensional K (U.1 ⧸ (cotrajectory φ U.1 (k * n)).comap U.1.subtype) :=
          finiteDimensional_quotient_cotrajectory φ U.2.1 U.2.2 (k * n)
        have htower := finrank_quotient_tower
          ((cotrajectory φ U.1 (k * n)).comap U.1.subtype) (Ck.1.comap U.1.subtype) hle
        let iso : (Ck.1.comap U.1.subtype) ≃ₗ[K] Ck.1 :=
          { toFun := fun p ↦ ⟨p.1.1, p.2⟩
            invFun := fun p ↦ ⟨⟨p.1, cotrajectory_le_self φ U.1 hk_pos p.2⟩, p.2⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        have heq_map : (((cotrajectory φ U.1 (k * n)).comap U.1.subtype).comap
            (Ck.1.comap U.1.subtype).subtype).map (iso : (Ck.1.comap U.1.subtype) →ₗ[K] Ck.1) =
            (cotrajectory (φ ^ k) Ck.1 n).comap Ck.1.subtype := by
          ext ⟨x, hx⟩
          simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, iso]
          change (∃ y : Ck.1.comap U.1.subtype,
              (y : V) ∈ cotrajectory φ U.1 (k * n) ∧ (⟨(y : V), y.2⟩ : Ck.1) = ⟨x, hx⟩) ↔
              x ∈ cotrajectory (φ ^ k) Ck.1 n
          rw [cotrajectory_iterate]
          exact ⟨fun ⟨y, hcot, hy⟩ ↦ by
            have hyeq : (y : V) = x := congrArg Subtype.val hy
            exact hyeq ▸ hcot,
            fun hx_cot ↦ ⟨⟨⟨x, cotrajectory_le_self φ U.1 hk_pos hx⟩, hx⟩, hx_cot, rfl⟩⟩
        have e_sub : ((Ck.1.comap U.1.subtype) ⧸
            ((cotrajectory φ U.1 (k * n)).comap U.1.subtype).comap
              (Ck.1.comap U.1.subtype).subtype) ≃ₗ[K]
            (Ck.1 ⧸ (cotrajectory (φ ^ k) Ck.1 n).comap Ck.1.subtype) :=
          Submodule.Quotient.equiv _ _ iso heq_map
        rw [LinearEquiv.finrank_eq e_sub] at htower
        have htower' : cotrajectoryCodim φ U.1 (k * n) =
            Module.finrank K (U.1 ⧸ Ck.1.comap U.1.subtype) + cotrajectoryCodim (φ ^ k) Ck.1 n :=
          htower
        omega
      let d := Module.finrank K (U.1 ⧸ Ck.1.comap U.1.subtype)
      have ht_rhs : Tendsto (fun n : ℕ ↦ (cotrajectoryCodim φ U.1 (k * n) : ℝ) / n - (d : ℝ) / n)
          atTop (𝓝 ((k : ℝ) * (localEntropy φ U : ℝ) - 0)) := by
        have hkn : Tendsto (fun n : ℕ ↦ k * n) atTop atTop :=
          Tendsto.const_mul_atTop' (α := ℕ) hk_pos tendsto_id
        have h1 : Tendsto (fun n : ℕ ↦ (cotrajectoryCodim φ U.1 (k * n) : ℝ) / (k * n : ℕ))
            atTop (𝓝 (localEntropy φ U : ℝ)) :=
          (tendsto_localEntropy φ U).comp hkn
        have h2 : Tendsto (fun n : ℕ ↦ (k : ℝ) *
            ((cotrajectoryCodim φ U.1 (k * n) : ℝ) / (k * n : ℕ)))
            atTop (𝓝 ((k : ℝ) * (localEntropy φ U : ℝ))) :=
          tendsto_const_nhds.mul h1
        have h3 : Tendsto (fun n : ℕ ↦ (cotrajectoryCodim φ U.1 (k * n) : ℝ) / n)
            atTop (𝓝 ((k : ℝ) * (localEntropy φ U : ℝ))) := by
          refine h2.congr' ((eventually_ne_atTop 0).mono fun n _ ↦ ?_)
          have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
          push_cast
          field_simp
        exact h3.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at ht_rhs
      have ht_lhs : Tendsto (fun n : ℕ ↦ (cotrajectoryCodim (φ ^ k) Ck.1 n : ℝ) / n)
          atTop (𝓝 ((k : ℝ) * (localEntropy φ U : ℝ))) := by
        refine ht_rhs.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
        have hcod : (cotrajectoryCodim (φ ^ k) Ck.1 n : ℝ) + (d : ℝ) =
            (cotrajectoryCodim φ U.1 (k * n) : ℝ) := by exact_mod_cast hcodim n hn
        rw [← hcod]
        ring
      ext
      exact localEntropy_eq_of_tendsto (φ ^ k) Ck ht_lhs
    have hle1 : (k : ℝ≥0∞) * topEntropy φ ≤ topEntropy (φ ^ k) := by
      change (k : ℝ≥0∞) * (⨆ U : OpenLCSubspace K V, (localEntropy φ U : ℝ≥0∞)) ≤ topEntropy (φ ^ k)
      rw [ENNReal.mul_iSup]
      refine iSup_le fun U ↦ ?_
      let Ck : OpenLCSubspace K V :=
        ⟨cotrajectory φ U.1 k, cotrajectory_isOpen φ U.2.1 k,
          cotrajectory_isLinearlyCompact φ U.2.2 hk_pos⟩
      have heq := hloc_iter U
      have hcast : (k : ℝ≥0∞) * (localEntropy φ U : ℝ≥0∞) = (localEntropy (φ ^ k) Ck : ℝ≥0∞) := by
        rw [heq]
        simp [ENNReal.coe_mul]
      rw [hcast]
      exact localEntropy_le_topEntropy (φ ^ k) Ck
    have hle2 : topEntropy (φ ^ k) ≤ (k : ℝ≥0∞) * topEntropy φ := by
      refine iSup_le fun U ↦ ?_
      have hleU : (cotrajectory φ U.1 k) ≤ U.1 := cotrajectory_le_self φ U.1 hk_pos
      let Ck : OpenLCSubspace K V :=
        ⟨cotrajectory φ U.1 k, cotrajectory_isOpen φ U.2.1 k,
          cotrajectory_isLinearlyCompact φ U.2.2 hk_pos⟩
      have h1 : localEntropy (φ ^ k) U ≤ localEntropy (φ ^ k) Ck :=
        localEntropy_le_of_le (φ ^ k) (U := Ck) (W := U) hleU
      have h2 : (localEntropy (φ ^ k) U : ℝ≥0∞) ≤ (k : ℝ≥0∞) * (localEntropy φ U : ℝ≥0∞) := by
        have hlocU := hloc_iter U
        calc
          (localEntropy (φ ^ k) U : ℝ≥0∞)
              ≤ (localEntropy (φ ^ k) Ck : ℝ≥0∞) := ENNReal.coe_le_coe.mpr h1
          _ = (((k : ℝ≥0) * localEntropy φ U : ℝ≥0) : ℝ≥0∞) := by rw [hlocU]
          _ = (k : ℝ≥0∞) * (localEntropy φ U : ℝ≥0∞) := by
            rw [ENNReal.coe_mul, ENNReal.coe_natCast]
      exact h2.trans (mul_le_mul_right (localEntropy_le_topEntropy φ U) _)
    exact le_antisymm hle2 hle1

/-- Projective system of quotients `V ⧸ W i` associated to a family of `K`-subspaces
`W : ι → Submodule K V`, with `ι` preordered by reverse inclusion (`i ≤ j ↔ W j ≤ W i`). -/
def quotientSystem {V : Type u} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    {ι : Type w} (W : ι → Submodule K V) :
    @ProjectiveSystem.{u, v, w} K ι _ (Preorder.lift (fun i ↦ OrderDual.toDual (W i))) :=
  let _ : Preorder ι := Preorder.lift (fun i ↦ OrderDual.toDual (W i))
  { obj := fun i ↦ V ⧸ W i
    map := fun {i j} h ↦
      (W j).liftQL (W i).mkQL ((Submodule.ker_mkQ (W i)).symm ▸ h)
    map_refl := fun i q ↦ by
      rcases (W i).mkQ_surjective q with ⟨v, rfl⟩
      rfl
    map_comp := fun {_ _ k} _ _ q ↦ by
      rcases (W k).mkQ_surjective q with ⟨v, rfl⟩
      rfl }

private theorem topEntropy_eq_iSup_quotient_of_cofinal {V : Type u} [AddCommGroup V] [Module K V]
    [TopologicalSpace V] [hV : IsLocallyLinearlyCompact K V] (φ : V →L[K] V) {ι : Type w}
    (W : ι → Submodule K V) (hW_cl : ∀ i, IsClosed (W i : Set V))
    (hW_inv : ∀ i, ∀ w ∈ W i, φ w ∈ W i)
    (hcofinal : ∀ U : OpenLCSubspace K V, ∃ i : ι, W i ≤ U.1) :
    topEntropy φ = ⨆ i : ι, topEntropy (quotientEndo φ (W i) (hW_inv i)) := by
  let _ : T2Space V := hV.t2Space
  let _ : IsLinearTopology K V := hV.isLinearTopology
  let φBar : ∀ i, (V ⧸ W i) →L[K] (V ⧸ W i) := fun i ↦ quotientEndo φ (W i) (hW_inv i)
  refine le_antisymm ?_ ?_
  · refine iSup_le fun U ↦ ?_
    rcases hcofinal U with ⟨i, hiU⟩
    let hQi := isLocallyLinearlyCompact_quotient_of_isClosed (K := K) (hW_cl i)
    let _ : T2Space (V ⧸ W i) := hQi.t2Space
    let _ : IsLinearTopology K (V ⧸ W i) := hQi.isLinearTopology
    let Qi : OpenLCSubspace K (V ⧸ W i) :=
      ⟨U.1.map (W i).mkQ,
       (W i).isOpenQuotientMap_mkQ.isOpenMap _ U.2.1,
       by
         let f : U.1 →L[K] (V ⧸ W i) := (W i).mkQL.comp U.1.subtypeL
         have hrange_lc : IsLinearlyCompact K (LinearMap.range (f : U.1 →ₗ[K] (V ⧸ W i))) :=
           @IsLinearlyCompact.range_continuousLinearMap K U.1 _ _ _ _ (V ⧸ W i) _ _ _
             inferInstance inferInstance inferInstance U.2.2 f
         have heq : LinearMap.range (f : U.1 →ₗ[K] (V ⧸ W i)) = U.1.map (W i).mkQ := by
           ext q; simp [f]
         have e : LinearMap.range (f : U.1 →ₗ[K] (V ⧸ W i)) ≃L[K] (U.1.map (W i).mkQ) :=
           { toLinearEquiv := LinearEquiv.ofEq _ _ heq
             continuous_toFun := continuous_subtype_val.subtype_mk _
             continuous_invFun := continuous_subtype_val.subtype_mk _ }
         exact @IsLinearlyCompact.of_continuousLinearEquiv K _ _ _ _ _ _ _ _ _ hrange_lc e⟩
    have hpow : ∀ (j : ℕ) (v : V), (φBar i ^ j) ((W i).mkQ v) = (W i).mkQ ((φ ^ j) v) := by
      intro j v
      induction j with
      | zero => simp
      | succ j ih =>
          calc (φBar i ^ (j + 1)) ((W i).mkQ v) = φBar i ((φBar i ^ j) ((W i).mkQ v)) := by
                rw [pow_succ']; rfl
            _ = φBar i ((W i).mkQ ((φ ^ j) v)) := by rw [ih]
            _ = (W i).mkQ (φ ((φ ^ j) v)) := rfl
            _ = (W i).mkQ ((φ ^ (j + 1)) v) := by rw [pow_succ']; rfl
    have hcodim : ∀ n : ℕ, cotrajectoryCodim φ U.1 n = cotrajectoryCodim (φBar i) Qi.1 n := by
      intro n
      let _ := finiteDimensional_quotient_cotrajectory φ U.2.1 U.2.2 n
      let _ := finiteDimensional_quotient_cotrajectory (φBar i) Qi.2.1 Qi.2.2 n
      have hmem_iff : ∀ v ∈ U.1,
          (W i).mkQ v ∈ cotrajectory (φBar i) Qi.1 n ↔ v ∈ cotrajectory φ U.1 n := by
        intro v _
        simp only [mem_cotrajectory]
        refine forall₂_congr fun j _ ↦ ?_
        rw [hpow j v]
        simp only [Qi, Submodule.mem_map]
        constructor
        · rintro ⟨u, huU, huv⟩
          have hdiff : u - (φ ^ j) v ∈ W i := (Submodule.Quotient.eq (W i)).mp huv
          have hφ_eq : (φ ^ j) v = u - (u - (φ ^ j) v) := by abel
          rw [hφ_eq]
          exact U.1.sub_mem huU (hiU hdiff)
        · intro hφ
          exact ⟨(φ ^ j) v, hφ, rfl⟩
      let mapQ : U.1 →ₗ[K] Qi.1 :=
        { toFun := fun p ↦ ⟨(W i).mkQ p.1, Submodule.mem_map_of_mem p.2⟩
          map_add' := fun _ _ ↦ by apply Subtype.ext; exact map_add (W i).mkQ _ _
          map_smul' := fun c p ↦ by apply Subtype.ext; exact map_smul (W i).mkQ c p.1 }
      let f : U.1 →ₗ[K] (Qi.1 ⧸ (cotrajectory (φBar i) Qi.1 n).comap Qi.1.subtype) :=
        ((cotrajectory (φBar i) Qi.1 n).comap Qi.1.subtype).mkQ.comp mapQ
      have hsurj : Function.Surjective f := by
        intro q
        rcases ((cotrajectory (φBar i) Qi.1 n).comap Qi.1.subtype).mkQ_surjective q with
          ⟨⟨x, hx⟩, rfl⟩
        rcases Submodule.mem_map.mp hx with ⟨v, hv, rfl⟩
        exact ⟨⟨v, hv⟩, rfl⟩
      have hker : LinearMap.ker f = (cotrajectory φ U.1 n).comap U.1.subtype := by
        ext ⟨v, hv⟩
        simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, f,
          LinearMap.comp_apply, mapQ, LinearMap.coe_mk, AddHom.coe_mk]
        have hmk : ((cotrajectory (φBar i) Qi.1 n).comap Qi.1.subtype).mkQ
            ⟨(W i).mkQ v, Submodule.mem_map_of_mem hv⟩ = 0 ↔
            ⟨(W i).mkQ v, Submodule.mem_map_of_mem hv⟩ ∈
              (cotrajectory (φBar i) Qi.1 n).comap Qi.1.subtype :=
          Submodule.Quotient.mk_eq_zero _
        rw [hmk]
        exact hmem_iff v hv
      have he_ker := Submodule.quotEquivOfEq _ _ hker.symm
      exact LinearEquiv.finrank_eq (he_ker.trans (f.quotKerEquivOfSurjective hsurj))
    have hloc : localEntropy φ U = localEntropy (φBar i) Qi := by
      ext
      exact localEntropy_eq_of_tendsto φ U
        ((tendsto_localEntropy (φBar i) Qi).congr fun n ↦ by simp [hcodim n])
    have hle_qi : (localEntropy φ U : ℝ≥0∞) ≤ topEntropy (φBar i) := by
      rw [hloc]
      exact localEntropy_le_topEntropy (φBar i) Qi
    exact hle_qi.trans (le_iSup (fun j : ι ↦ topEntropy (φBar j)) i)
  · refine iSup_le fun i ↦ ?_
    exact topEntropy_ge_quotient φ (hW_cl i) (hW_inv i)

/-- `(eP4)` Continuity on inverse limits for locally linearly compact spaces: if `{W_i}` is a
directed system (for reverse inclusion) of closed `φ`-invariant `K`-subspaces of a locally linearly
compact `K`-space `V` such that `V ≃L[K] (quotientSystem W).InvLim` via the canonical quotient
projections, then `topEntropy φ = ⨆ i, topEntropy (quotientEndo φ (W i) (hW_inv i))`. -/
theorem topEntropy_invLim_of_equiv {V : Type u} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [hV : IsLocallyLinearlyCompact K V] (φ : V →L[K] V) {ι : Type w}
    (W : ι → Submodule K V) (hW_cl : ∀ i, IsClosed (W i : Set V))
    (hW_inv : ∀ i, ∀ w ∈ W i, φ w ∈ W i)
    (hW_dir : ∀ i₁ i₂, ∃ i₃, W i₃ ≤ W i₁ ⊓ W i₂)
    (e : V ≃L[K] @ProjectiveSystem.InvLim K ι _
      (Preorder.lift (fun i ↦ OrderDual.toDual (W i))) (quotientSystem W))
    (he : ∀ (i : ι) (v : V),
      @ProjectiveSystem.proj K ι _
        (Preorder.lift (fun i ↦ OrderDual.toDual (W i))) (quotientSystem W) i (e v) =
        (W i).mkQ v) :
    topEntropy φ = ⨆ i : ι, topEntropy (quotientEndo φ (W i) (hW_inv i)) := by
  let _ : T2Space V := hV.t2Space
  let _ : IsLinearTopology K V := hV.isLinearTopology
  let _ : Preorder ι := Preorder.lift (fun i ↦ OrderDual.toDual (W i))
  let S := quotientSystem W
  by_cases hne : Nonempty ι
  · refine topEntropy_eq_iSup_quotient_of_cofinal φ W hW_cl hW_inv fun U ↦ ?_
    have hnhds : e.symm ⁻¹' (U.1 : Set V) ∈ 𝓝 (0 : S.InvLim) :=
      (U.2.1.preimage e.symm.continuous).mem_nhds (by simp)
    rw [Topology.IsInducing.subtypeVal.nhds_eq_comap, Filter.mem_comap] at hnhds
    rcases hnhds with ⟨t_pi, ht_pi, ht_sub⟩
    rw [nhds_pi] at ht_pi
    rcases Filter.mem_pi.mp ht_pi with ⟨I₀, hI₀_fin, s, hs_nhds, hI₀_sub⟩
    classical
    let F : Finset ι := hI₀_fin.toFinset
    have hex_lb : ∀ G : Finset ι, ∃ i₀ : ι, ∀ i ∈ G, W i₀ ≤ W i := by
      intro G
      induction G using Finset.induction_on with
      | empty =>
          obtain ⟨i₀⟩ := hne
          exact ⟨i₀, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
      | @insert a G' _ ih =>
          rcases ih with ⟨i₁, hi₁⟩
          rcases hW_dir a i₁ with ⟨i₂, hi₂⟩
          refine ⟨i₂, fun i hi ↦ ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | hiG'
          · exact hi₂.trans inf_le_left
          · exact (hi₂.trans inf_le_right).trans (hi₁ i hiG')
    rcases hex_lb F with ⟨i₀, hi₀⟩
    refine ⟨i₀, fun w hw ↦ ?_⟩
    have hew : e w ∈ e.symm ⁻¹' (U.1 : Set V) := by
      apply ht_sub
      apply hI₀_sub
      intro i hiI₀
      have hiF : i ∈ F := hI₀_fin.mem_toFinset.mpr hiI₀
      have hwi : w ∈ W i := hi₀ i hiF hw
      have hmk0 : (W i).mkQ w = 0 := (Submodule.Quotient.mk_eq_zero (W i)).mpr hwi
      change S.proj i (e w) ∈ s i
      rw [he i w]
      change (W i).mkQ w ∈ s i
      rw [hmk0]
      exact mem_of_mem_nhds (hs_nhds i)
    simpa using hew
  · have hisEmpty : IsEmpty ι := not_nonempty_iff.mp hne
    have hsubV : Subsingleton V := by
      refine ⟨fun x y ↦ e.injective (Subtype.ext (funext fun i ↦ hisEmpty.elim i))⟩
    have htop0 : topEntropy φ = 0 := by
      refine le_antisymm ?_ bot_le
      refine iSup_le fun U ↦ ?_
      have h0 : ∀ n : ℕ, cotrajectoryCodim φ U.1 n = 0 := fun n ↦
        Module.finrank_zero_of_subsingleton
      have hloc0 : localEntropy φ U = 0 := by
        ext
        exact localEntropy_eq_of_tendsto φ U
          (tendsto_const_nhds.congr fun n ↦ by simp [h0 n])
      simp [hloc0]
    simp [htop0]

/-- `(eP4)` Continuity on inverse limits (linearly compact case): if `{W_i}` is a filtered family
(directed under reverse inclusion) of closed `φ`-invariant `K`-subspaces of a linearly compact
`K`-space `V` with `⨅ i, W_i = ⊥`, then
`topEntropy φ = ⨆ i, topEntropy (quotientEndo φ (W i) (hW_inv i))`. -/
theorem topEntropy_invLim {V : Type u} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [hV : IsLinearlyCompact K V] (φ : V →L[K] V) {ι : Type w} [Nonempty ι]
    (W : ι → Submodule K V) (hW_cl : ∀ i, IsClosed (W i : Set V))
    (hW_inv : ∀ i, ∀ w ∈ W i, φ w ∈ W i)
    (hW_dir : ∀ i₁ i₂, ∃ i₃, W i₃ ≤ W i₁ ⊓ W i₂)
    (hW_bot : ⨅ i, W i = ⊥) :
    topEntropy φ = ⨆ i : ι, topEntropy (quotientEndo φ (W i) (hW_inv i)) := by
  let _ : IsLocallyLinearlyCompact K V := hV.isLocallyLinearlyCompact
  refine topEntropy_eq_iSup_quotient_of_cofinal φ W hW_cl hW_inv fun U ↦ ?_
  by_contra hnone
  push Not at hnone
  have hne_coset : ∀ i : ι, ((W i : Set V) ∩ (U.1 : Set V)ᶜ).Nonempty := by
    intro i
    rcases IsConcreteLE.not_le_iff_exists.mp (hnone i) with ⟨w, hwW, hwU⟩
    exact ⟨w, hwW, hwU⟩
  let _ : FiniteDimensional K (V ⧸ U.1) :=
    IsLinearlyCompact.finiteDimensional_quotient_of_isOpen U.2.1
  let qdim : ι → ℕ := fun i ↦ Module.finrank K ((W i).map U.1.mkQ)
  let S_dims : Set ℕ := Set.range qdim
  have hS_ne : S_dims.Nonempty := ⟨qdim (Classical.arbitrary ι), Classical.arbitrary ι, rfl⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, ∀ i : ι, qdim i₀ ≤ qdim i := by
    have hmin := Nat.sInf_mem hS_ne
    rcases hmin with ⟨i₀, hi₀⟩
    exact ⟨i₀, fun i ↦ hi₀ ▸ Nat.sInf_le ⟨i, rfl⟩⟩
  have hne_q0 : (W i₀).map U.1.mkQ ≠ ⊥ := by
    intro hbot
    rcases hne_coset i₀ with ⟨w, hwW, hwU⟩
    have hmem : U.1.mkQ w ∈ (W i₀).map U.1.mkQ := Submodule.mem_map_of_mem hwW
    rw [hbot, Submodule.mem_bot] at hmem
    exact hwU ((Submodule.Quotient.mk_eq_zero U.1).mp hmem)
  obtain ⟨q, hq_mem, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_q0
  have hq_all : ∀ i : ι, q ∈ (W i).map U.1.mkQ := by
    intro i
    rcases hW_dir i i₀ with ⟨i₁, hi₁⟩
    have hle1 : (W i₁).map U.1.mkQ ≤ (W i₀).map U.1.mkQ :=
      Submodule.map_mono (hi₁.trans inf_le_right)
    have hle2 : (W i₁).map U.1.mkQ ≤ (W i).map U.1.mkQ :=
      Submodule.map_mono (hi₁.trans inf_le_left)
    have hdim_eq : Module.finrank K ((W i₁).map U.1.mkQ) =
        Module.finrank K ((W i₀).map U.1.mkQ) :=
      le_antisymm (Submodule.finrank_mono hle1) (hi₀ i₁)
    have heq_sub : (W i₁).map U.1.mkQ = (W i₀).map U.1.mkQ :=
      Submodule.eq_of_le_of_finrank_eq hle1 hdim_eq
    exact hle2 (heq_sub ▸ hq_mem)
  rcases U.1.mkQ_surjective q with ⟨v₀, rfl⟩
  have hmeet : ∀ i : ι, ((W i : Set V) ∩ ((v₀ + ·) '' (U.1 : Set V))).Nonempty := by
    intro i
    rcases Submodule.mem_map.mp (hq_all i) with ⟨w, hwW, hwq⟩
    refine ⟨w, hwW, w - v₀, ?_, by abel_nf⟩
    exact (Submodule.Quotient.eq U.1).mp hwq
  let A : ι → AffineSubspace K V := fun i ↦
    (W i).toAffineSubspace ⊓ AffineSubspace.mk' v₀ U.1
  have hA_ne : ∀ i : ι, (A i : Set V).Nonempty := by
    intro i
    rcases hmeet i with ⟨w, hwW, u, huU, hwu⟩
    refine ⟨w, hwW, ?_⟩
    change w -ᵥ v₀ ∈ U.1
    rw [vsub_eq_sub, ← hwu]
    simpa using huU
  let hisB2 : Filter.IsBasis (fun _ : ι ↦ True) (fun i ↦ (A i : Set V)) :=
    { nonempty := ⟨Classical.arbitrary ι, trivial⟩
      inter := fun {i₁ i₂} _ _ ↦ by
        rcases hW_dir i₁ i₂ with ⟨i₃, hi₃⟩
        refine ⟨i₃, trivial, fun x hx ↦ ⟨⟨(hi₃ hx.1).1, hx.2⟩, ⟨(hi₃ hx.1).2, hx.2⟩⟩⟩ }
  let B2 := hisB2.filterBasis
  have hB2_ne : B2.filter.NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have hempty : (∅ : Set V) ∈ B2.filter := by rw [hbot]; exact Filter.mem_bot
    rcases B2.mem_filter_iff.mp hempty with ⟨_, ⟨i, -, rfl⟩, hsub⟩
    exact Set.not_nonempty_empty ((hA_ne i).mono hsub)
  have hU_cl : IsClosed (U.1 : Set V) := IsLinearlyCompact.isClosed_submodule U.2.2
  have hB2_aff : ∀ s ∈ B2, IsClosed s ∧ ∃ C : AffineSubspace K V, (C : Set V) = s := by
    rintro _ ⟨i, -, rfl⟩
    have heq_set : (A i : Set V) = (W i : Set V) ∩ ((v₀ + ·) '' (U.1 : Set V)) := by
      ext x
      simp only [A, AffineSubspace.coe_inf, Set.mem_inter_iff, SetLike.mem_coe,
        Submodule.mem_toAffineSubspace, AffineSubspace.mem_mk', vsub_eq_sub, Set.mem_image]
      exact ⟨fun ⟨hxW, hxU⟩ ↦ ⟨hxW, x - v₀, hxU, by abel_nf⟩,
        fun ⟨hxW, u, hu, hux⟩ ↦ ⟨hxW, by
          have hu' : x - v₀ = u := by rw [← hux]; abel_nf
          rwa [hu']⟩⟩
    rw [heq_set]
    exact ⟨(hW_cl i).inter ((Homeomorph.addLeft v₀).isClosedMap _ hU_cl), A i, heq_set⟩
  rcases hV.nonempty_sInter_of_filterBasis B2 hB2_ne hB2_aff with ⟨x, hx⟩
  have hx_bot : x ∈ ⨅ i, W i := by
    rw [Submodule.mem_iInf]
    intro i
    exact (hx (A i : Set V) ⟨i, trivial, rfl⟩).1
  rw [hW_bot, Submodule.mem_bot] at hx_bot
  subst hx_bot
  have hx_U : (0 : V) -ᵥ v₀ ∈ U.1 :=
    (hx (A (Classical.arbitrary ι) : Set V) ⟨Classical.arbitrary ι, trivial, rfl⟩).2
  rw [vsub_eq_sub, zero_sub] at hx_U
  have hv₀U : v₀ ∈ U.1 := by simpa using U.1.neg_mem hx_U
  exact hq0 ((Submodule.Quotient.mk_eq_zero U.1).mpr hv₀U)

end EntropyProperties

end Papers.arxiv_1809_02144

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Dosi, "Separable morphisms of operator
   Hilbert systems, Pietsch factorizations and entanglement breaking maps", arXiv:1811.01170,
   https://arxiv.org/abs/1811.01170. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_01170.QuantumDuality
public import Mathlib.Analysis.LocallyConvex.WeakDual

/-!
# Weak Quantum Topology (Section 2.1)

Formalization of dual pairs, the weak quantum topology `s(V, W)`, and uniqueness of the weak
quantum topology (`\label{tdos}`) from Section 2.1 (`\label{subsecDD}`) of Anar Dosi's paper
*Separable morphisms of operator Hilbert systems, Pietsch factorizations and entanglement breaking
maps* (`arXiv:1811.01170`).

## Main declarations

* `Papers.«arxiv-1811.01170».IsDualPair`: separating bilinear pairing `(V, W)`.
* `Papers.«arxiv-1811.01170».weakQuantumSeminorm`, `weakQuantumSeminormFamily`,
  `weakQuantumTopology`: seminorms `p_w(v) = ‖⟪v, w⟫‖` and weak quantum topology `s(V, W)`.
* `Papers.«arxiv-1811.01170».MatrixSeminorm`, `weakQuantumMatrixSeminorm`, `tdos`,
  `weakQuantumTopology_eq_pi`, `tdos_unique`: uniqueness of the weak quantum topology
  (`s(V, W)|_{M_m(V)} = σ(V, W)^{m²}`).

## Source correspondence

* `main.tex`, Section 2.1 (lines 256–362): `\label{tdos}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1811_01170

open scoped ComplexOrder Matrix MatrixOrder Topology Papers.arxiv_1811_01170

noncomputable section

/-- Dual pair predicate: the pairing `pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ` separates points in both
arguments. -/
def IsDualPair {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) : Prop :=
  (∀ v : V, (∀ w : W, pair v w = 0) → v = 0) ∧
  (∀ w : W, (∀ v : V, pair v w = 0) → w = 0)

/-- The weak-quantum matrix seminorm `p_w(v) = ‖⟪v, w⟫‖` at matrix level `m`, for a dual pair
`(V, W)` and `w : Matrix (Fin n) (Fin n) W`. -/
def weakQuantumSeminorm {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    {n : ℕ} (w : Matrix (Fin n) (Fin n) W) (m : ℕ) :
    Seminorm ℂ (Matrix (Fin m) (Fin m) V) where
  toFun v := Matrix.l2OpNorm (matrixPairingProd pair v w)
  map_zero' := by
    have h0 : matrixPairingProd pair (0 : Matrix (Fin m) (Fin m) V) w = 0 := by
      ext ⟨i, s⟩ ⟨j, t⟩; simp
    rw [h0, Matrix.l2OpNorm_zero]
  add_le' v₁ v₂ := by
    have hadd : matrixPairingProd pair (v₁ + v₂) w =
        matrixPairingProd pair v₁ w + matrixPairingProd pair v₂ w := by
      ext ⟨i, s⟩ ⟨j, t⟩; simp
    rw [hadd]
    exact Matrix.l2OpNorm_add_le _ _
  neg' v := by
    have hneg : matrixPairingProd pair (-v) w = -matrixPairingProd pair v w := by
      ext ⟨i, s⟩ ⟨j, t⟩; simp
    rw [hneg, Matrix.l2OpNorm_neg]
  smul' c v := by
    have hsm : matrixPairingProd pair (c • v) w = c • matrixPairingProd pair v w := by
      ext ⟨i, s⟩ ⟨j, t⟩; simp
    rw [hsm, Matrix.l2OpNorm_smul]

@[simp, grind =]
theorem weakQuantumSeminorm_apply {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    {n m : ℕ} (w : Matrix (Fin n) (Fin n) W) (v : Matrix (Fin m) (Fin m) V) :
    weakQuantumSeminorm pair w m v = Matrix.l2OpNorm (matrixPairingProd pair v w) := rfl

/-- Indexed family of weak-quantum matrix seminorms at level `m`, indexed by `(n, w)`. -/
def weakQuantumSeminormFamily {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (m : ℕ) :
    (Σ n : ℕ, Matrix (Fin n) (Fin n) W) → Seminorm ℂ (Matrix (Fin m) (Fin m) V) :=
  fun ⟨_, w⟩ ↦ weakQuantumSeminorm pair w m

/-- The weak quantum topology `s(V, W)` at matrix level `m`, defined by the family
`{p_w : w ∈ M(W)}`. -/
@[instance_reducible]
def weakQuantumTopology {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (m : ℕ) :
    TopologicalSpace (Matrix (Fin m) (Fin m) V) :=
  (SeminormFamily.moduleFilterBasis (weakQuantumSeminormFamily pair m)).topology

/-- A matrix seminorm on `V` is a sequence of seminorms `level m` on `M_m(V)` satisfying Ruan's
contraction axiom `p_n(α x β) ≤ ‖α‖ p_m(x) ‖β‖` and block direct-sum axiom
`p_{m+n}(x ⊕ y) = max(p_m(x), p_n(y))`. -/
structure MatrixSeminorm (V : Type*) [AddCommGroup V] [Module ℂ V] where
  /-- Level-`m` seminorm values. -/
  level : ∀ m : ℕ, Seminorm ℂ (Matrix (Fin m) (Fin m) V)
  /-- Bimodule contraction bound `p_n(α x β) ≤ ‖α‖ * p_m(x) * ‖β‖`. -/
  bimodule_le : ∀ {m n : ℕ} (α : Matrix (Fin n) (Fin m) ℂ) (x : Matrix (Fin m) (Fin m) V)
    (β : Matrix (Fin m) (Fin n) ℂ),
    level n (Matrix.opBimodule α x β) ≤ Matrix.l2OpNorm α * level m x * Matrix.l2OpNorm β
  /-- Direct sum property `p_{m+n}(x ⊕ y) = max(p_m(x), p_n(y))`. -/
  blockDiag_eq : ∀ {m n : ℕ} (x : Matrix (Fin m) (Fin m) V) (y : Matrix (Fin n) (Fin n) V),
    level (m + n) (Matrix.finBlockDiag x y) = max (level m x) (level n y)

/-- `weakQuantumSeminorm` satisfies the `MatrixSeminorm` axioms (`R_1` and `R_2`). -/
def weakQuantumMatrixSeminorm {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) {n : ℕ}
    (w : Matrix (Fin n) (Fin n) W) : MatrixSeminorm V where
  level := weakQuantumSeminorm pair w
  bimodule_le {m k} α x β := by
    rw [weakQuantumSeminorm_apply, weakQuantumSeminorm_apply, matrixPairingProd_opBimodule_left]
    refine (Matrix.l2OpNorm_mul_le _ _).trans ?_
    refine mul_le_mul ((Matrix.l2OpNorm_mul_le _ _).trans ?_)
      (l2OpNorm_kronecker_one_le β) (Matrix.l2OpNorm_nonneg _)
      (mul_nonneg (Matrix.l2OpNorm_nonneg _) (Matrix.l2OpNorm_nonneg _))
    exact mul_le_mul_of_nonneg_right (l2OpNorm_kronecker_one_le α) (Matrix.l2OpNorm_nonneg _)
  blockDiag_eq {m₁ m₂} x y := by
    rw [weakQuantumSeminorm_apply, weakQuantumSeminorm_apply, weakQuantumSeminorm_apply]
    let e : (Fin m₁ ⊕ Fin m₂) × Fin n ≃ Fin (m₁ * n) ⊕ Fin (m₂ * n) :=
      (Equiv.sumProdDistrib (Fin m₁) (Fin m₂) (Fin n)).trans
        (Equiv.sumCongr finProdFinEquiv finProdFinEquiv)
    let e' : Fin (m₁ + m₂) × Fin n ≃ Fin (m₁ * n) ⊕ Fin (m₂ * n) :=
      (Equiv.prodCongr (finSumFinEquiv (m := m₁) (n := m₂)).symm (Equiv.refl (Fin n))).trans e
    have hbd : matrixPairingProd pair (Matrix.finBlockDiag x y) w =
        Matrix.reindex e'.symm e'.symm
          (Matrix.fromBlocks (matrixPairing pair x w) 0 0 (matrixPairing pair y w)) := by
      ext ⟨i, s⟩ ⟨j, t⟩
      refine Fin.addCases
        (fun i₁ ↦ Fin.addCases
          (fun j₁ ↦ by simp [e', e, matrixPairingProd_apply, matrixPairing_finProdFinEquiv])
          (fun j₂ ↦ by simp [e', e, matrixPairingProd_apply]) j)
        (fun i₂ ↦ Fin.addCases
          (fun j₁ ↦ by simp [e', e, matrixPairingProd_apply])
          (fun j₂ ↦ by simp [e', e, matrixPairingProd_apply, matrixPairing_finProdFinEquiv]) j) i
    rw [hbd, Matrix.l2OpNorm_reindex, Matrix.l2OpNorm_fromBlocks_zero,
      l2OpNorm_matrixPairing_eq, l2OpNorm_matrixPairing_eq]

/-- Each entry of a matrix `x` is bounded in level-`1` seminorm by `p.level m x`. -/
theorem MatrixSeminorm.entry_le_level {V : Type*} [AddCommGroup V] [Module ℂ V]
    (p : MatrixSeminorm V) {m : ℕ} (x : Matrix (Fin m) (Fin m) V) (i j : Fin m) :
    p.level 1 (Matrix.of fun _ _ ↦ x i j) ≤ p.level m x := by
  let α : Matrix (Fin 1) (Fin m) ℂ := Matrix.of fun _ k ↦ if k = i then 1 else 0
  let β : Matrix (Fin m) (Fin 1) ℂ := Matrix.of fun l _ ↦ if l = j then 1 else 0
  have hsingle : Matrix.opBimodule α x β = Matrix.of fun (_ _ : Fin 1) ↦ x i j := by
    ext _ _
    simp only [Matrix.opBimodule_apply, Matrix.of_apply, α, β]
    rw [Finset.sum_eq_single i (fun k _ hk ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hk])
        (fun h ↦ False.elim (h (Finset.mem_univ i))),
      Finset.sum_eq_single j (fun l _ hl ↦ by simp [hl])
        (fun h ↦ False.elim (h (Finset.mem_univ j)))]
    simp
  have hα : Matrix.l2OpNorm α ≤ 1 := by
    have hαT : α * αᴴ = 1 := by
      ext a b; fin_cases a; fin_cases b; simp [α, Matrix.mul_apply]
    have hαT' : (αᴴ)ᴴ * αᴴ = 1 := by simpa using hαT
    rw [← Matrix.l2OpNorm_conjTranspose]
    exact Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self hαT'
  have hβ : Matrix.l2OpNorm β ≤ 1 := by
    have hβT : βᴴ * β = 1 := by
      ext a b; fin_cases a; fin_cases b; simp [β, Matrix.mul_apply]
    exact Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self hβT
  rw [← hsingle]
  calc p.level 1 (Matrix.opBimodule α x β)
      ≤ Matrix.l2OpNorm α * p.level m x * Matrix.l2OpNorm β := p.bimodule_le α x β
    _ ≤ 1 * p.level m x * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_right hα (apply_nonneg (p.level m) x))
        hβ (Matrix.l2OpNorm_nonneg _) (mul_nonneg zero_le_one (apply_nonneg (p.level m) x))
    _ = p.level m x := by ring

/-- `p.level m x` is bounded above by the sum of level-`1` seminorms of its entries. -/
theorem MatrixSeminorm.level_le_sum_entries {V : Type*} [AddCommGroup V] [Module ℂ V]
    (p : MatrixSeminorm V) {m : ℕ} (x : Matrix (Fin m) (Fin m) V) :
    p.level m x ≤ ∑ i : Fin m, ∑ j : Fin m, p.level 1 (Matrix.of fun _ _ ↦ x i j) := by
  have hx : x = ∑ i : Fin m, ∑ j : Fin m, Matrix.single i j (x i j) :=
    Matrix.matrix_eq_sum_single x
  conv_lhs => rw [hx]
  have hsum_le : ∀ (s : Finset (Fin m)) (g : Fin m → Matrix (Fin m) (Fin m) V),
      p.level m (∑ k ∈ s, g k) ≤ ∑ k ∈ s, p.level m (g k) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (map_add_le_add (p.level m) (g a) (∑ k ∈ s, g k)).trans
        (add_le_add_right ih _)
  refine (hsum_le Finset.univ fun i ↦ ∑ j : Fin m, Matrix.single i j (x i j)).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (hsum_le Finset.univ fun j ↦ Matrix.single i j (x i j)).trans
    (Finset.sum_le_sum fun j _ ↦ ?_)
  let α : Matrix (Fin m) (Fin 1) ℂ := Matrix.of fun k _ ↦ if k = i then 1 else 0
  let β : Matrix (Fin 1) (Fin m) ℂ := Matrix.of fun _ l ↦ if l = j then 1 else 0
  have hsingle : Matrix.opBimodule α (Matrix.of fun (_ _ : Fin 1) ↦ x i j) β =
      Matrix.single i j (x i j) := by
    ext k l
    simp only [Matrix.opBimodule_apply, Matrix.of_apply, Matrix.single_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, α, β]
    by_cases hk : k = i <;> by_cases hl : l = j
    · simp [hk, hl]
    · simp [hk, hl, Ne.symm hl]
    · simp [hk, hl, Ne.symm hk]
    · simp [hk, hl, Ne.symm hk, Ne.symm hl]
  have hα : Matrix.l2OpNorm α ≤ 1 := by
    have hαT : αᴴ * α = 1 := by
      ext a b; fin_cases a; fin_cases b; simp [α, Matrix.mul_apply]
    exact Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self hαT
  have hβ : Matrix.l2OpNorm β ≤ 1 := by
    have hβT : β * βᴴ = 1 := by
      ext a b; fin_cases a; fin_cases b; simp [β, Matrix.mul_apply]
    have hβT' : (βᴴ)ᴴ * βᴴ = 1 := by simpa using hβT
    rw [← Matrix.l2OpNorm_conjTranspose]
    exact Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self hβT'
  rw [← hsingle]
  calc p.level m (Matrix.opBimodule α (Matrix.of fun _ _ ↦ x i j) β)
      ≤ Matrix.l2OpNorm α * p.level 1 (Matrix.of fun _ _ ↦ x i j) * Matrix.l2OpNorm β :=
        p.bimodule_le α _ β
    _ ≤ 1 * p.level 1 (Matrix.of fun _ _ ↦ x i j) * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_right hα (apply_nonneg (p.level 1) _))
        hβ (Matrix.l2OpNorm_nonneg _) (mul_nonneg zero_le_one (apply_nonneg (p.level 1) _))
    _ = p.level 1 (Matrix.of fun _ _ ↦ x i j) := by ring

private lemma eq_topologicalSpace_of_nhds_zero_eq {G : Type*} [AddGroup G]
    (t₁ t₂ : TopologicalSpace G)
    (h₁ : @IsTopologicalAddGroup G t₁ _) (h₂ : @IsTopologicalAddGroup G t₂ _)
    (hle₁ : ∀ U : Set G, U ∈ @nhds G t₁ 0 → U ∈ @nhds G t₂ 0)
    (hle₂ : ∀ U : Set G, U ∈ @nhds G t₂ 0 → U ∈ @nhds G t₁ 0) :
    t₁ = t₂ := by
  refine @IsTopologicalAddGroup.ext G _ t₁ t₂ h₁ h₂ ?_
  exact le_antisymm (Filter.le_def.mpr hle₂) (Filter.le_def.mpr hle₁)

/-- **Theorem `\label{tdos}` (Uniqueness of the weak quantum topology)**:
For any dual pair `(V, W)` with bilinear pairing `pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ`, if a family of
matrix seminorms `P : ι → MatrixSeminorm V` quantizes the weak topology `σ(V, W)` at level `1`
(i.e. its level-`1` topology coincides with `WeakBilin pair` under `V ≃ Matrix (Fin 1) (Fin 1) V`),
then for every `m : ℕ`, the level-`m` topology generated by `P` equals the product topology
`(WeakBilin pair)^{m²}`. -/
theorem tdos {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    {ι : Type*} (P : ι → MatrixSeminorm V)
    (h1 : let e₁ : Matrix (Fin 1) (Fin 1) V ≃ₗ[ℂ] WeakBilin pair :=
            { toFun := fun x ↦ (x 0 0 : WeakBilin pair)
              invFun := fun v ↦ Matrix.of fun _ _ ↦ (v : V)
              left_inv := fun x ↦ by ext i j; fin_cases i; fin_cases j; rfl
              right_inv := fun _ ↦ rfl
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          (SeminormFamily.moduleFilterBasis (fun α ↦ (P α).level 1)).topology =
            TopologicalSpace.induced e₁ (inferInstance : TopologicalSpace (WeakBilin pair)))
    (m : ℕ) :
    (SeminormFamily.moduleFilterBasis (fun α ↦ (P α).level m)).topology =
      inferInstanceAs (TopologicalSpace (Matrix (Fin m) (Fin m) (WeakBilin pair))) := by
  let t₁ : TopologicalSpace (Matrix (Fin 1) (Fin 1) V) :=
    (SeminormFamily.moduleFilterBasis (fun α ↦ (P α).level 1)).topology
  have hwm1 : @WithSeminorms ℂ (Matrix (Fin 1) (Fin 1) V) ι _ _ _
      (fun α ↦ (P α).level 1) t₁ := ⟨rfl⟩
  let tₘ : TopologicalSpace (Matrix (Fin m) (Fin m) V) :=
    (SeminormFamily.moduleFilterBasis (fun α ↦ (P α).level m)).topology
  have hwmm : @WithSeminorms ℂ (Matrix (Fin m) (Fin m) V) ι _ _ _
      (fun α ↦ (P α).level m) tₘ := ⟨rfl⟩
  let e₁ : Matrix (Fin 1) (Fin 1) V ≃ₗ[ℂ] WeakBilin pair :=
    { toFun := fun x ↦ (x 0 0 : WeakBilin pair)
      invFun := fun v ↦ Matrix.of fun _ _ ↦ (v : V)
      left_inv := fun x ↦ by ext i j; fin_cases i; fin_cases j; rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let t_pi : TopologicalSpace (Matrix (Fin m) (Fin m) V) :=
    inferInstanceAs (TopologicalSpace (Matrix (Fin m) (Fin m) (WeakBilin pair)))
  have h1' : t₁ = TopologicalSpace.induced e₁ (inferInstance : TopologicalSpace (WeakBilin pair)) :=
    h1
  have hgrp_m : @IsTopologicalAddGroup (Matrix (Fin m) (Fin m) V) tₘ _ :=
    @WithSeminorms.isTopologicalAddGroup ℂ (Matrix (Fin m) (Fin m) V) ι _ _ _
      tₘ (fun α ↦ (P α).level m) hwmm
  have hgrp_pi : @IsTopologicalAddGroup (Matrix (Fin m) (Fin m) V) t_pi _ :=
    inferInstanceAs (IsTopologicalAddGroup (Matrix (Fin m) (Fin m) (WeakBilin pair)))
  refine eq_topologicalSpace_of_nhds_zero_eq tₘ t_pi hgrp_m hgrp_pi ?_ ?_
  · intro U hU
    change U ∈ @nhds (Matrix (Fin m) (Fin m) (WeakBilin pair)) inferInstance 0
    obtain ⟨⟨s, r⟩, hr, hsU⟩ :=
      (@WithSeminorms.hasBasis_zero_ball ℂ (Matrix (Fin m) (Fin m) V) ι _ _ _
        tₘ (fun α ↦ (P α).level m) hwmm).mem_iff.mp hU
    have hr' : 0 < r := hr
    have hmem_pi :
        ((s.sup fun α ↦ (P α).level 1).ball 0 (r / (m * m + 1))) ∈
          @nhds (Matrix (Fin 1) (Fin 1) V) t₁ 0 :=
      (@WithSeminorms.hasBasis_zero_ball ℂ (Matrix (Fin 1) (Fin 1) V) ι _ _ _
        t₁ (fun α ↦ (P α).level 1) hwm1).mem_of_mem (i := (s, r / (m * m + 1)))
        (by positivity)
    have hpre :
        {v : WeakBilin pair | (s.sup fun α ↦ (P α).level 1)
            (Matrix.of fun _ _ ↦ (v : V)) < r / (m * m + 1)} ∈
          𝓝 (0 : WeakBilin pair) := by
      have hm1 : ((s.sup fun α ↦ (P α).level 1).ball 0 (r / (m * m + 1))) ∈
          @nhds (Matrix (Fin 1) (Fin 1) V)
            (TopologicalSpace.induced e₁ (inferInstance : TopologicalSpace (WeakBilin pair))) 0 :=
        h1' ▸ hmem_pi
      have hm1' := (mem_nhds_induced (T := (inferInstance : TopologicalSpace (WeakBilin pair)))
        e₁ 0 _).mp hm1
      obtain ⟨V₀, hV₀, hV₀sub⟩ := hm1'
      refine Filter.mem_of_superset hV₀ fun v hv ↦ ?_
      have hmem : e₁.symm v ∈ (s.sup fun α ↦ (P α).level 1).ball 0 (r / (m * m + 1)) :=
        hV₀sub (by simpa [e₁] using hv)
      rw [Seminorm.mem_ball_zero] at hmem
      exact hmem
    have hprod : {x : Matrix (Fin m) (Fin m) (WeakBilin pair) |
        ∀ i j : Fin m, (s.sup fun α ↦ (P α).level 1)
          (Matrix.of fun _ _ ↦ (x i j : V)) < r / (m * m + 1)} ∈
        𝓝 (0 : Matrix (Fin m) (Fin m) (WeakBilin pair)) := by
      change {x : Fin m → Fin m → WeakBilin pair |
          ∀ i j : Fin m, (s.sup fun α ↦ (P α).level 1)
            (Matrix.of fun _ _ ↦ (x i j : V)) < r / (m * m + 1)} ∈
          @nhds (Fin m → Fin m → WeakBilin pair) inferInstance 0
      rw [nhds_pi]
      refine Filter.mem_pi'.mpr ⟨Finset.univ, fun _ ↦ {row : Fin m → WeakBilin pair |
          ∀ j : Fin m, (s.sup fun α ↦ (P α).level 1)
            (Matrix.of fun _ _ ↦ (row j : V)) < r / (m * m + 1)},
        fun _ ↦ ?_, fun x hx i j ↦ hx i (Finset.mem_univ _) j⟩
      change {row : Fin m → WeakBilin pair |
          ∀ j : Fin m, (s.sup fun α ↦ (P α).level 1)
            (Matrix.of fun _ _ ↦ (row j : V)) < r / (m * m + 1)} ∈
          @nhds (Fin m → WeakBilin pair) inferInstance 0
      rw [nhds_pi]
      exact Filter.mem_pi'.mpr ⟨Finset.univ, fun _ ↦
          {v : WeakBilin pair | (s.sup fun α ↦ (P α).level 1)
            (Matrix.of fun _ _ ↦ (v : V)) < r / (m * m + 1)},
        fun _ ↦ hpre, fun row hrow j ↦ hrow j (Finset.mem_univ _)⟩
    refine Filter.mem_of_superset hprod fun x hx ↦ hsU ?_
    let x' : Matrix (Fin m) (Fin m) V := x
    change x' ∈ ((s.sup fun α ↦ (P α).level m).ball 0 r)
    rw [Seminorm.mem_ball_zero]
    refine Seminorm.finset_sup_apply_lt hr' fun α hα ↦ ?_
    have hsum := (P α).level_le_sum_entries x'
    refine hsum.trans_lt ?_
    have hbound : ∀ i j : Fin m,
        (P α).level 1 (Matrix.of fun _ _ ↦ x i j) < r / (m * m + 1) := fun i j ↦
      (Seminorm.le_finset_sup_apply hα).trans_lt (hx i j)
    calc ∑ i : Fin m, ∑ j : Fin m, (P α).level 1 (Matrix.of fun _ _ ↦ x i j)
        ≤ ∑ _i : Fin m, ∑ _j : Fin m, (r / (m * m + 1)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (hbound i j).le
      _ = (m : ℝ) * (m : ℝ) * (r / (m * m + 1)) := by simp [mul_assoc]
      _ < r := by
          have hpos : (0 : ℝ) < (m : ℝ) * m + 1 := by positivity
          rw [mul_div_assoc', div_lt_iff₀ hpos]
          nlinarith
  · intro U hU
    change U ∈ @nhds (Fin m → Fin m → WeakBilin pair) inferInstance 0 at hU
    rw [nhds_pi] at hU
    obtain ⟨I, f, hf, hfsub⟩ := Filter.mem_pi'.mp hU
    have hf_entry : ∀ i : Fin m, ∃ s_i : Finset (Fin m), ∃ g_i : Fin m → Set (WeakBilin pair),
        (∀ j ∈ s_i, g_i j ∈ 𝓝 (0 : WeakBilin pair)) ∧
        {row : Fin m → WeakBilin pair | ∀ j ∈ s_i, row j ∈ g_i j} ⊆ f i := by
      intro i
      have hfi : f i ∈ @nhds (Fin m → WeakBilin pair) inferInstance 0 := hf i
      rw [nhds_pi] at hfi
      obtain ⟨s_i, g_i, hg_i, hg_sub⟩ := Filter.mem_pi'.mp hfi
      exact ⟨s_i, g_i, fun j hj ↦ hg_i j, fun row hrow ↦ hg_sub fun j hj ↦ hrow j hj⟩
    choose s_i g_i hg_mem hg_sub using hf_entry
    have hball_entry : ∀ i j : Fin m, j ∈ s_i i →
        ∃ S_ij : Finset ι, ∃ r_ij : ℝ, 0 < r_ij ∧
          ∀ v : V, (S_ij.sup fun α ↦ (P α).level 1) (Matrix.of fun _ _ ↦ v) < r_ij →
            (v : WeakBilin pair) ∈ g_i i j := by
      intro i j hj
      have hpre : e₁ ⁻¹' g_i i j ∈ @nhds (Matrix (Fin 1) (Fin 1) V) t₁ 0 := by
        rw [h1']
        exact (mem_nhds_induced (T := (inferInstance : TopologicalSpace (WeakBilin pair)))
          e₁ 0 _).mpr ⟨g_i i j, hg_mem i j hj, Set.Subset.rfl⟩
      obtain ⟨⟨S_ij, r_ij⟩, hr_ij, hsub⟩ :=
        (@WithSeminorms.hasBasis_zero_ball ℂ (Matrix (Fin 1) (Fin 1) V) ι _ _ _
          t₁ (fun α ↦ (P α).level 1) hwm1).mem_iff.mp hpre
      refine ⟨S_ij, r_ij, hr_ij, fun v hv ↦ hsub (a := Matrix.of fun _ _ ↦ v) ?_⟩
      simpa [Seminorm.mem_ball_zero] using hv
    classical
    let S : Finset ι := Finset.biUnion Finset.univ fun i ↦
      Finset.biUnion (s_i i) fun j ↦
        if hj : j ∈ s_i i then (hball_entry i j hj).choose else ∅
    have hr_pos : ∃ r : ℝ, 0 < r ∧
        ∀ i : Fin m, ∀ j : Fin m, ∀ hj : j ∈ s_i i,
          r ≤ (hball_entry i j hj).choose_spec.choose := by
      let pairs : Finset (Fin m × Fin m) :=
        (Finset.univ.product Finset.univ).filter fun p ↦ p.2 ∈ s_i p.1
      rcases pairs.eq_empty_or_nonempty with hpempty | hpne
      · refine ⟨1, zero_lt_one, fun i j hj ↦ ?_⟩
        exfalso
        have hmem : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hj⟩
        rw [hpempty] at hmem
        exact Finset.notMem_empty _ hmem
      · refine ⟨pairs.inf' hpne (fun p ↦ if hp : p.2 ∈ s_i p.1 then
            (hball_entry p.1 p.2 hp).choose_spec.choose else 1), ?_, ?_⟩
        · rw [Finset.lt_inf'_iff]
          rintro ⟨i, j⟩ hp
          have hj : j ∈ s_i i := (Finset.mem_filter.mp hp).2
          simpa [hj] using (hball_entry i j hj).choose_spec.choose_spec.1
        · intro i j hj
          have hmem : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hj⟩
          rw [Finset.inf'_le_iff]
          exact ⟨(i, j), hmem, by simp [hj]⟩
    obtain ⟨r, hr, hr_le⟩ := hr_pos
    refine Filter.mem_of_superset
      ((@WithSeminorms.hasBasis_zero_ball ℂ (Matrix (Fin m) (Fin m) V) ι _ _ _
        tₘ (fun α ↦ (P α).level m) hwmm).mem_of_mem (i := (S, r)) hr)
      fun x hx ↦ hfsub fun i _ ↦ hg_sub i fun j hj ↦ ?_
    have hspec := (hball_entry i j hj).choose_spec.choose_spec.2
    refine hspec (x i j) ?_
    refine Seminorm.finset_sup_apply_lt (hball_entry i j hj).choose_spec.choose_spec.1 ?_
    intro α hα
    have hαS : α ∈ S := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨j, hj, by simpa [hj] using hα⟩⟩
    have hx' : (S.sup fun α ↦ (P α).level m) x < r := by simpa [Seminorm.mem_ball_zero] using hx
    exact ((P α).entry_le_level x i j).trans_lt
      (((Seminorm.le_finset_sup_apply hαS).trans_lt hx').trans_le (hr_le i j hj))

/-- Specifically, `weakQuantumTopology pair m` coincides with the product topology
`(WeakBilin pair)^{m²}` on `Matrix (Fin m) (Fin m) V` for every `m : ℕ`. -/
theorem weakQuantumTopology_eq_pi {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (m : ℕ) :
    weakQuantumTopology pair m =
      inferInstanceAs (TopologicalSpace (Matrix (Fin m) (Fin m) (WeakBilin pair))) := by
  let P : (Σ n : ℕ, Matrix (Fin n) (Fin n) W) → MatrixSeminorm V :=
    fun ⟨_, w⟩ ↦ weakQuantumMatrixSeminorm pair w
  have hlevel : ∀ k : ℕ, (fun α ↦ (P α).level k) = weakQuantumSeminormFamily pair k :=
    fun _ ↦ rfl
  rw [weakQuantumTopology, ← hlevel m]
  refine tdos pair P ?_ m
  let e₁ : Matrix (Fin 1) (Fin 1) V ≃ₗ[ℂ] WeakBilin pair :=
    { toFun := fun x ↦ (x 0 0 : WeakBilin pair)
      invFun := fun v ↦ Matrix.of fun _ _ ↦ (v : V)
      left_inv := fun x ↦ by ext i j; fin_cases i; fin_cases j; rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let t₁ : TopologicalSpace (Matrix (Fin 1) (Fin 1) V) :=
    (SeminormFamily.moduleFilterBasis (fun α ↦ (P α).level 1)).topology
  have hwm1 : @WithSeminorms ℂ (Matrix (Fin 1) (Fin 1) V) _ _ _ _
      (fun α ↦ (P α).level 1) t₁ := ⟨rfl⟩
  let t₂ : TopologicalSpace (Matrix (Fin 1) (Fin 1) V) :=
    TopologicalSpace.induced e₁ (inferInstance : TopologicalSpace (WeakBilin pair))
  have hgrp₁ : @IsTopologicalAddGroup (Matrix (Fin 1) (Fin 1) V) t₁ _ :=
    @WithSeminorms.isTopologicalAddGroup ℂ (Matrix (Fin 1) (Fin 1) V) _ _ _ _
      t₁ (fun α ↦ (P α).level 1) hwm1
  have hgrp₂ : @IsTopologicalAddGroup (Matrix (Fin 1) (Fin 1) V) t₂ _ :=
    let _ : TopologicalSpace (Matrix (Fin 1) (Fin 1) V) := t₂
    isTopologicalAddGroup_induced e₁.toAddMonoidHom
  refine eq_topologicalSpace_of_nhds_zero_eq t₁ t₂ hgrp₁ hgrp₂ ?_ ?_
  · intro U hU
    change U ∈ @nhds (Matrix (Fin 1) (Fin 1) V) t₂ 0
    rw [mem_nhds_induced (T := (inferInstance : TopologicalSpace (WeakBilin pair))) e₁ 0 U]
    obtain ⟨⟨s, r⟩, hr, hsU⟩ :=
      (@WithSeminorms.hasBasis_zero_ball ℂ (Matrix (Fin 1) (Fin 1) V) _ _ _ _
        t₁ (fun α ↦ (P α).level 1) hwm1).mem_iff.mp hU
    have hr' : 0 < r := hr
    have hmem_wb : ∀ (p : Σ n : ℕ, Matrix (Fin n) (Fin n) W),
        {v : WeakBilin pair |
          weakQuantumSeminorm pair p.2 1 (Matrix.of fun _ _ ↦ (v : V)) < r} ∈
          𝓝 (0 : WeakBilin pair) := fun ⟨n, w⟩ ↦ by
      classical
      have hwb := (pair.weakBilin_withSeminorms).hasBasis_zero_ball
      let S : Finset W := (Finset.univ.product Finset.univ).image fun p ↦ w p.1 p.2
      have hball := hwb.mem_of_mem (i := (S, r / (2 * ((n : ℝ) * n + 1)))) (by positivity)
      refine Filter.mem_of_superset hball fun v hv ↦ ?_
      rw [Seminorm.mem_ball_zero] at hv
      have hle : weakQuantumSeminorm pair w 1 (Matrix.of fun _ _ ↦ (v : V)) ≤ r / 2 := by
        rw [weakQuantumSeminorm_apply,
          l2OpNorm_matrixPairingProd_le_iff pair (Matrix.of fun _ _ ↦ (v : V))
            w (by positivity)]
        intro ξ η hξ hη
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        have hterm : ∀ s t : Fin n,
            ‖star (η (0, s)) * pair (v : V) (w s t) * ξ (0, t)‖ ≤
              r / (2 * ((n : ℝ) * n + 1)) := fun s t ↦ by
          have haS : w s t ∈ S := Finset.mem_image.mpr ⟨(s, t), Finset.mem_univ _, rfl⟩
          have hpair_lt : ‖pair (v : V) (w s t)‖ <
              r / (2 * ((n : ℝ) * n + 1)) :=
            (Seminorm.le_finset_sup_apply (p := pair.toSeminormFamily) haS (x := v)).trans_lt hv
          have hη_le : ‖star (η (0, s))‖ ≤ 1 := by
            rw [norm_star]; exact (PiLp.norm_apply_le η (0, s)).trans hη
          have hξ_le : ‖ξ (0, t)‖ ≤ 1 := (PiLp.norm_apply_le ξ (0, t)).trans hξ
          calc ‖star (η (0, s)) * pair (v : V) (w s t) * ξ (0, t)‖
              = ‖star (η (0, s))‖ * ‖pair (v : V) (w s t)‖ * ‖ξ (0, t)‖ := by simp
            _ ≤ 1 * (r / (2 * ((n : ℝ) * n + 1))) * 1 := mul_le_mul
                (mul_le_mul hη_le hpair_lt.le (norm_nonneg _) zero_le_one)
                hξ_le (norm_nonneg _) (mul_nonneg zero_le_one (by positivity))
            _ = r / (2 * ((n : ℝ) * n + 1)) := by ring
        calc ‖∑ s : Fin n, ∑ t : Fin n,
                star (η (0, s)) * pair (v : V) (w s t) * ξ (0, t)‖
            ≤ ∑ s : Fin n, ‖∑ t : Fin n,
                star (η (0, s)) * pair (v : V) (w s t) * ξ (0, t)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ s : Fin n, ∑ t : Fin n,
                ‖star (η (0, s)) * pair (v : V) (w s t) * ξ (0, t)‖ :=
              Finset.sum_le_sum fun s _ ↦ norm_sum_le _ _
          _ ≤ ∑ _s : Fin n, ∑ _t : Fin n, (r / (2 * ((n : ℝ) * n + 1))) :=
              Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ hterm s t
          _ = (n : ℝ) * n * (r / (2 * ((n : ℝ) * n + 1))) := by simp [mul_assoc]
          _ ≤ r / 2 := by
              have hpos : (0 : ℝ) < 2 * ((n : ℝ) * n + 1) := by positivity
              rw [mul_div_assoc', div_le_div_iff₀ hpos zero_lt_two]
              nlinarith
      exact hle.trans_lt (half_lt_self hr')
    have hinter : {v : WeakBilin pair |
        (s.sup fun α ↦ (P α).level 1) (Matrix.of fun _ _ ↦ (v : V)) < r} ∈
        𝓝 (0 : WeakBilin pair) := by
      have hfin : (⋂ p ∈ s, {v : WeakBilin pair |
          weakQuantumSeminorm pair p.2 1
            (Matrix.of fun _ _ ↦ (v : V)) < r}) ∈
          𝓝 (0 : WeakBilin pair) :=
        (Filter.biInter_mem s.finite_toSet).mpr fun p _ ↦ hmem_wb p
      refine Filter.mem_of_superset hfin fun v hv ↦ ?_
      refine Seminorm.finset_sup_apply_lt hr' fun p hp ↦ ?_
      exact Set.mem_iInter₂.mp hv p hp
    refine ⟨_, hinter, fun x hx ↦ hsU ?_⟩
    change x ∈ ((s.sup fun α ↦ (P α).level 1).ball 0 r)
    rw [Seminorm.mem_ball_zero]
    have heqx : Matrix.of (fun (_ _ : Fin 1) ↦ ((e₁ x : WeakBilin pair) : V)) = x := by
      ext i j; fin_cases i; fin_cases j; rfl
    rw [← heqx]
    exact hx
  · intro U hU
    change U ∈ @nhds (Matrix (Fin 1) (Fin 1) V) t₂ 0 at hU
    rw [mem_nhds_induced (T := (inferInstance : TopologicalSpace (WeakBilin pair))) e₁ 0 U] at hU
    obtain ⟨V₀, hV₀, hV₀sub⟩ := hU
    obtain ⟨⟨S, r⟩, hr, hSsub⟩ := (pair.weakBilin_withSeminorms).hasBasis_zero_ball.mem_iff.mp hV₀
    classical
    let s : Finset (Σ n : ℕ, Matrix (Fin n) (Fin n) W) :=
      S.image fun w ↦ ⟨1, Matrix.of fun _ _ ↦ w⟩
    refine Filter.mem_of_superset
      ((@WithSeminorms.hasBasis_zero_ball ℂ (Matrix (Fin 1) (Fin 1) V) _ _ _ _
        t₁ (fun α ↦ (P α).level 1) hwm1).mem_of_mem (i := (s, r)) hr)
      fun x hx ↦ hV₀sub (hSsub ?_)
    rw [Seminorm.mem_ball_zero] at hx ⊢
    refine Seminorm.finset_sup_apply_lt hr fun w hw ↦ ?_
    have hw' : (⟨1, Matrix.of fun _ _ ↦ w⟩ : Σ n : ℕ, Matrix (Fin n) (Fin n) W) ∈ s :=
      Finset.mem_image_of_mem _ hw
    have hlt := (Seminorm.le_finset_sup_apply hw').trans_lt hx
    have hnorm_eq : ‖pair ((e₁ x : WeakBilin pair) : V) w‖ ≤
        weakQuantumSeminorm pair (Matrix.of fun (_ _ : Fin 1) ↦ w) 1 x := by
      rw [weakQuantumSeminorm_apply]
      have h1 : pair ((e₁ x : WeakBilin pair) : V) w =
          matrixPairingProd pair x (Matrix.of fun (_ _ : Fin 1) ↦ w) (0, 0) (0, 0) := rfl
      rw [h1]
      exact Matrix.norm_entry_le_l2OpNorm _ _ _
    exact hnorm_eq.trans_lt hlt

/-- Any matrix-seminorm family `P` quantizing `WeakBilin pair` at level `1` generates the exact
same topology as `weakQuantumTopology pair m` at every matrix level `m`. -/
theorem tdos_unique {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    {ι : Type*} (P : ι → MatrixSeminorm V)
    (h1 : let e₁ : Matrix (Fin 1) (Fin 1) V ≃ₗ[ℂ] WeakBilin pair :=
            { toFun := fun x ↦ (x 0 0 : WeakBilin pair)
              invFun := fun v ↦ Matrix.of fun _ _ ↦ (v : V)
              left_inv := fun x ↦ by ext i j; fin_cases i; fin_cases j; rfl
              right_inv := fun _ ↦ rfl
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          (SeminormFamily.moduleFilterBasis (fun α ↦ (P α).level 1)).topology =
            TopologicalSpace.induced e₁ (inferInstance : TopologicalSpace (WeakBilin pair)))
    (m : ℕ) :
    (SeminormFamily.moduleFilterBasis (fun α ↦ (P α).level m)).topology =
      weakQuantumTopology pair m :=
  (tdos pair P h1 m).trans (weakQuantumTopology_eq_pi pair m).symm

end

end Papers.arxiv_1811_01170

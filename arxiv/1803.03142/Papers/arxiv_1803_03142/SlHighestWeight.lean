module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shavkat Ayupov, Karimbergen Kudaybergenov,
   "Local automorphisms on finite-dimensional Lie and Leibniz algebras", arXiv:1803.03142,
   https://arxiv.org/abs/1803.03142. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Lie.SpecialLinear.Parabolic
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Elementary Highest-Weight and `sl₂`-Chain Theory for `sl (Fin n) K`

Formalization of the finite-dimensional `sl (Fin n) K`-module representation-theoretic lemmas
over an algebraically closed field of characteristic zero used in §3 of Ayupov and Kudaybergenov,
*Local automorphisms on finite-dimensional Lie and Leibniz algebras* (`arXiv:1803.03142`,
standard Lean axioms):

- `principalPosDiag`, `exists_weightVector_diagonalCartan`, `sl_eq_sup_diagonalCartan_single`,
  `exists_highestWeightVector`,
- `sl2_triple_single`, `sl2_weight_descent_pow_eq_zero`, `sl2_weight_descent_eq_zero`,
- `highestWeight_ne_zero`, `highestWeight_principalPosDiag_eigenspace_eq_span`,
  `highestWeight_annihilator_eq_span`,
  `eq_zero_of_forall_diagonalCartan_of_forall_upper_lie_eq_zero`.
-/

public section

namespace Papers.arxiv_1803_03142

section HighestWeightTheory

open LieAlgebra.SpecialLinear

section PrincipalElement

/-- The Kostant principal diagonal element `diag(n - 1, n - 3, ..., 1 - n)` in `sl (Fin n) K`. -/
def principalPosDiag (n : ℕ) (K : Type*) [CommRing K] : sl (Fin n) K :=
  kostantPrincipalDiag n K

/-- Definitional equality unfolding `principalPosDiag`. -/
theorem principalPosDiag_def (n : ℕ) (K : Type*) [CommRing K] :
    principalPosDiag n K = kostantPrincipalDiag n K := by
  rfl

/-- Diagonal entries of `principalPosDiag n K`. -/
@[simp]
theorem principalPosDiag_apply_diag (n : ℕ) (K : Type*) [CommRing K] (i : Fin n) :
    (principalPosDiag n K).val i i = (n : K) - 1 - 2 * (i.val : K) :=
  kostantPrincipalDiag_apply_diag n i

/-- Off-diagonal entries of `principalPosDiag n K` vanish. -/
@[simp]
theorem principalPosDiag_apply_of_ne (n : ℕ) (K : Type*) [CommRing K]
    {i j : Fin n} (hij : i ≠ j) :
    (principalPosDiag n K).val i j = 0 :=
  kostantPrincipalDiag_apply_of_ne n hij

/-- `principalPosDiag n K` lies in the diagonal Cartan subalgebra of `sl (Fin n) K`. -/
theorem principalPosDiag_mem_diagonalCartan (n : ℕ) (K : Type*) [CommRing K] :
    principalPosDiag n K ∈ diagonalCartan (Fin n) K :=
  kostantPrincipalDiag_mem_diagonalCartan n

/-- Adjoint action of `principalPosDiag n K` on root vectors `single i j hij c`. -/
theorem lie_principalPosDiag_single (n : ℕ) (K : Type*) [CommRing K]
    {i j : Fin n} (hij : i ≠ j) (c : K) :
    ⁅principalPosDiag n K, single i j hij c⁆ =
      (2 * ((j.val : K) - (i.val : K))) • single i j hij c :=
  lie_kostantPrincipalDiag_single n hij c

end PrincipalElement

section WeightVectors

private theorem exists_weightVector_diagonalCartan_submodule
    {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    (M₀ : Submodule K V) (hM₀_ne : M₀ ≠ ⊥)
    (hM₀_inv : ∀ h : diagonalCartan (Fin n) K, ∀ w ∈ M₀, ⁅(h : sl (Fin n) K), w⁆ ∈ M₀) :
    ∃ (μ : diagonalCartan (Fin n) K →ₗ[K] K) (v : V),
      v ∈ M₀ ∧ v ≠ 0 ∧ ∀ h : diagonalCartan (Fin n) K, ⁅(h : sl (Fin n) K), v⁆ = μ h • v := by
  let d := Module.finrank K (diagonalCartan (Fin n) K)
  let b := Module.finBasis K (diagonalCartan (Fin n) K)
  have hclaim : ∀ (k : ℕ) (hk : k ≤ d),
      ∃ (W : Submodule K V) (f : Fin k → K),
        W ≤ M₀ ∧ W ≠ ⊥ ∧
        (∀ h : diagonalCartan (Fin n) K, ∀ w ∈ W, ⁅(h : sl (Fin n) K), w⁆ ∈ W) ∧
        ∀ (i : Fin k), ∀ w ∈ W,
          ⁅(b ⟨i.1, by omega⟩ : sl (Fin n) K), w⁆ = f i • w := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨M₀, Fin.elim0, le_rfl, hM₀_ne, hM₀_inv, fun i ↦ Fin.elim0 i⟩
    | succ k ih =>
      intro hk
      obtain ⟨W, f, hWM, hW_ne, hW_inv, hW_eig⟩ := ih (Nat.le_of_succ_le hk)
      let h₀ := b ⟨k, hk⟩
      let T : Module.End K W :=
        (LieModule.toEnd K (sl (Fin n) K) V (h₀ : sl (Fin n) K)).restrict (hW_inv h₀)
      have hW_nontriv : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW_ne
      obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
      obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := hc.exists_hasEigenvector
      let W' : Submodule K V := (T.eigenspace c).map W.subtype
      refine ⟨W', fun i ↦ if hi : i.1 < k then f ⟨i.1, hi⟩ else c, ?_, ?_, ?_, ?_⟩
      · exact (Submodule.map_subtype_le W _).trans hWM
      · rw [Submodule.ne_bot_iff]
        exact ⟨(w₀ : V), ⟨w₀, hw₀_mem, rfl⟩, fun h ↦ hw₀_ne (Subtype.ext h)⟩
      · rintro h _ ⟨u, hu, rfl⟩
        have hTu : ⁅(h₀ : sl (Fin n) K), (u : V)⁆ = c • (u : V) :=
          congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hu)
        let u' : W := ⟨⁅(h : sl (Fin n) K), (u : V)⁆, hW_inv h u u.2⟩
        have hu'_mem : u' ∈ T.eigenspace c := by
          rw [Module.End.mem_eigenspace_iff]
          apply Subtype.ext
          change ⁅(h₀ : sl (Fin n) K), ⁅(h : sl (Fin n) K), (u : V)⁆⁆ =
            c • ⁅(h : sl (Fin n) K), (u : V)⁆
          rw [leibniz_lie, lie_eq_zero_of_mem_diagonalCartan h₀.2 h.2, zero_lie, zero_add, hTu,
            lie_smul]
        exact ⟨u', hu'_mem, rfl⟩
      · rintro i w ⟨u, hu, rfl⟩
        dsimp only
        split_ifs with hi
        · exact hW_eig ⟨i.1, hi⟩ (u : V) u.2
        · have hi_lt : i.1 < k + 1 := i.isLt
          have hi_eq : i.1 = k := by omega
          have hik : (⟨i.1, by omega⟩ : Fin d) = ⟨k, hk⟩ := Fin.ext hi_eq
          have hTu : ⁅(h₀ : sl (Fin n) K), (u : V)⁆ = c • (u : V) :=
            congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hu)
          have hb : b ⟨i.1, by omega⟩ = h₀ := congrArg b hik
          simpa [hb] using hTu
  obtain ⟨W, f, hWM, hW_ne, _, hW_eig⟩ := hclaim d le_rfl
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
  let μ : diagonalCartan (Fin n) K →ₗ[K] K := b.constr K f
  refine ⟨μ, v, hWM hv_mem, hv_ne, fun h ↦ ?_⟩
  let L₁ : diagonalCartan (Fin n) K →ₗ[K] V :=
    { toFun := fun x ↦ ⁅(x : sl (Fin n) K), v⁆
      map_add' := fun x y ↦ add_lie _ _ _
      map_smul' := fun r x ↦ by simp [smul_lie] }
  let L₂ : diagonalCartan (Fin n) K →ₗ[K] V :=
    { toFun := fun x ↦ μ x • v
      map_add' := fun x y ↦ by simp [add_smul]
      map_smul' := fun r x ↦ by simp [mul_smul] }
  have heq : L₁ = L₂ := b.ext fun i ↦ by
    dsimp [L₁, L₂, μ]
    rw [b.constr_basis]
    exact hW_eig i v hv_mem
  exact LinearMap.congr_fun heq h

/-- Over an algebraically closed field, every nontrivial finite-dimensional `sl (Fin n) K`-module
admits a nonzero common eigenvector for `diagonalCartan (Fin n) K`. -/
theorem exists_weightVector_diagonalCartan {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V] :
    ∃ (μ : diagonalCartan (Fin n) K →ₗ[K] K) (v : V),
      v ≠ 0 ∧ ∀ h : diagonalCartan (Fin n) K, ⁅(h : sl (Fin n) K), v⁆ = μ h • v := by
  obtain ⟨μ, v, _, hv_ne, hv_diag⟩ := exists_weightVector_diagonalCartan_submodule
    (K := K) (n := n) (V := V) ⊤ top_ne_bot fun _ _ _ ↦ trivial
  exact ⟨μ, v, hv_ne, hv_diag⟩

/-- `sl (Fin n) K` is spanned as a `K`-vector space by `diagonalCartan (Fin n) K`, upper root
vectors `single i j hij.ne 1` (`i < j`), and lower root vectors `single j i hij.ne.symm 1`. -/
theorem sl_eq_sup_diagonalCartan_single (K : Type*) [Field K] (n : ℕ) :
    (diagonalCartan (Fin n) K).toSubmodule ⊔
      Submodule.span K {X : sl (Fin n) K |
        ∃ (i j : Fin n) (hij : i < j), X = single i j hij.ne 1} ⊔
      Submodule.span K {X : sl (Fin n) K |
        ∃ (i j : Fin n) (hij : i < j), X = single j i hij.ne.symm 1} = ⊤ := by
  rw [eq_top_iff]
  intro X _
  rw [← diagPart_add_offDiagPart X]
  refine Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.mem_sup_left (diagPart_mem_diagonalCartan X))) ?_
  rw [offDiagPart_eq_sum_single X]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
  split_ifs with hij
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine Submodule.mem_sup_left (Submodule.mem_sup_right ?_)
      have hs : single i j hij (X.val i j) = X.val i j • single i j hlt.ne (1 : K) := by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [hs]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, j, hlt, rfl⟩)
    · refine Submodule.mem_sup_right ?_
      have hs : single i j hij (X.val i j) = X.val i j • single i j hgt.ne.symm (1 : K) := by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [hs]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, i, hgt, rfl⟩)
  · exact Submodule.zero_mem _

private theorem lieSubmodule_of_invariant_diagonalCartan_single
    {K : Type*} [Field K] {n : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    (U : Submodule K V)
    (hdiag : ∀ h : diagonalCartan (Fin n) K, ∀ u ∈ U, ⁅(h : sl (Fin n) K), u⁆ ∈ U)
    (hup : ∀ (i j : Fin n) (hij : i < j), ∀ u ∈ U, ⁅single i j hij.ne (1 : K), u⁆ ∈ U)
    (hlo : ∀ (i j : Fin n) (hij : i < j), ∀ u ∈ U, ⁅single j i hij.ne.symm (1 : K), u⁆ ∈ U) :
    ∀ (X : sl (Fin n) K) (u : V), u ∈ U → ⁅X, u⁆ ∈ U := by
  let S : Submodule K (sl (Fin n) K) :=
    { carrier := {X | ∀ u ∈ U, ⁅X, u⁆ ∈ U}
      zero_mem' := fun u _ ↦ by rw [zero_lie]; exact U.zero_mem
      add_mem' := fun {X Y} hX hY u hu ↦ by rw [add_lie]; exact U.add_mem (hX u hu) (hY u hu)
      smul_mem' := fun r {X} hX u hu ↦ by rw [smul_lie]; exact U.smul_mem r (hX u hu) }
  have hS : S = ⊤ := by
    rw [eq_top_iff, ← sl_eq_sup_diagonalCartan_single K n]
    refine sup_le (sup_le (fun X hX u hu ↦ hdiag ⟨X, hX⟩ u hu) ?_) ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, j, hij, rfl⟩ u hu
      exact hup i j hij u hu
    · rw [Submodule.span_le]
      rintro _ ⟨i, j, hij, rfl⟩ u hu
      exact hlo i j hij u hu
  intro X u hu
  have hX : X ∈ S := by rw [hS]; trivial
  exact hX u hu

/-- Over an algebraically closed field of characteristic zero, every irreducible finite-dimensional
`sl (Fin n) K`-module admits a highest weight vector. -/
theorem exists_highestWeightVector {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    [LieModule.IsIrreducible K (sl (Fin n) K) V] :
    ∃ (μ : diagonalCartan (Fin n) K →ₗ[K] K) (y : V),
      y ≠ 0 ∧ (∀ h : diagonalCartan (Fin n) K, ⁅(h : sl (Fin n) K), y⁆ = μ h • y) ∧
        ∀ (i j : Fin n) (hij : i < j), ⁅single i j hij.ne (1 : K), y⁆ = 0 := by
  have hntV : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (sl (Fin n) K) V
  obtain ⟨μ₀, v₀, hv₀_ne, hv₀_diag⟩ := exists_weightVector_diagonalCartan (K := K) (n := n) (V := V)
  let h₀ : diagonalCartan (Fin n) K :=
    ⟨principalPosDiag n K, principalPosDiag_mem_diagonalCartan n K⟩
  let S : Set ℕ :=
    {k : ℕ | ∃ (μ : diagonalCartan (Fin n) K →ₗ[K] K) (v : V),
      v ≠ 0 ∧ (∀ h : diagonalCartan (Fin n) K, ⁅(h : sl (Fin n) K), v⁆ = μ h • v) ∧
        μ h₀ = μ₀ h₀ + (k : K)}
  have h0S : 0 ∈ S := ⟨μ₀, v₀, hv₀_ne, hv₀_diag, by simp⟩
  let f : ℕ → K := fun k ↦ μ₀ h₀ + (k : K)
  have hf_inj : Function.Injective f := fun a b hab ↦
    Nat.cast_injective (add_left_cancel hab)
  let E : Set K := f '' S
  have hE_fin : E.Finite := by
    let vec (c : E) : V := c.2.choose_spec.1.choose_spec.choose
    have hli : LinearIndependent K vec := by
      refine (LieModule.toEnd K (sl (Fin n) K) V (h₀ : sl (Fin n) K)).eigenvectors_linearIndependent
        E vec fun c ↦ ?_
      let hμ := c.2.choose_spec.1.choose_spec
      have hv_ne := hμ.choose_spec.1
      have hv_diag := hμ.choose_spec.2.1
      have hv_val := hμ.choose_spec.2.2
      refine ⟨?_, hv_ne⟩
      rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply]
      change ⁅(h₀ : sl (Fin n) K), hμ.choose⁆ = c.1 • hμ.choose
      rw [hv_diag h₀]
      exact congrArg (· • hμ.choose) (hv_val.trans c.2.choose_spec.2)
    exact hli.finite
  have hS_fin : S.Finite := hE_fin.of_finite_image hf_inj.injOn
  let k_max := sSup S
  have hk_mem : k_max ∈ S := Nat.sSup_mem ⟨0, h0S⟩ hS_fin.bddAbove
  obtain ⟨μ, y, hy_ne, hy_diag, hy_val⟩ := hk_mem
  refine ⟨μ, y, hy_ne, hy_diag, fun i j hij ↦ ?_⟩
  by_contra hnz
  let w := ⁅single i j hij.ne (1 : K), y⁆
  have hw_diag : ∀ h : diagonalCartan (Fin n) K,
      ⁅(h : sl (Fin n) K), w⁆ = (μ + rootWeight (R := K) i j) h • w := fun h ↦ by
    dsimp [w]
    rw [leibniz_lie, lie_single_of_mem_diagonalCartan h.2 hij.ne (1 : K), smul_lie,
      hy_diag h, lie_smul, ← add_smul]
    congr 1
    ring
  have hroot_h₀ : rootWeight (R := K) i j h₀ = ((2 * (j.val - i.val) : ℕ) : K) := by
    rw [rootWeight_apply]
    change (principalPosDiag n K).val i i - (principalPosDiag n K).val j j = _
    rw [principalPosDiag_apply_diag, principalPosDiag_apply_diag]
    have hji : (j.val : K) - (i.val : K) = ((j.val - i.val : ℕ) : K) := by
      rw [Nat.cast_sub hij.le]
    push_cast
    linear_combination 2 * hji
  let k' := k_max + 2 * (j.val - i.val)
  have hk'S : k' ∈ S := by
    refine ⟨μ + rootWeight (R := K) i j, w, hnz, hw_diag, ?_⟩
    simp only [LinearMap.add_apply, hy_val, hroot_h₀, k']
    push_cast
    ring
  have hle : k' ≤ k_max := le_csSup hS_fin.bddAbove hk'S
  have : 0 < j.val - i.val := Nat.sub_pos_of_lt hij
  omega

end WeightVectors

section Sl2Theory

private theorem sl_lie_single_single_swap {K ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) :
    ⁅single i j hij (1 : K), single j i hij.symm (1 : K)⁆ = singleSubSingle i j (1 : K) := by
  apply Subtype.ext
  ext a b
  rw [lie_single_right_apply]
  simp only [val_single, val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply,
    true_and, and_true, mul_one, one_mul]
  by_cases hai : i = a <;> by_cases hbi : i = b <;>
    by_cases haj : j = a <;> by_cases hbj : j = b <;>
    simp [hai, hbi, haj, hbj]

/-- Standard `sl₂` triple `(singleSubSingle i j 1, single i j hij 1, single j i hij.symm 1)` in
`sl (Fin n) K`. -/
theorem sl2_triple_single {K : Type*} [Field K] {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    IsSl2Triple (singleSubSingle i j (1 : K))
      (single i j hij (1 : K)) (single j i hij.symm (1 : K)) where
  h_ne_zero h := by
    have h0 := congrArg (fun M : sl (Fin n) K ↦ M.val i i) h
    simp [val_singleSubSingle, hij.symm] at h0
  lie_e_f := sl_lie_single_single_swap hij
  lie_h_e_nsmul := by
    rw [lie_single_of_mem_diagonalCartan (singleSubSingle_mem_diagonalCartan i j 1) hij 1]
    simp only [val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply, hij, hij.symm,
      and_self, ↓reduceIte, sub_zero, zero_sub, sub_neg_eq_add]
    rw [two_smul, add_smul, one_smul]
  lie_h_f_nsmul := by
    rw [lie_single_of_mem_diagonalCartan (singleSubSingle_mem_diagonalCartan i j 1) hij.symm 1]
    simp only [val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply, hij, hij.symm,
      and_self, ↓reduceIte, zero_sub, sub_zero]
    rw [sub_eq_add_neg, add_smul, neg_smul, one_smul, two_smul, neg_add]

/-- Minimal nilpotency and natural-number integrality along the `sl₂`-chain of a primitive
vector. -/
theorem sl2_weight_descent_pow_eq_zero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    {i j : Fin n} (hij : i ≠ j) {v : V} {c : K} (hv : v ≠ 0)
    (he : ⁅single i j hij (1 : K), v⁆ = 0)
    (hh : ⁅singleSubSingle i j (1 : K), v⁆ = c • v) :
    ∃ k : ℕ, c = (k : K) ∧
      ((LieModule.toEnd K (sl (Fin n) K) V (single j i hij.symm (1 : K))) ^ (k + 1)) v = 0 ∧
      ∀ m ≤ k,
        ((LieModule.toEnd K (sl (Fin n) K) V (single j i hij.symm (1 : K))) ^ m) v ≠ 0 := by
  let t := sl2_triple_single (K := K) hij
  let P : t.HasPrimitiveVectorWith v c := ⟨hv, hh, he⟩
  obtain ⟨k, hk⟩ := P.exists_nat
  exact ⟨k, hk, P.pow_toEnd_f_eq_zero_of_eq_nat hk, fun _ hm ↦
    P.pow_toEnd_f_ne_zero_of_eq_nat hk hm⟩

/-- A zero-weight `sl₂` primitive vector is annihilated by the lowering element `single j i 1`. -/
theorem sl2_weight_descent_eq_zero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    {i j : Fin n} (hij : i ≠ j) {v : V} {c : K}
    (he : ⁅single i j hij (1 : K), v⁆ = 0)
    (hh : ⁅singleSubSingle i j (1 : K), v⁆ = c • v) (hc : c = 0) :
    ⁅single j i hij.symm (1 : K), v⁆ = 0 := by
  by_cases hv : v = 0
  · rw [hv, lie_zero]
  · obtain ⟨k, hk, hpow, _⟩ := sl2_weight_descent_pow_eq_zero hij hv he hh
    rw [hc] at hk
    have hk0 : k = 0 := Nat.cast_eq_zero.mp hk.symm
    subst hk0
    simpa using hpow

end Sl2Theory

section IrreducibleHighestWeight

private theorem loweringSubmodule_eq_top_and_le_sup
    {K : Type*} [Field K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    [LieModule.IsIrreducible K (sl (Fin n) K) V]
    {μ : diagonalCartan (Fin n) K →ₗ[K] K} {y : V} (hy_ne : y ≠ 0)
    (hy_diag : ∀ h : diagonalCartan (Fin n) K, ⁅(h : sl (Fin n) K), y⁆ = μ h • y)
    (hy_up : ∀ (i j : Fin n) (hij : i < j), ⁅single i j hij.ne (1 : K), y⁆ = 0) :
    (⊤ : Submodule K V) = Submodule.span K {y} ⊔
      ⨆ (k : ℕ) (_ : 0 < k), (LieModule.toEnd K (sl (Fin n) K) V (principalPosDiag n K)).eigenspace
        (μ ⟨principalPosDiag n K, principalPosDiag_mem_diagonalCartan n K⟩ - (k : K)) := by
  let U : Submodule K V :=
    sInf {W : Submodule K V | y ∈ W ∧
      ∀ (i j : Fin n) (hij : i < j), ∀ w ∈ W, ⁅single j i hij.ne.symm (1 : K), w⁆ ∈ W}
  have hyU : y ∈ U := Submodule.mem_sInf.mpr fun _ hW ↦ hW.1
  have hloU : ∀ (i j : Fin n) (hij : i < j), ∀ w ∈ U, ⁅single j i hij.ne.symm (1 : K), w⁆ ∈ U :=
    fun i j hij w hw ↦
      Submodule.mem_sInf.mpr fun W hW ↦ hW.2 i j hij w (Submodule.mem_sInf.mp hw W hW)
  have hdiagU : ∀ h : diagonalCartan (Fin n) K, ∀ w ∈ U, ⁅(h : sl (Fin n) K), w⁆ ∈ U := by
    intro h
    let W_h : Submodule K V :=
      U ⊓ U.comap (LieModule.toEnd K (sl (Fin n) K) V (h : sl (Fin n) K))
    have hUW : U ≤ W_h := by
      refine sInf_le ⟨⟨hyU, ?_⟩, fun i j hij w ⟨hwU, hwC⟩ ↦ ⟨hloU i j hij w hwU, ?_⟩⟩
      · change ⁅(h : sl (Fin n) K), y⁆ ∈ U
        rw [hy_diag h]
        exact U.smul_mem _ hyU
      · change ⁅(h : sl (Fin n) K), ⁅single j i hij.ne.symm (1 : K), w⁆⁆ ∈ U
        rw [leibniz_lie, lie_single_of_mem_diagonalCartan h.2 hij.ne.symm (1 : K), smul_lie]
        exact U.add_mem (U.smul_mem _ (hloU i j hij w hwU)) (hloU i j hij _ hwC)
    exact fun w hw ↦ (hUW hw).2
  have hupU : ∀ d : ℕ, ∀ (i₀ j₀ : Fin n) (hij₀ : i₀ < j₀), j₀.val - i₀.val = d →
      ∀ w ∈ U, ⁅single i₀ j₀ hij₀.ne (1 : K), w⁆ ∈ U := by
    intro d
    induction d using Nat.strong_induction_on with | ind d ih =>
    intro i₀ j₀ hij₀ hd
    let W_up : Submodule K V :=
      U ⊓ U.comap (LieModule.toEnd K (sl (Fin n) K) V (single i₀ j₀ hij₀.ne (1 : K)))
    have hUW : U ≤ W_up := by
      refine sInf_le ⟨⟨hyU, ?_⟩, fun i j hij w ⟨hwU, hwC⟩ ↦ ⟨hloU i j hij w hwU, ?_⟩⟩
      · change ⁅single i₀ j₀ hij₀.ne (1 : K), y⁆ ∈ U
        rw [hy_up i₀ j₀ hij₀]
        exact U.zero_mem
      · change ⁅single i₀ j₀ hij₀.ne (1 : K), ⁅single j i hij.ne.symm (1 : K), w⁆⁆ ∈ U
        rw [leibniz_lie]
        refine U.add_mem ?_ (hloU i j hij _ hwC)
        by_cases hj : j₀ = j <;> by_cases hi : i₀ = i
        · subst hj; subst hi
          rw [sl_lie_single_single_swap hij₀.ne]
          exact hdiagU ⟨singleSubSingle i₀ j₀ 1, singleSubSingle_mem_diagonalCartan i₀ j₀ 1⟩ w hwU
        · subst hj
          have hbr : ⁅single i₀ j₀ hij₀.ne (1 : K), single j₀ i hij.ne.symm (1 : K)⁆ =
              single i₀ i hi (1 : K) := by
            apply Subtype.ext; ext a b
            have hk : (single i₀ j₀ hij₀.ne (1 : K)).val i b = 0 := by
              simp [val_single, hi]
            rw [lie_single_right_apply, hk, mul_zero, ite_self, sub_zero, val_single, val_single,
              Matrix.single_apply, Matrix.single_apply]
            rcases eq_or_ne i₀ a with rfl | ha <;> rcases eq_or_ne i b with rfl | hb <;> simp_all
          rw [hbr]
          rcases lt_or_gt_of_ne hi with hlt | hgt
          · exact ih (i.val - i₀.val) (by omega) i₀ i hlt rfl w hwU
          · exact hloU i i₀ hgt w hwU
        · subst hi
          have hbr : ⁅single i₀ j₀ hij₀.ne (1 : K), single j i₀ hij.ne.symm (1 : K)⁆ =
              -single j j₀ (Ne.symm hj) (1 : K) := by
            rw [← lie_skew]
            congr 1
            apply Subtype.ext; ext a b
            have hk : (single j i₀ hij.ne.symm (1 : K)).val j₀ b = 0 := by
              simp [val_single, Ne.symm hj]
            rw [lie_single_right_apply, hk, mul_zero, ite_self, sub_zero, val_single, val_single,
              Matrix.single_apply, Matrix.single_apply]
            rcases eq_or_ne j a with rfl | ha <;> rcases eq_or_ne j₀ b with rfl | hb <;> simp_all
          rw [hbr, neg_lie]
          refine U.neg_mem ?_
          rcases lt_or_gt_of_ne (Ne.symm hj) with hlt | hgt
          · exact ih (j₀.val - j.val) (by omega) j j₀ hlt rfl w hwU
          · exact hloU j₀ j hgt w hwU
        · have hbr : ⁅single i₀ j₀ hij₀.ne (1 : K), single j i hij.ne.symm (1 : K)⁆ = 0 := by
            apply Subtype.ext; ext a b
            rw [lie_single_right_apply]
            have h1 : (single i₀ j₀ hij₀.ne (1 : K)).val a j = 0 := by
              simp [val_single, hj]
            have h2 : (single i₀ j₀ hij₀.ne (1 : K)).val i b = 0 := by
              simp [val_single, hi]
            simp [h1, h2]
          rw [hbr, zero_lie]
          exact U.zero_mem
    exact fun w hw ↦ (hUW hw).2
  have hU_top : U = ⊤ := by
    let LU : LieSubmodule K (sl (Fin n) K) V :=
      { U with
        lie_mem := fun {X u} hu ↦ lieSubmodule_of_invariant_diagonalCartan_single U hdiagU
          (fun i j hij u hu ↦ hupU (j.val - i.val) i j hij rfl u hu) hloU X u hu }
    have hLU_ne : LU ≠ ⊥ := by
      intro hbot
      have : y ∈ (⊥ : LieSubmodule K (sl (Fin n) K) V) := hbot ▸ hyU
      exact hy_ne this
    exact congrArg LieSubmodule.toSubmodule
      ((IsSimpleOrder.eq_bot_or_eq_top LU).resolve_left hLU_ne)
  let h₀ : diagonalCartan (Fin n) K :=
    ⟨principalPosDiag n K, principalPosDiag_mem_diagonalCartan n K⟩
  let lam₀ := μ h₀
  let T := LieModule.toEnd K (sl (Fin n) K) V (principalPosDiag n K)
  let W_split : Submodule K V :=
    Submodule.span K {y} ⊔ ⨆ (k : ℕ) (_ : 0 < k), T.eigenspace (lam₀ - (k : K))
  have hUW : U ≤ W_split := by
    refine sInf_le ⟨Submodule.mem_sup_left (Submodule.mem_span_singleton_self y), ?_⟩
    intro i j hij w hw
    rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    rw [lie_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_right ?_)
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
      rw [lie_smul]
      refine Submodule.smul_mem _ c ?_
      let d := 2 * (j.val - i.val)
      have hd_pos : 0 < d := by have := hij; omega
      refine Submodule.mem_iSup_of_mem d (Submodule.mem_iSup_of_mem hd_pos ?_)
      rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply, leibniz_lie,
        lie_principalPosDiag_single, hy_diag h₀, smul_lie, lie_smul, ← add_smul]
      have hji : (j.val : K) - (i.val : K) = ((j.val - i.val : ℕ) : K) := by
        rw [Nat.cast_sub hij.le]
      congr 1
      change 2 * ((i.val : K) - (j.val : K)) + lam₀ = lam₀ - (d : K)
      simp only [d]; push_cast; linear_combination -2 * hji
    · have hinv : ∀ k : ℕ, 0 < k → ∀ u ∈ T.eigenspace (lam₀ - (k : K)),
          ⁅single j i hij.ne.symm (1 : K), u⁆ ∈
            ⨆ (m : ℕ) (_ : 0 < m), T.eigenspace (lam₀ - (m : K)) := by
        intro k hk u hu
        rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply] at hu
        let m := k + 2 * (j.val - i.val)
        have hm_pos : 0 < m := by omega
        refine Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hm_pos ?_)
        rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply, leibniz_lie,
          lie_principalPosDiag_single, hu, smul_lie, lie_smul, ← add_smul]
        have hji : (j.val : K) - (i.val : K) = ((j.val - i.val : ℕ) : K) := by
          rw [Nat.cast_sub hij.le]
        congr 1
        simp only [m]; push_cast; linear_combination -2 * hji
      let E_lo : Submodule K V := ⨆ (k : ℕ) (_ : 0 < k), T.eigenspace (lam₀ - (k : K))
      have hle_comap : E_lo ≤
          E_lo.comap (LieModule.toEnd K (sl (Fin n) K) V (single j i hij.ne.symm (1 : K))) :=
        iSup₂_le fun k hk u hu ↦ hinv k hk u hu
      exact hle_comap hw₂
  rw [hU_top] at hUW
  exact (top_le_iff.mp hUW).symm

/-- For an irreducible nontrivial finite-dimensional `sl (Fin n) K`-module, any highest weight is
nonzero. -/
theorem highestWeight_ne_zero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    [LieModule.IsIrreducible K (sl (Fin n) K) V]
    (hnt : ¬ LieModule.IsTrivial (sl (Fin n) K) V)
    {μ : diagonalCartan (Fin n) K →ₗ[K] K} {y : V} (hy_ne : y ≠ 0)
    (hy_diag : ∀ h : diagonalCartan (Fin n) K, ⁅(h : sl (Fin n) K), y⁆ = μ h • y)
    (hy_up : ∀ (i j : Fin n) (hij : i < j), ⁅single i j hij.ne (1 : K), y⁆ = 0) :
    μ ≠ 0 := by
  intro hμ0
  have hy_d0 : ∀ h : diagonalCartan (Fin n) K, ⁅(h : sl (Fin n) K), y⁆ = 0 := fun h ↦ by
    rw [hy_diag h, hμ0, LinearMap.zero_apply, zero_smul]
  have hy_lo : ∀ (i j : Fin n) (hij : i < j), ⁅single j i hij.ne.symm (1 : K), y⁆ = 0 :=
    fun i j hij ↦ sl2_weight_descent_eq_zero hij.ne (hy_up i j hij)
      (by rw [hy_d0 ⟨singleSubSingle i j 1, singleSubSingle_mem_diagonalCartan i j 1⟩, zero_smul])
      rfl
  let U : Submodule K V := Submodule.span K {y}
  have hy_all : ∀ X : sl (Fin n) K, ⁅X, y⁆ = 0 := fun X ↦ by
    let S : Submodule K (sl (Fin n) K) :=
      { carrier := {Z | ⁅Z, y⁆ = 0}
        zero_mem' := zero_lie y
        add_mem' := fun {A B} hA hB ↦ show ⁅A + B, y⁆ = 0 by rw [add_lie, hA, hB, zero_add]
        smul_mem' := fun r {A} hA ↦ show ⁅r • A, y⁆ = 0 by rw [smul_lie, hA, smul_zero] }
    have hS : S = ⊤ := by
      rw [eq_top_iff, ← sl_eq_sup_diagonalCartan_single K n]
      refine sup_le (sup_le (fun Z hZ ↦ hy_d0 ⟨Z, hZ⟩) ?_) ?_
      · rw [Submodule.span_le]; rintro _ ⟨i, j, hij, rfl⟩; exact hy_up i j hij
      · rw [Submodule.span_le]; rintro _ ⟨i, j, hij, rfl⟩; exact hy_lo i j hij
    have hXS : X ∈ S := by rw [hS]; trivial
    exact hXS
  let LU : LieSubmodule K (sl (Fin n) K) V :=
    { U with
      lie_mem := fun {X u} hu ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
        rw [lie_smul, hy_all X, smul_zero]; exact U.zero_mem }
  have hLU_ne : LU ≠ ⊥ := fun h ↦ by
    have hy0 : y ∈ (⊥ : LieSubmodule K (sl (Fin n) K) V) := h ▸ Submodule.mem_span_singleton_self y
    exact hy_ne hy0
  have hLU_top : LU = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top LU).resolve_left hLU_ne
  apply hnt
  refine ⟨fun X v ↦ ?_⟩
  have hv : v ∈ LU := by rw [hLU_top]; trivial
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [lie_smul, hy_all X, smul_zero]

/-- In an irreducible finite-dimensional `sl (Fin n) K`-module, the `principalPosDiag`-eigenspace
of a highest weight equals `span K {y}`. -/
theorem highestWeight_principalPosDiag_eigenspace_eq_span
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    [LieModule.IsIrreducible K (sl (Fin n) K) V]
    {μ : diagonalCartan (Fin n) K →ₗ[K] K} {y : V} (hy_ne : y ≠ 0)
    (hy_diag : ∀ h : diagonalCartan (Fin n) K, ⁅(h : sl (Fin n) K), y⁆ = μ h • y)
    (hy_up : ∀ (i j : Fin n) (hij : i < j), ⁅single i j hij.ne (1 : K), y⁆ = 0)
    {v : V}
    (hv : ⁅principalPosDiag n K, v⁆ =
      μ ⟨principalPosDiag n K, principalPosDiag_mem_diagonalCartan n K⟩ • v) :
    v ∈ Submodule.span K {y} := by
  let h₀ : diagonalCartan (Fin n) K :=
    ⟨principalPosDiag n K, principalPosDiag_mem_diagonalCartan n K⟩
  let T := LieModule.toEnd K (sl (Fin n) K) V (principalPosDiag n K)
  have htop := loweringSubmodule_eq_top_and_le_sup hy_ne hy_diag hy_up
  have hv_mem : v ∈ Submodule.span K {y} ⊔
      ⨆ (k : ℕ) (_ : 0 < k), T.eigenspace (μ h₀ - (k : K)) := by
    rw [← htop]; trivial
  rcases Submodule.mem_sup.mp hv_mem with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
  have hv₁_eig : v₁ ∈ T.eigenspace (μ h₀) := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
    rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply, lie_smul, hy_diag h₀,
      smul_comm]
  have hv_eig : v₁ + v₂ ∈ T.eigenspace (μ h₀) := by
    rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply]
    exact hv
  have hv₂_eig : v₂ ∈ T.eigenspace (μ h₀) := by
    have := (T.eigenspace (μ h₀)).sub_mem hv_eig hv₁_eig
    simpa using this
  have hdisj : Disjoint (T.eigenspace (μ h₀))
      (⨆ ν ∈ {x : K | ∃ k : ℕ, 0 < k ∧ μ h₀ - (k : K) = x}, T.eigenspace ν) :=
    T.eigenspaces_iSupIndep.disjoint_biSup fun ⟨k, hk, heq⟩ ↦ by
      have hk0 : (k : K) = 0 := sub_eq_self.mp heq
      have : k = 0 := Nat.cast_eq_zero.mp hk0
      omega
  have hv₂_in : v₂ ∈ ⨆ ν ∈ {x : K | ∃ k : ℕ, 0 < k ∧ μ h₀ - (k : K) = x}, T.eigenspace ν := by
    have hle : (⨆ (k : ℕ) (_ : 0 < k), T.eigenspace (μ h₀ - (k : K))) ≤
        ⨆ ν ∈ {x : K | ∃ k : ℕ, 0 < k ∧ μ h₀ - (k : K) = x}, T.eigenspace ν :=
      iSup₂_le fun k hk ↦ le_iSup₂ (f := fun ν _ ↦ T.eigenspace ν) (μ h₀ - (k : K)) ⟨k, hk, rfl⟩
    exact hle hv₂
  have hv₂_zero : v₂ = 0 := by
    rw [disjoint_iff, Submodule.eq_bot_iff] at hdisj
    exact hdisj v₂ ⟨hv₂_eig, hv₂_in⟩
  simpa [hv₂_zero] using hv₁

/-- In an irreducible finite-dimensional `sl (Fin n) K`-module, every vector annihilated by all
upper root vectors `single i j 1` (`i < j`) is a scalar multiple of the highest weight vector `y`.
-/
theorem highestWeight_annihilator_eq_span
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    [LieModule.IsIrreducible K (sl (Fin n) K) V]
    {μ : diagonalCartan (Fin n) K →ₗ[K] K} {y : V} (hy_ne : y ≠ 0)
    (hy_diag : ∀ h : diagonalCartan (Fin n) K, ⁅(h : sl (Fin n) K), y⁆ = μ h • y)
    (hy_up : ∀ (i j : Fin n) (hij : i < j), ⁅single i j hij.ne (1 : K), y⁆ = 0)
    {v : V} (hv_up : ∀ (i j : Fin n) (hij : i < j), ⁅single i j hij.ne (1 : K), v⁆ = 0) :
    v ∈ Submodule.span K {y} := by
  let h₀ : diagonalCartan (Fin n) K :=
    ⟨principalPosDiag n K, principalPosDiag_mem_diagonalCartan n K⟩
  let T := LieModule.toEnd K (sl (Fin n) K) V (principalPosDiag n K)
  have htop := loweringSubmodule_eq_top_and_le_sup hy_ne hy_diag hy_up
  let W_ann : Submodule K V :=
    { carrier := {w | ∀ (i j : Fin n) (hij : i < j), ⁅single i j hij.ne (1 : K), w⁆ = 0}
      zero_mem' := fun _ _ _ ↦ lie_zero _
      add_mem' := fun ha hb i j hij ↦ by rw [lie_add, ha i j hij, hb i j hij, add_zero]
      smul_mem' := fun r _ ha i j hij ↦ by rw [lie_smul, ha i j hij, smul_zero] }
  have hW_inv : ∀ h : diagonalCartan (Fin n) K, ∀ w ∈ W_ann, ⁅(h : sl (Fin n) K), w⁆ ∈ W_ann := by
    intro h w hw i j hij
    have hbr : ⁅single i j hij.ne (1 : K), ⁅(h : sl (Fin n) K), w⁆⁆ =
        ⁅(h : sl (Fin n) K), ⁅single i j hij.ne (1 : K), w⁆⁆ -
          ⁅⁅(h : sl (Fin n) K), single i j hij.ne (1 : K)⁆, w⁆ := by
      rw [leibniz_lie, ← lie_skew (h : sl (Fin n) K), neg_lie]
      abel
    rw [hbr, hw i j hij, lie_zero, lie_single_of_mem_diagonalCartan h.2 hij.ne (1 : K),
      smul_lie, hw i j hij, smul_zero, sub_zero]
  have htop_nat : ⨆ k : ℕ, T.eigenspace (μ h₀ - (k : K)) = ⊤ := by
    rw [eq_top_iff, htop]
    refine sup_le ?_ (iSup₂_le fun k _ ↦ le_iSup (fun k : ℕ ↦ T.eigenspace (μ h₀ - (k : K))) k)
    rw [Submodule.span_le]
    rintro _ rfl
    refine Submodule.mem_iSup_of_mem 0 ?_
    simpa [T, Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply] using hy_diag h₀
  have hv_mem : v ∈ ⨆ k : ℕ, T.eigenspace (μ h₀ - (k : K)) := by rw [htop_nat]; trivial
  obtain ⟨f, hf_mem, hf_sum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hv_mem
  have hf_ann : ∀ k : ℕ, f k ∈ W_ann := by
    intro k i j hij
    let g : ℕ → K := fun m ↦ μ h₀ - (m : K) + 2 * ((j.val : K) - (i.val : K))
    have hg_inj : Function.Injective g := fun a b hab ↦ by
      have h1 : μ h₀ - (a : K) = μ h₀ - (b : K) := add_right_cancel hab
      have h2 : (a : K) = (b : K) := sub_right_inj.mp h1
      exact Nat.cast_injective h2
    have hsum0 : (f.sum fun m x ↦ ⁅single i j hij.ne (1 : K), x⁆) = 0 := by
      have hmap := map_finsuppSum (LieModule.toEnd K (sl (Fin n) K) V (single i j hij.ne (1 : K))) f
        (fun _ x ↦ x)
      change (LieModule.toEnd K (sl (Fin n) K) V (single i j hij.ne (1 : K)))
        (f.sum fun _ x ↦ x) = _ at hmap
      rw [hf_sum, LieModule.toEnd_apply_apply, hv_up i j hij] at hmap
      exact hmap.symm
    have heig : ∀ m : ℕ, ⁅single i j hij.ne (1 : K), f m⁆ ∈ T.eigenspace (g m) := fun m ↦ by
      rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply, leibniz_lie,
        lie_principalPosDiag_single]
      have hfm := Module.End.mem_eigenspace_iff.mp (hf_mem m)
      rw [LieModule.toEnd_apply_apply] at hfm
      rw [hfm, smul_lie, lie_smul, ← add_smul]
      congr 1
      simp only [g]
      ring
    by_cases hk_supp : k ∈ f.support
    · have hdisj : Disjoint (T.eigenspace (g k))
          (⨆ m ∈ (f.support.erase k : Set ℕ), T.eigenspace (g m)) :=
        (T.eigenspaces_iSupIndep.comp hg_inj).disjoint_biSup (Finset.notMem_erase k f.support)
      have hrest : ⁅single i j hij.ne (1 : K), f k⁆ ∈
          ⨆ m ∈ (f.support.erase k : Set ℕ), T.eigenspace (g m) := by
        have hsum_er : ⁅single i j hij.ne (1 : K), f k⁆ =
            -∑ m ∈ f.support.erase k, ⁅single i j hij.ne (1 : K), f m⁆ := by
          rw [Finsupp.sum, ← Finset.add_sum_erase f.support
            (fun m ↦ ⁅single i j hij.ne (1 : K), f m⁆) hk_supp] at hsum0
          exact eq_neg_of_add_eq_zero_left hsum0
        rw [hsum_er]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun m hm ↦ ?_)
        exact Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hm (heig m))
      rw [disjoint_iff, Submodule.eq_bot_iff] at hdisj
      exact hdisj _ ⟨heig k, hrest⟩
    · have hfk0 : f k = 0 := Finsupp.notMem_support_iff.mp hk_supp
      simp [hfk0]
  have hf_zero : ∀ k : ℕ, 0 < k → f k = 0 := by
    intro k hk_pos
    by_contra hfk_ne
    let M₀ : Submodule K V := W_ann ⊓ T.eigenspace (μ h₀ - (k : K))
    have hM₀_ne : M₀ ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      exact ⟨f k, ⟨hf_ann k, hf_mem k⟩, hfk_ne⟩
    have hM₀_inv : ∀ h : diagonalCartan (Fin n) K, ∀ w ∈ M₀,
        ⁅(h : sl (Fin n) K), w⁆ ∈ M₀ := fun h w ⟨hwW, hwT⟩ ↦ by
      refine ⟨hW_inv h w hwW, ?_⟩
      change ⁅(h : sl (Fin n) K), w⁆ ∈ T.eigenspace (μ h₀ - (k : K))
      rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply, leibniz_lie,
        lie_eq_zero_of_mem_diagonalCartan h₀.2 h.2, zero_lie, zero_add]
      have hwT' := Module.End.mem_eigenspace_iff.mp hwT
      rw [LieModule.toEnd_apply_apply] at hwT'
      rw [hwT', lie_smul]
    obtain ⟨μ', w, hw_mem, hw_ne, hw_diag⟩ :=
      exists_weightVector_diagonalCartan_submodule M₀ hM₀_ne hM₀_inv
    have hw_up : ∀ (i j : Fin n) (hij : i < j), ⁅single i j hij.ne (1 : K), w⁆ = 0 :=
      hw_mem.1
    have hw_h₀ : μ' h₀ = μ h₀ - (k : K) := by
      have hwT := Module.End.mem_eigenspace_iff.mp hw_mem.2
      rw [LieModule.toEnd_apply_apply, hw_diag h₀] at hwT
      exact smul_left_injective K hw_ne hwT
    have htop' := loweringSubmodule_eq_top_and_le_sup hw_ne hw_diag hw_up
    have hy_in : y ∈ ⨆ ν ∈ {x : K | ∃ m : ℕ, μ h₀ - ((k + m : ℕ) : K) = x},
        T.eigenspace ν := by
      have hy_top' : y ∈ Submodule.span K {w} ⊔
          ⨆ (m : ℕ) (_ : 0 < m), T.eigenspace (μ' h₀ - (m : K)) := by
        rw [← htop']; trivial
      rcases Submodule.mem_sup.mp hy_top' with ⟨y₁, hy₁, y₂, hy₂, hy_eq⟩
      rw [← hy_eq]
      refine Submodule.add_mem _ ?_ ?_
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy₁
        refine Submodule.mem_iSup_of_mem (μ' h₀) (Submodule.mem_iSup_of_mem ⟨0, by simp [hw_h₀]⟩ ?_)
        rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply, lie_smul, hw_diag h₀,
          smul_comm]
      · have hle : (⨆ (m : ℕ) (_ : 0 < m), T.eigenspace (μ' h₀ - (m : K))) ≤
            ⨆ ν ∈ {x : K | ∃ m : ℕ, μ h₀ - ((k + m : ℕ) : K) = x}, T.eigenspace ν := by
          refine iSup₂_le fun m _ ↦ le_iSup₂ (f := fun ν _ ↦ T.eigenspace ν) (μ' h₀ - (m : K))
            ⟨m, by rw [hw_h₀]; push_cast; ring⟩
        exact hle hy₂
    have hy_eig : y ∈ T.eigenspace (μ h₀) := by
      rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply]
      exact hy_diag h₀
    have hdisj : Disjoint (T.eigenspace (μ h₀))
        (⨆ ν ∈ {x : K | ∃ m : ℕ, μ h₀ - ((k + m : ℕ) : K) = x}, T.eigenspace ν) :=
      T.eigenspaces_iSupIndep.disjoint_biSup fun ⟨m, hm⟩ ↦ by
        have hkm : ((k + m : ℕ) : K) = 0 := sub_eq_self.mp hm
        have : k + m = 0 := Nat.cast_eq_zero.mp hkm
        omega
    rw [disjoint_iff, Submodule.eq_bot_iff] at hdisj
    exact hy_ne (hdisj y ⟨hy_eig, hy_in⟩)
  have hv_eq : v = f 0 := by
    rw [← hf_sum, Finsupp.sum]
    by_cases h0 : 0 ∈ f.support
    · rw [← Finset.add_sum_erase _ _ h0, Finset.sum_eq_zero, add_zero]
      intro k hk
      have hk_ne : k ≠ 0 := (Finset.mem_erase.mp hk).1
      exact hf_zero k (Nat.pos_of_ne_zero hk_ne)
    · rw [Finset.sum_eq_zero]
      · exact (Finsupp.notMem_support_iff.mp h0).symm
      · intro k hk
        have hk_ne : k ≠ 0 := fun h ↦ h0 (h ▸ hk)
        exact hf_zero k (Nat.pos_of_ne_zero hk_ne)
  rw [hv_eq]
  have hf0_eig := Module.End.mem_eigenspace_iff.mp (hf_mem 0)
  rw [LieModule.toEnd_apply_apply, Nat.cast_zero, sub_zero] at hf0_eig
  exact highestWeight_principalPosDiag_eigenspace_eq_span hy_ne hy_diag hy_up hf0_eig

/-- In an irreducible nontrivial finite-dimensional `sl (Fin n) K`-module, any vector annihilated
by `diagonalCartan (Fin n) K` and all upper root vectors `single i j 1` (`i < j`) is `0`. -/
theorem eq_zero_of_forall_diagonalCartan_of_forall_upper_lie_eq_zero
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    [LieModule.IsIrreducible K (sl (Fin n) K) V]
    (hnt : ¬ LieModule.IsTrivial (sl (Fin n) K) V)
    {w : V}
    (hw_diag : ∀ h : diagonalCartan (Fin n) K, ⁅(h : sl (Fin n) K), w⁆ = 0)
    (hw_up : ∀ (i j : Fin n) (hij : i < j), ⁅single i j hij.ne (1 : K), w⁆ = 0) :
    w = 0 := by
  obtain ⟨μ, y, hy_ne, hy_diag, hy_up⟩ := exists_highestWeightVector (K := K) (n := n) (V := V)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
    (highestWeight_annihilator_eq_span hy_ne hy_diag hy_up hw_up)
  have hμ_ne := highestWeight_ne_zero hnt hy_ne hy_diag hy_up
  have hex : ∃ h : diagonalCartan (Fin n) K, μ h ≠ 0 := by
    by_contra! hall
    exact hμ_ne (LinearMap.ext hall)
  obtain ⟨h, hh⟩ := hex
  have h0 : (c * μ h) • y = 0 := by
    rw [mul_smul, ← hy_diag h, ← lie_smul, hw_diag h]
  rcases smul_eq_zero.mp h0 with hc | hy0
  · rw [(mul_eq_zero.mp hc).resolve_right hh, zero_smul]
  · exact absurd hy0 hy_ne

end IrreducibleHighestWeight

end HighestWeightTheory

end Papers.arxiv_1803_03142

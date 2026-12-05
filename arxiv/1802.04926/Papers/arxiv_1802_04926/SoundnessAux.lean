module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengfeng Ji, Debbie Leung, Thomas Vidick,
   "A three-player coherent state embezzlement game", arXiv:1802.04926,
   https://arxiv.org/abs/1802.04926, DOI: https://doi.org/10.22331/q-2020-10-26-349. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1802_04926.Defs
public import Papers.arxiv_1802_04926.PauliTest
public import Papers.arxiv_1802_04926.Game
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Soundness auxiliaries: rank bounds, `P_V` observables, and ideal states (`lem:soundness`)

This module provides the structural building blocks for the soundness proof of `G_{3EMB}`
(Lemma 8 / `lem:soundness`, Section 4 of Ji, Leung, and Vidick, *A three-player coherent state
embezzlement game*, `arXiv:1802.04926`):
1. Register swap `swap23Equiv` / `swap23Vec` and Schmidt-rank upper bounds for
   `IsTwoGHZAncillaProj`.
2. Component winning probability lower bounds `game3EMB_parts_winProb_ge`.
3. `P_V`'s `u`-observable, `u = 0` projector, and 4-outcome marginal POVM (`pvBitUObs`,
   `pvBitUProj0`, `pvMarginalPOVM`).
4. Ideal operators and post-measurement states (`idealPiV`, `idealRAB`, `embBranch0`, `embBranch1`,
   `idealPostState`) with exact stabilizer and norm identities.
5. Isometric lifting lemmas from `IsOpIsometric3₂` / `IsOpIsometric3₃` through `povmExtendIsometry`.

## Main results

* `rank_partialTraceLeft_le_of_isTwoGHZAncillaProj`,
  `rank_partialTraceMid_le_of_isTwoGHZAncillaProj`: Schmidt-rank upper bounds `≤ 4 · dim(κ_k)`.
* `game3EMB_parts_winProb_ge`: `1 - ε ≤ game3EMB.winProb S` implies `1 - 4 ε` in parts `(a)`–`(d)`.
* `idealRAB_mulVec_twoGHZTargetState`, `idealPiV_proj0_mulVec_twoGHZTargetState`: exact ideal
  identities on `|GHZ⟩⊗² ⊗ |ψ'⟩`.
* `norm_tripleOp2_sub_of_isOpIsometric`, `norm_tripleOp3_sub_of_isOpIsometric`: lifting
  `IsOpIsometric` to operator norm differences on the isometrically mapped state.
-/

public section

namespace Papers.arxiv_1802_04926

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Tripartite register swap and Schmidt-rank bounds from `IsTwoGHZAncillaProj` -/

/-- Equivalence swapping the second and third registers of a tripartite space. -/
@[expose, simps] def swap23Equiv (A B C : Type*) : ((A × B) × C) ≃ ((A × C) × B) where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Linear isometry swapping the second and third registers of a tripartite state vector. -/
@[expose] noncomputable def swap23Vec {A B C : Type*}
    (ψ : EuclideanSpace ℂ ((A × B) × C)) : EuclideanSpace ℂ ((A × C) × B) :=
  WithLp.toLp 2 (ψ.ofLp ∘ (swap23Equiv A B C).symm)

theorem swap23Vec_ofLp {A B C : Type*} (ψ : EuclideanSpace ℂ ((A × B) × C))
    (q : (A × C) × B) : (swap23Vec ψ).ofLp q = ψ.ofLp ((q.1.1, q.2), q.1.2) := rfl

/-- Swapping the second and third registers preserves Euclidean norm. -/
theorem norm_swap23Vec {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ψ : EuclideanSpace ℂ ((A × B) × C)) : ‖swap23Vec ψ‖ = ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp (swap23Equiv A B C).symm (fun p => ‖ψ.ofLp p‖ ^ 2)

/-- An ancilla state `ψ'` extracted via `IsTwoGHZAncillaProj` from `tripleKron V₁ V₂ V₃ *ᵥ ψ` has
right-marginal rank at most `4 * Fintype.card κ₃`. -/
theorem rank_partialTraceLeft_le_of_isTwoGHZAncillaProj {κ₁ κ₂ κ₃ J₁ J₂ J₃ : Type*}
    [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
    [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [Fintype J₃] [DecidableEq J₃]
    {ψ : EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃)} (hψ : ‖ψ‖ = 1)
    {V₁ : Matrix ((Bool × Bool) × J₁) κ₁ ℂ}
    {V₂ : Matrix ((Bool × Bool) × J₂) κ₂ ℂ}
    {V₃ : Matrix ((Bool × Bool) × J₃) κ₃ ℂ}
    {ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)}
    (hproj : IsTwoGHZAncillaProj (WithLp.toLp 2 (tripleKron V₁ V₂ V₃ *ᵥ ψ.ofLp)) ψ') :
    (partialTraceLeft (pureState ψ')).rank ≤ 4 * Fintype.card κ₃ := by
  have hne3 : Nonempty κ₃ := by
    by_contra h
    have : IsEmpty κ₃ := not_nonempty_iff.mp h
    have h0 : ‖ψ‖ = 0 := by rw [EuclideanSpace.norm_eq]; simp
    linarith
  have hcard3 : 1 ≤ Fintype.card κ₃ := Fintype.card_pos
  rcases hproj with ⟨c, hc⟩ | ⟨j₀, hj₀⟩
  · let A : Matrix J₃ ((Bool × Bool) × κ₃) ℂ := fun j₃ qk => V₃ (qk.1, j₃) qk.2
    let L : Matrix ((Bool × Bool) × κ₃) (J₁ × J₂) ℂ := fun qk j₁₂ =>
      c * ∑ q₁ : Bool × Bool, ∑ q₂ : Bool × Bool,
        star (twoGHZState.ofLp ((q₁, q₂), qk.1)) *
          ∑ k₁ : κ₁, ∑ k₂ : κ₂,
            V₁ (q₁, j₁₂.1) k₁ * V₂ (q₂, j₁₂.2) k₂ * ψ.ofLp ((k₁, k₂), qk.2)
    have hAL : ∀ j₃ j₁₂, (A * L) j₃ j₁₂ = ψ'.ofLp (j₁₂, j₃) := by
      intro j₃ ⟨j₁, j₂⟩
      rw [hc j₁ j₂ j₃, Matrix.mul_apply, Fintype.sum_prod_type]
      dsimp only [A, L]
      have hrhs : c * ∑ q : ((Bool × Bool) × (Bool × Bool)) × (Bool × Bool),
            star (twoGHZState.ofLp q) *
              (WithLp.toLp 2 (tripleKron V₁ V₂ V₃ *ᵥ ψ.ofLp)).ofLp
                (((q.1.1, j₁), (q.1.2, j₂)), (q.2, j₃)) =
          ∑ q₃ : Bool × Bool, ∑ q₁ : Bool × Bool, ∑ q₂ : Bool × Bool,
            c * star (twoGHZState.ofLp ((q₁, q₂), q₃)) *
              ∑ k₃ : κ₃, ∑ k₁ : κ₁, ∑ k₂ : κ₂,
                V₃ (q₃, j₃) k₃ * (V₁ (q₁, j₁) k₁ * V₂ (q₂, j₂) k₂ * ψ.ofLp ((k₁, k₂), k₃)) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        conv_lhs =>
          arg 2; ext q₁
          rw [Finset.mul_sum]
          arg 2; ext q₂
          rw [Finset.mul_sum]
        conv_lhs =>
          arg 2; ext q₁
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q₃ _ => Finset.sum_congr rfl fun q₁ _ =>
          Finset.sum_congr rfl fun q₂ _ => ?_
        change c * (star (twoGHZState.ofLp ((q₁, q₂), q₃)) *
            (tripleKron V₁ V₂ V₃ *ᵥ ψ.ofLp) (((q₁, j₁), (q₂, j₂)), (q₃, j₃))) = _
        rw [← mul_assoc]
        congr 1
        simp only [mulVec, dotProduct, tripleKron]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [kronecker_apply]
        conv_lhs =>
          arg 2; ext k₁
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₃ _ => Finset.sum_congr rfl fun k₁ _ =>
          Finset.sum_congr rfl fun k₂ _ => by ring
      rw [hrhs]
      refine Finset.sum_congr rfl fun q₃ _ => ?_
      have hpull : ∀ k₃ : κ₃,
          V₃ (q₃, j₃) k₃ * (c * ∑ q₁ : Bool × Bool, ∑ q₂ : Bool × Bool,
            star (twoGHZState.ofLp ((q₁, q₂), q₃)) *
              ∑ k₁ : κ₁, ∑ k₂ : κ₂,
                V₁ (q₁, j₁) k₁ * V₂ (q₂, j₂) k₂ * ψ.ofLp ((k₁, k₂), k₃)) =
          ∑ q₁ : Bool × Bool, ∑ q₂ : Bool × Bool,
            c * star (twoGHZState.ofLp ((q₁, q₂), q₃)) *
              ∑ k₁ : κ₁, ∑ k₂ : κ₂,
                V₃ (q₃, j₃) k₃ * (V₁ (q₁, j₁) k₁ * V₂ (q₂, j₂) k₂ * ψ.ofLp ((k₁, k₂), k₃)) := by
        intro k₃
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ =>
          Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by ring
      simp_rw [hpull]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₂ _ => by rw [← Finset.mul_sum]
    have hpt : partialTraceLeft (pureState ψ') = A * (L * (A * L)ᴴ) := by
      ext j₃ j₃'
      simp only [partialTraceLeft_apply, pureState_apply]
      rw [← Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j₁₂ _ => ?_
      rw [conjTranspose_apply, hAL j₃ j₁₂, hAL j₃' j₁₂]
    rw [hpt]
    calc (A * (L * (A * L)ᴴ)).rank
        ≤ (L * (A * L)ᴴ).rank := Matrix.rank_mul_le_right A (L * (A * L)ᴴ)
      _ ≤ Fintype.card ((Bool × Bool) × κ₃) := Matrix.rank_le_card_height (L * (A * L)ᴴ)
      _ = 4 * Fintype.card κ₃ := by simp [Fintype.card_prod]
  · let A : Matrix J₃ Unit ℂ := fun j₃ _ => if j₃ = j₀.2 then 1 else 0
    let B : Matrix Unit J₃ ℂ := fun _ j₃' => if j₃' = j₀.2 then 1 else 0
    have hpt : partialTraceLeft (pureState ψ') = A * B := by
      ext j₃ j₃'
      simp only [partialTraceLeft_apply, pureState_apply, hj₀]
      conv_rhs => rw [Matrix.mul_apply, Fintype.sum_unique]
      dsimp only [A, B]
      rw [Finset.sum_eq_single j₀.1]
      · by_cases h1 : j₃ = j₀.2 <;> by_cases h2 : j₃' = j₀.2 <;>
          simp [Prod.ext_iff, h1, h2]
      · intro j₁₂ _ hj
        simp [Prod.ext_iff, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpt]
    calc (A * B).rank ≤ B.rank := Matrix.rank_mul_le_right A B
      _ ≤ Fintype.card Unit := Matrix.rank_le_card_height B
      _ = 1 := Fintype.card_unit
      _ ≤ 4 * Fintype.card κ₃ := by omega

/-- Symmetric rank bound on player 2's reduced density matrix of `ψ'` from `IsTwoGHZAncillaProj`:
at most `4 * Fintype.card κ₂`. -/
theorem rank_partialTraceMid_le_of_isTwoGHZAncillaProj {κ₁ κ₂ κ₃ J₁ J₂ J₃ : Type*}
    [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
    [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [Fintype J₃] [DecidableEq J₃]
    {ψ : EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃)} (hψ : ‖ψ‖ = 1)
    {V₁ : Matrix ((Bool × Bool) × J₁) κ₁ ℂ}
    {V₂ : Matrix ((Bool × Bool) × J₂) κ₂ ℂ}
    {V₃ : Matrix ((Bool × Bool) × J₃) κ₃ ℂ}
    {ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)}
    (hproj : IsTwoGHZAncillaProj (WithLp.toLp 2 (tripleKron V₁ V₂ V₃ *ᵥ ψ.ofLp)) ψ') :
    (partialTraceLeft (pureState (swap23Vec ψ'))).rank ≤ 4 * Fintype.card κ₂ := by
  have hne2 : Nonempty κ₂ := by
    by_contra h
    have : IsEmpty κ₂ := not_nonempty_iff.mp h
    have h0 : ‖ψ‖ = 0 := by rw [EuclideanSpace.norm_eq]; simp
    linarith
  have hcard2 : 1 ≤ Fintype.card κ₂ := Fintype.card_pos
  rcases hproj with ⟨c, hc⟩ | ⟨j₀, hj₀⟩
  · let A : Matrix J₂ ((Bool × Bool) × κ₂) ℂ := fun j₂ qk => V₂ (qk.1, j₂) qk.2
    let L : Matrix ((Bool × Bool) × κ₂) (J₁ × J₃) ℂ := fun qk j₁₃ =>
      c * ∑ q₁ : Bool × Bool, ∑ q₃ : Bool × Bool,
        star (twoGHZState.ofLp ((q₁, qk.1), q₃)) *
          ∑ k₁ : κ₁, ∑ k₃ : κ₃,
            V₁ (q₁, j₁₃.1) k₁ * V₃ (q₃, j₁₃.2) k₃ * ψ.ofLp ((k₁, qk.2), k₃)
    have hAL : ∀ j₂ j₁₃, (A * L) j₂ j₁₃ = (swap23Vec ψ').ofLp (j₁₃, j₂) := by
      intro j₂ ⟨j₁, j₃⟩
      change (A * L) j₂ (j₁, j₃) = ψ'.ofLp ((j₁, j₂), j₃)
      rw [hc j₁ j₂ j₃, Matrix.mul_apply, Fintype.sum_prod_type]
      dsimp only [A, L]
      have hrhs : c * ∑ q : ((Bool × Bool) × (Bool × Bool)) × (Bool × Bool),
            star (twoGHZState.ofLp q) *
              (WithLp.toLp 2 (tripleKron V₁ V₂ V₃ *ᵥ ψ.ofLp)).ofLp
                (((q.1.1, j₁), (q.1.2, j₂)), (q.2, j₃)) =
          ∑ q₂ : Bool × Bool, ∑ q₁ : Bool × Bool, ∑ q₃ : Bool × Bool,
            c * star (twoGHZState.ofLp ((q₁, q₂), q₃)) *
              ∑ k₂ : κ₂, ∑ k₁ : κ₁, ∑ k₃ : κ₃,
                V₂ (q₂, j₂) k₂ * (V₁ (q₁, j₁) k₁ * V₃ (q₃, j₃) k₃ * ψ.ofLp ((k₁, k₂), k₃)) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        conv_lhs =>
          arg 2; ext q₁
          rw [Finset.mul_sum]
          arg 2; ext q₂
          rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q₂ _ => Finset.sum_congr rfl fun q₁ _ =>
          Finset.sum_congr rfl fun q₃ _ => ?_
        change c * (star (twoGHZState.ofLp ((q₁, q₂), q₃)) *
            (tripleKron V₁ V₂ V₃ *ᵥ ψ.ofLp) (((q₁, j₁), (q₂, j₂)), (q₃, j₃))) = _
        rw [← mul_assoc]
        congr 1
        simp only [mulVec, dotProduct, tripleKron]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [kronecker_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₂ _ => Finset.sum_congr rfl fun k₁ _ =>
          Finset.sum_congr rfl fun k₃ _ => by ring
      rw [hrhs]
      refine Finset.sum_congr rfl fun q₂ _ => ?_
      have hpull : ∀ k₂ : κ₂,
          V₂ (q₂, j₂) k₂ * (c * ∑ q₁ : Bool × Bool, ∑ q₃ : Bool × Bool,
            star (twoGHZState.ofLp ((q₁, q₂), q₃)) *
              ∑ k₁ : κ₁, ∑ k₃ : κ₃,
                V₁ (q₁, j₁) k₁ * V₃ (q₃, j₃) k₃ * ψ.ofLp ((k₁, k₂), k₃)) =
          ∑ q₁ : Bool × Bool, ∑ q₃ : Bool × Bool,
            c * star (twoGHZState.ofLp ((q₁, q₂), q₃)) *
              ∑ k₁ : κ₁, ∑ k₃ : κ₃,
                V₂ (q₂, j₂) k₂ * (V₁ (q₁, j₁) k₁ * V₃ (q₃, j₃) k₃ * ψ.ofLp ((k₁, k₂), k₃)) := by
        intro k₂
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₃ _ =>
          Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₃ _ => by ring
      simp_rw [hpull]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₃ _ => by rw [← Finset.mul_sum]
    have hpt : partialTraceLeft (pureState (swap23Vec ψ')) = A * (L * (A * L)ᴴ) := by
      ext j₂ j₂'
      simp only [partialTraceLeft_apply, pureState_apply]
      rw [← Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j₁₃ _ => ?_
      rw [conjTranspose_apply, hAL j₂ j₁₃, hAL j₂' j₁₃]
    rw [hpt]
    calc (A * (L * (A * L)ᴴ)).rank
        ≤ (L * (A * L)ᴴ).rank := Matrix.rank_mul_le_right A (L * (A * L)ᴴ)
      _ ≤ Fintype.card ((Bool × Bool) × κ₂) := Matrix.rank_le_card_height (L * (A * L)ᴴ)
      _ = 4 * Fintype.card κ₂ := by simp [Fintype.card_prod]
  · let A : Matrix J₂ Unit ℂ := fun j₂ _ => if j₂ = j₀.1.2 then 1 else 0
    let B : Matrix Unit J₂ ℂ := fun _ j₂' => if j₂' = j₀.1.2 then 1 else 0
    have hpt : partialTraceLeft (pureState (swap23Vec ψ')) = A * B := by
      ext j₂ j₂'
      simp only [partialTraceLeft_apply, pureState_apply, swap23Vec, Function.comp_apply,
        swap23Equiv, Equiv.coe_fn_symm_mk, hj₀]
      conv_rhs => rw [Matrix.mul_apply, Fintype.sum_unique]
      dsimp only [A, B]
      rw [Finset.sum_eq_single (j₀.1.1, j₀.2)]
      · by_cases h1 : j₂ = j₀.1.2 <;> by_cases h2 : j₂' = j₀.1.2 <;>
          simp [Prod.ext_iff, h1, h2]
      · intro j₁₃ _ hj
        have hne : ((j₁₃.1, j₂), j₁₃.2) ≠ j₀ := by
          intro heq
          rcases j₁₃ with ⟨j₁, j₃⟩; rcases j₀ with ⟨⟨j₀₁, j₀₂⟩, j₀₃⟩
          cases heq; exact hj rfl
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpt]
    calc (A * B).rank ≤ B.rank := Matrix.rank_mul_le_right A B
      _ ≤ Fintype.card Unit := Matrix.rank_le_card_height B
      _ = 1 := Fintype.card_unit
      _ ≤ 4 * Fintype.card κ₂ := by omega

/-! ### Component winning probability bounds -/

/-- Every three-player game has winning probability at most `1`. -/
theorem threePlayerGame_winProb_le_one {R Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃ : Type*}
    [Finite R] [Fintype A₁] [Fintype A₂] [Fintype A₃]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    (G : ThreePlayerGame R Q₁ Q₂ Q₃ A₁ A₂ A₃)
    (S : ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃) : G.winProb S ≤ 1 := by
  have : Fintype R := Fintype.ofFinite R
  rw [ThreePlayerGame.winProb_eq_sum]
  have hsum_seed : ∑ r : R, (G.seed r).toReal = 1 := by
    have h1 := G.seed.tsum_coe
    rw [tsum_fintype] at h1
    rw [← ENNReal.toReal_sum (fun r _ => G.seed.apply_ne_top r), h1, ENNReal.toReal_one]
  calc ∑ r : R, (G.seed r).toReal * ∑ a₁, ∑ a₂, ∑ a₃,
          (if G.accepts r a₁ a₂ a₃ = true then
            S.prob (G.query r).1 (G.query r).2.1 (G.query r).2.2 a₁ a₂ a₃ else 0)
      ≤ ∑ r : R, (G.seed r).toReal * 1 := by
        refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        calc ∑ a₁, ∑ a₂, ∑ a₃,
                (if G.accepts r a₁ a₂ a₃ = true then
                  S.prob (G.query r).1 (G.query r).2.1 (G.query r).2.2 a₁ a₂ a₃ else 0)
            ≤ ∑ a₁, ∑ a₂, ∑ a₃,
                S.prob (G.query r).1 (G.query r).2.1 (G.query r).2.2 a₁ a₂ a₃ :=
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
                by split_ifs; exacts [le_rfl, S.prob_nonneg ..]
          _ = 1 := S.sum_prob ..
    _ = 1 := by simp only [mul_one]; exact hsum_seed

/-- Succeeding with probability at least `1 - ε` in `G_{3EMB}` implies winning each of the four
parts `(a)`, `(b)`, `(c)`, and `(d)` with probability at least `1 - 4 * ε`. -/
theorem game3EMB_parts_winProb_ge {ιV ιA ιB : Type*}
    [Fintype ιV] [DecidableEq ιV] [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (S : ThreePlayerStrategy EmbQuestion EmbQuestion EmbQuestion PVAnswer PABAnswer PABAnswer
      ιV ιA ιB) {ε : ℝ} (hwin : 1 - ε ≤ game3EMB.winProb S) :
    1 - 4 * ε ≤ game3EMB_a.winProb S ∧
    1 - 4 * ε ≤ game3EMB_b.winProb S ∧
    1 - 4 * ε ≤ game3EMB_c.winProb S ∧
    1 - 4 * ε ≤ game3EMB_d.winProb S := by
  rw [game3EMB_winProb_eq_avg] at hwin
  have ha := threePlayerGame_winProb_le_one game3EMB_a S
  have hb := threePlayerGame_winProb_le_one game3EMB_b S
  have hc := threePlayerGame_winProb_le_one game3EMB_c S
  have hd := threePlayerGame_winProb_le_one game3EMB_d S
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### `P_V` observables, marginal POVMs, and ideal post-measurement states -/

/-- Binary observable `Π_{w,V} = Π_{w,V}^0 - Π_{w,V}^1` for `P_V`'s first answer bit `u`. -/
@[expose] noncomputable def pvBitUObs {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM PVAnswer κ) : Matrix κ κ ℂ :=
  ∑ p : PVAnswer, (signVal p.1 : ℂ) • M.effect p

theorem pvBitUObs_eq_sum {κ : Type*} [Fintype κ] [DecidableEq κ] (M : POVM PVAnswer κ) :
    pvBitUObs M = ∑ p : PVAnswer, (signVal p.1 : ℂ) • M.effect p := rfl

/-- Projector `Π_{w,V}^0 = (1/2)(1 + Π_{w,V})` onto `P_V`'s outcome `u = 0` (`false`). -/
@[expose] noncomputable def pvBitUProj0 {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM PVAnswer κ) : Matrix κ κ ℂ :=
  ∑ v : Bool × Bool, M.effect (false, v)

/-- Four-outcome marginal POVM for `P_V`'s answer `v = (v₁, v₂)` obtained by summing over `u`. -/
@[expose] noncomputable def pvMarginalPOVM {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM PVAnswer κ) : POVM (Bool × Bool) κ where
  effect v := M.effect (false, v) + M.effect (true, v)
  posSemidef v := (M.posSemidef (false, v)).add (M.posSemidef (true, v))
  sum_effect := by
    have h := M.sum_effect
    rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm] at h
    simpa only [Finset.sum_add_distrib] using h

theorem pvBitUProj0_eq_half_one_add {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM PVAnswer κ) : pvBitUProj0 M = (2⁻¹ : ℂ) • (1 + pvBitUObs M) := by
  have h1 : (1 : Matrix κ κ ℂ) = ∑ p : PVAnswer, M.effect p := M.sum_effect.symm
  rw [pvBitUObs, h1, ← Finset.sum_add_distrib, Finset.smul_sum, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  have htrue : ∑ v : Bool × Bool,
      (2⁻¹ : ℂ) • (M.effect (true, v) + (signVal true : ℂ) • M.effect (true, v)) = 0 :=
    Finset.sum_eq_zero fun v _ => by simp [signVal]
  have hfalse : ∑ v : Bool × Bool,
      (2⁻¹ : ℂ) • (M.effect (false, v) + (signVal false : ℂ) • M.effect (false, v)) =
      ∑ v : Bool × Bool, M.effect (false, v) :=
    Finset.sum_congr rfl fun v _ => by
      simp only [signVal, Bool.false_eq_true, ite_false, Complex.ofReal_one, one_smul]
      module
  rw [htrue, add_zero, hfalse, pvBitUProj0]

theorem isBinaryObs_pvBitUObs {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM PVAnswer κ) (hM : M.toMeasurement.IsProjective) :
    IsBinaryObs (pvBitUObs M) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, pvBitUObs, conjTranspose_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [conjTranspose_smul, (M.posSemidef p).isHermitian.eq]
    simp
  · rw [pvBitUObs, Matrix.sum_mul]
    simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hinner : ∀ p : PVAnswer,
        ∑ q : PVAnswer, ((signVal p.1 : ℂ) * (signVal q.1 : ℂ)) • (M.effect p * M.effect q) =
          M.effect p := fun p => by
      rw [Finset.sum_eq_single p]
      · have hp : M.effect p * M.effect p = M.effect p := hM p
        rw [hp, ← Complex.ofReal_mul, signVal_mul_self, Complex.ofReal_one, one_smul]
      · intro q _ hqp
        rw [projective_effect_mul_of_ne M hM (Ne.symm hqp), smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    exact M.sum_effect

theorem isProjective_pvMarginalPOVM {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM PVAnswer κ) (hM : M.toMeasurement.IsProjective) :
    (pvMarginalPOVM M).toMeasurement.IsProjective := by
  intro v
  have hf : M.effect (false, v) * M.effect (false, v) = M.effect (false, v) := hM (false, v)
  have ht : M.effect (true, v) * M.effect (true, v) = M.effect (true, v) := hM (true, v)
  change (M.effect (false, v) + M.effect (true, v)) *
      (M.effect (false, v) + M.effect (true, v)) = M.effect (false, v) + M.effect (true, v)
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hf, ht,
    projective_effect_mul_of_ne M hM (by simp), projective_effect_mul_of_ne M hM (by simp),
    add_zero, zero_add]

theorem pvBitUProj0_isHermitian {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM PVAnswer κ) : (pvBitUProj0 M).IsHermitian := by
  rw [Matrix.IsHermitian, pvBitUProj0, conjTranspose_sum]
  exact Finset.sum_congr rfl fun v _ => (M.posSemidef (false, v)).isHermitian.eq

theorem pvBitUProj0_mul_self {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM PVAnswer κ) (hM : M.toMeasurement.IsProjective) :
    pvBitUProj0 M * pvBitUProj0 M = pvBitUProj0 M := by
  rw [pvBitUProj0, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.mul_sum, Finset.sum_eq_single v]
  · exact hM (false, v)
  · intro w _ hw
    exact projective_effect_mul_of_ne M hM (by simp [Ne.symm hw])
  · intro h; exact absurd (Finset.mem_univ _) h

theorem pvBitUProj0_mul_pvMarginalPOVM_effect {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM PVAnswer κ) (hM : M.toMeasurement.IsProjective) (v : Bool × Bool) :
    pvBitUProj0 M * (pvMarginalPOVM M).effect v = M.effect (false, v) := by
  have hf : M.effect (false, v) * M.effect (false, v) = M.effect (false, v) := hM (false, v)
  change (∑ w : Bool × Bool, M.effect (false, w)) *
      (M.effect (false, v) + M.effect (true, v)) = M.effect (false, v)
  rw [Matrix.sum_mul]
  rw [Finset.sum_eq_single v]
  · rw [Matrix.mul_add, hf, projective_effect_mul_of_ne M hM (by simp), add_zero]
  · intro w _ hw
    rw [Matrix.mul_add, projective_effect_mul_of_ne M hM (by simp [hw]),
      projective_effect_mul_of_ne M hM (by simp), add_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem commute_pvBitUProj0_pvMarginalPOVM_effect {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM PVAnswer κ) (hM : M.toMeasurement.IsProjective) (v : Bool × Bool) :
    Commute (pvBitUProj0 M) ((pvMarginalPOVM M).effect v) := by
  change pvBitUProj0 M * (pvMarginalPOVM M).effect v = (pvMarginalPOVM M).effect v * pvBitUProj0 M
  have hl := pvBitUProj0_mul_pvMarginalPOVM_effect M hM v
  have hr : (pvMarginalPOVM M).effect v * pvBitUProj0 M = M.effect (false, v) := by
    have h := congrArg Matrix.conjTranspose hl
    rw [conjTranspose_mul, ((pvMarginalPOVM M).posSemidef v).isHermitian.eq,
      (pvBitUProj0_isHermitian M).eq, (M.posSemidef (false, v)).isHermitian.eq] at h
    exact h
  rw [hl, hr]

theorem commute_pvBitUProj0_msObs {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM PVAnswer κ) (hM : M.toMeasurement.IsProjective) (q : MSQuestion) (k : Fin 3) :
    Commute (pvBitUProj0 M) (msObs (pvMarginalPOVM M) q k) := by
  change pvBitUProj0 M * msObs (pvMarginalPOVM M) q k = msObs (pvMarginalPOVM M) q k * pvBitUProj0 M
  rw [msObs_eq_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, (commute_pvBitUProj0_pvMarginalPOVM_effect M hM v).eq]

/-- Ideal binary observable `Π'_V = (σ_z ⊗ |0⟩⟨0| + σ_x ⊗ |1⟩⟨1|) ⊗ 1_{J_V}` on `P_V`. -/
@[expose] noncomputable def idealPiV (J₁ : Type*) [DecidableEq J₁] :
    Matrix ((Bool × Bool) × J₁) ((Bool × Bool) × J₁) ℂ :=
  (sigmaZ ⊗ₖ pureState ket0 + sigmaX ⊗ₖ pureState ket1) ⊗ₖ (1 : Matrix J₁ J₁ ℂ)

/-- Ideal partner binary observable `R_{AB} = σ_{z,A₁} ⊗ |0⟩⟨0|_{A₂} + σ_{x,A₁} ⊗ |1⟩⟨1|_{A₂} ⊗
σ_{x,B₁}` acting on `A, B`. -/
@[expose] noncomputable def idealRAB (J₁ J₂ J₃ : Type*)
    [DecidableEq J₁] [DecidableEq J₂] [DecidableEq J₃] :
    Matrix ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃))
      ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃)) ℂ :=
  tripleKron (1 : Matrix ((Bool × Bool) × J₁) ((Bool × Bool) × J₁) ℂ)
      ((sigmaZ ⊗ₖ pureState ket0) ⊗ₖ (1 : Matrix J₂ J₂ ℂ))
      (1 : Matrix ((Bool × Bool) × J₃) ((Bool × Bool) × J₃) ℂ) +
    tripleKron (1 : Matrix ((Bool × Bool) × J₁) ((Bool × Bool) × J₁) ℂ)
      ((sigmaX ⊗ₖ pureState ket1) ⊗ₖ (1 : Matrix J₂ J₂ ℂ))
      ((sigmaX ⊗ₖ (1 : Matrix Bool Bool ℂ)) ⊗ₖ (1 : Matrix J₃ J₃ ℂ))

/-- Normalized branch `0` state `|00⟩_{V₁V₂} |00⟩_{A₁B₁} |00⟩_{A₂B₂} |ψ'⟩` of `|ψ''_ideal⟩`. -/
@[expose] noncomputable def embBranch0 {J₁ J₂ J₃ : Type*}
    (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)) :
    EuclideanSpace ℂ ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃)) :=
  WithLp.toLp 2 fun p =>
    ket0.ofLp p.1.1.1.1 * ket0.ofLp p.1.1.1.2 *
    ket0.ofLp p.1.2.1.1 * ket0.ofLp p.1.2.1.2 *
    ket0.ofLp p.2.1.1 * ket0.ofLp p.2.1.2 *
    ψ'.ofLp ((p.1.1.2, p.1.2.2), p.2.2)

/-- Normalized branch `1` state `|+⟩_{V₁}|1⟩_{V₂} |EPR⟩_{A₁B₁} |11⟩_{A₂B₂} |ψ'⟩` of
`|ψ''_ideal⟩`. -/
@[expose] noncomputable def embBranch1 {J₁ J₂ J₃ : Type*}
    (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)) :
    EuclideanSpace ℂ ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃)) :=
  WithLp.toLp 2 fun p =>
    ketPlus.ofLp p.1.1.1.1 * ket1.ofLp p.1.1.1.2 *
    eprState.ofLp (p.1.2.1.1, p.2.1.1) *
    ket1.ofLp p.1.2.1.2 * ket1.ofLp p.2.1.2 *
    ψ'.ofLp ((p.1.1.2, p.1.2.2), p.2.2)

/-- Normalized ideal post-measurement state `|ψ''_ideal⟩ = (|u₀⟩ + |u₁⟩) / √2` after `P_V` outputs
`u = 0`. -/
@[expose] noncomputable def idealPostState {J₁ J₂ J₃ : Type*}
    (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)) :
    EuclideanSpace ℂ ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃)) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (embBranch0 ψ' + embBranch1 ψ')

theorem embBranch0_ofLp {J₁ J₂ J₃ : Type*} (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃))
    (p : (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃)) :
    (embBranch0 ψ').ofLp p =
      ket0.ofLp p.1.1.1.1 * ket0.ofLp p.1.1.1.2 *
      ket0.ofLp p.1.2.1.1 * ket0.ofLp p.1.2.1.2 *
      ket0.ofLp p.2.1.1 * ket0.ofLp p.2.1.2 *
      ψ'.ofLp ((p.1.1.2, p.1.2.2), p.2.2) := rfl

theorem embBranch1_ofLp {J₁ J₂ J₃ : Type*} (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃))
    (p : (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃)) :
    (embBranch1 ψ').ofLp p =
      ketPlus.ofLp p.1.1.1.1 * ket1.ofLp p.1.1.1.2 *
      eprState.ofLp (p.1.2.1.1, p.2.1.1) *
      ket1.ofLp p.1.2.1.2 * ket1.ofLp p.2.1.2 *
      ψ'.ofLp ((p.1.1.2, p.1.2.2), p.2.2) := rfl

theorem idealPostState_eq {J₁ J₂ J₃ : Type*} (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)) :
    idealPostState ψ' = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (embBranch0 ψ' + embBranch1 ψ') := rfl

theorem norm_embBranch0 {J₁ J₂ J₃ : Type*} [Fintype J₁] [Fintype J₂] [Fintype J₃]
    {ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)} (hψ' : ‖ψ'‖ = 1) :
    ‖embBranch0 ψ'‖ = 1 := by
  let e := tripleRegroupEquiv (Bool × Bool) J₁ (Bool × Bool) J₂ (Bool × Bool) J₃
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ p, ‖(embBranch0 ψ').ofLp p‖ ^ 2 = 1 := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hq : ∑ q : ((Bool × Bool) × (Bool × Bool)) × (Bool × Bool),
        ‖ket0.ofLp q.1.1.1 * ket0.ofLp q.1.1.2 * ket0.ofLp q.1.2.1 * ket0.ofLp q.1.2.2 *
          ket0.ofLp q.2.1 * ket0.ofLp q.2.2‖ ^ 2 = 1 := by
      simp [Fintype.sum_prod_type, ket0_apply]
    have hψ2 : ∑ j : (J₁ × J₂) × J₃, ‖ψ'.ofLp j‖ ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hψ'
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
      simpa using h
    have hrow : ∀ q : ((Bool × Bool) × (Bool × Bool)) × (Bool × Bool),
        ∑ j : (J₁ × J₂) × J₃, ‖(embBranch0 ψ').ofLp (e.symm (q, j))‖ ^ 2 =
          ‖ket0.ofLp q.1.1.1 * ket0.ofLp q.1.1.2 * ket0.ofLp q.1.2.1 * ket0.ofLp q.1.2.2 *
            ket0.ofLp q.2.1 * ket0.ofLp q.2.2‖ ^ 2 := fun q => by
      simp only [embBranch0, e, tripleRegroupEquiv_symm_apply, norm_mul, mul_pow]
      rw [← Finset.mul_sum, hψ2, mul_one]
    simp_rw [hrow]; exact hq
  rw [hsum, Real.sqrt_one]

theorem norm_embBranch1 {J₁ J₂ J₃ : Type*} [Fintype J₁] [Fintype J₂] [Fintype J₃]
    {ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)} (hψ' : ‖ψ'‖ = 1) :
    ‖embBranch1 ψ'‖ = 1 := by
  let e := tripleRegroupEquiv (Bool × Bool) J₁ (Bool × Bool) J₂ (Bool × Bool) J₃
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ p, ‖(embBranch1 ψ').ofLp p‖ ^ 2 = 1 := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hq : ∑ q : ((Bool × Bool) × (Bool × Bool)) × (Bool × Bool),
        ‖ketPlus.ofLp q.1.1.1 * ket1.ofLp q.1.1.2 * eprState.ofLp (q.1.2.1, q.2.1) *
          ket1.ofLp q.1.2.2 * ket1.ofLp q.2.2‖ ^ 2 = 1 := by
      have hsq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
        rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
      simp only [Fintype.sum_prod_type, norm_mul, mul_pow, ketPlus_apply, ket1_apply,
        eprState_apply, Fintype.sum_bool]
      norm_num [hsq]
    have hψ2 : ∑ j : (J₁ × J₂) × J₃, ‖ψ'.ofLp j‖ ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hψ'
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
      simpa using h
    have hrow : ∀ q : ((Bool × Bool) × (Bool × Bool)) × (Bool × Bool),
        ∑ j : (J₁ × J₂) × J₃, ‖(embBranch1 ψ').ofLp (e.symm (q, j))‖ ^ 2 =
          ‖ketPlus.ofLp q.1.1.1 * ket1.ofLp q.1.1.2 * eprState.ofLp (q.1.2.1, q.2.1) *
            ket1.ofLp q.1.2.2 * ket1.ofLp q.2.2‖ ^ 2 := fun q => by
      simp only [embBranch1, e, tripleRegroupEquiv_symm_apply, norm_mul, mul_pow]
      rw [← Finset.mul_sum, hψ2, mul_one]
    simp_rw [hrow]; exact hq
  rw [hsum, Real.sqrt_one]

theorem inner_embBranch0_embBranch1 {J₁ J₂ J₃ : Type*} [Fintype J₁] [Fintype J₂] [Fintype J₃]
    (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)) :
    inner ℂ (embBranch0 ψ') (embBranch1 ψ') = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  refine Finset.sum_eq_zero fun ⟨⟨⟨⟨v₁, v₂⟩, j₁⟩, ⟨⟨a₁, a₂⟩, j₂⟩⟩, ⟨⟨b₁, b₂⟩, j₃⟩⟩ _ => ?_
  cases v₂ <;> simp [embBranch0, embBranch1, ket0_apply, ket1_apply]

theorem norm_idealPostState {J₁ J₂ J₃ : Type*} [Fintype J₁] [Fintype J₂] [Fintype J₃]
    {ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)} (hψ' : ‖ψ'‖ = 1) :
    ‖idealPostState ψ'‖ = 1 := by
  rw [idealPostState, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))]
  have hsq : ‖embBranch0 ψ' + embBranch1 ψ'‖ ^ 2 = 2 := by
    rw [norm_add_sq (𝕜 := ℂ), norm_embBranch0 hψ', norm_embBranch1 hψ',
      inner_embBranch0_embBranch1]
    norm_num
  have hnorm : ‖embBranch0 ψ' + embBranch1 ψ'‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [hnorm, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne']

private theorem tripleOp1_idJ_mulVec {J₁ J₂ J₃ : Type*} [Fintype J₁] [DecidableEq J₁]
    [Fintype J₂] [DecidableEq J₂] [Fintype J₃] [DecidableEq J₃]
    (M₁ : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (f : (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃) → ℂ)
    (q₁ q₂ q₃ : Bool × Bool) (j₁ : J₁) (j₂ : J₂) (j₃ : J₃) :
    (tripleOp1 (M₁ ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) *ᵥ f) (((q₁, j₁), (q₂, j₂)), (q₃, j₃)) =
      ∑ p₁ : Bool × Bool, M₁ q₁ p₁ * f (((p₁, j₁), (q₂, j₂)), (q₃, j₃)) := by
  simp only [mulVec, dotProduct, tripleOp1_apply]
  rw [Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext x₁₂
    rw [Finset.sum_eq_single (q₃, j₃) (fun _ _ h => by simp [Ne.symm h]) (by simp)]
  rw [Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext x₁
    rw [Finset.sum_eq_single (q₂, j₂) (fun _ _ h => by simp [Ne.symm h]) (by simp)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [Finset.sum_eq_single j₁ (fun _ _ h => by simp [Ne.symm h]) (by simp)]
  simp

private theorem tripleOp2_idJ_mulVec {J₁ J₂ J₃ : Type*} [Fintype J₁] [DecidableEq J₁]
    [Fintype J₂] [DecidableEq J₂] [Fintype J₃] [DecidableEq J₃]
    (M₂ : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (f : (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃) → ℂ)
    (q₁ q₂ q₃ : Bool × Bool) (j₁ : J₁) (j₂ : J₂) (j₃ : J₃) :
    (tripleOp2 (M₂ ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) *ᵥ f) (((q₁, j₁), (q₂, j₂)), (q₃, j₃)) =
      ∑ p₂ : Bool × Bool, M₂ q₂ p₂ * f (((q₁, j₁), (p₂, j₂)), (q₃, j₃)) := by
  simp only [mulVec, dotProduct, tripleOp2_apply]
  rw [Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext x₁₂
    rw [Finset.sum_eq_single (q₃, j₃) (fun _ _ h => by simp [Ne.symm h]) (by simp)]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (q₁, j₁) (fun _ _ h => Finset.sum_eq_zero fun _ _ => by
    simp [Ne.symm h]) (by simp)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p₂ _ => ?_
  rw [Finset.sum_eq_single j₂ (fun _ _ h => by simp [Ne.symm h]) (by simp)]
  simp

private theorem tripleKron_one_idJ_mulVec {J₁ J₂ J₃ : Type*} [Fintype J₁] [DecidableEq J₁]
    [Fintype J₂] [DecidableEq J₂] [Fintype J₃] [DecidableEq J₃]
    (M₂ M₃ : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (f : (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃) → ℂ)
    (q₁ q₂ q₃ : Bool × Bool) (j₁ : J₁) (j₂ : J₂) (j₃ : J₃) :
    (tripleKron (1 : Matrix ((Bool × Bool) × J₁) ((Bool × Bool) × J₁) ℂ)
        (M₂ ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) (M₃ ⊗ₖ (1 : Matrix J₃ J₃ ℂ)) *ᵥ f)
        (((q₁, j₁), (q₂, j₂)), (q₃, j₃)) =
      ∑ p₂ : Bool × Bool, ∑ p₃ : Bool × Bool,
        M₂ q₂ p₂ * M₃ q₃ p₃ * f (((q₁, j₁), (p₂, j₂)), (p₃, j₃)) := by
  simp only [mulVec, dotProduct, tripleKron]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (q₁, j₁) (fun _ _ h => Finset.sum_eq_zero fun _ _ =>
    Finset.sum_eq_zero fun _ _ => by simp [Ne.symm h]) (by simp)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p₂ _ => ?_
  rw [Finset.sum_eq_single j₂ (fun _ _ h => Finset.sum_eq_zero fun _ _ => by
    simp [Ne.symm h]) (by simp)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p₃ _ => ?_
  rw [Finset.sum_eq_single j₃ (fun _ _ h => by simp [Ne.symm h]) (by simp)]
  simp

private theorem sum_pauliIZ_mul (q : Bool × Bool) (g : Bool × Bool → ℂ) :
    ∑ p : Bool × Bool, pauliIZ q p * g p = (if q.2 then -1 else 1) * g q := by
  rcases q with ⟨q₁, q₂⟩
  cases q₁ <;> cases q₂ <;> simp [Fintype.sum_prod_type, sigmaI_apply, sigmaZ_apply]

private theorem sum_pauliZI_mul (q : Bool × Bool) (g : Bool × Bool → ℂ) :
    ∑ p : Bool × Bool, pauliZI q p * g p = (if q.1 then -1 else 1) * g q := by
  rcases q with ⟨q₁, q₂⟩
  cases q₁ <;> cases q₂ <;> simp [Fintype.sum_prod_type, sigmaI_apply, sigmaZ_apply]

private theorem sum_pauliXI_mul (q : Bool × Bool) (g : Bool × Bool → ℂ) :
    ∑ p : Bool × Bool, pauliXI q p * g p = g (!q.1, q.2) := by
  rcases q with ⟨q₁, q₂⟩
  cases q₁ <;> cases q₂ <;> simp [Fintype.sum_prod_type, sigmaI_apply, sigmaX_apply]

private theorem sum_sigmaZ_ket0_mul (q : Bool × Bool) (g : Bool × Bool → ℂ) :
    ∑ p : Bool × Bool, (sigmaZ ⊗ₖ pureState ket0) q p * g p =
      if q.2 = false then (if q.1 then -1 else 1) * g q else 0 := by
  rcases q with ⟨q₁, q₂⟩
  cases q₁ <;> cases q₂ <;>
    simp [Fintype.sum_prod_type, sigmaZ_apply, pureState_apply, ket0_apply]

private theorem sum_sigmaX_ket1_mul (q : Bool × Bool) (g : Bool × Bool → ℂ) :
    ∑ p : Bool × Bool, (sigmaX ⊗ₖ pureState ket1) q p * g p =
      if q.2 = true then g (!q.1, true) else 0 := by
  rcases q with ⟨q₁, q₂⟩
  cases q₁ <;> cases q₂ <;>
    simp [Fintype.sum_prod_type, sigmaX_apply, pureState_apply, ket1_apply]

private theorem sum_idealPiV_mul (q : Bool × Bool) (g : Bool × Bool → ℂ) :
    ∑ p : Bool × Bool, (sigmaZ ⊗ₖ pureState ket0 + sigmaX ⊗ₖ pureState ket1) q p * g p =
      (if q.2 = false then (if q.1 then -1 else 1) * g q else 0) +
      (if q.2 = true then g (!q.1, true) else 0) := by
  simp_rw [Matrix.add_apply, add_mul, Finset.sum_add_distrib, sum_sigmaZ_ket0_mul,
    sum_sigmaX_ket1_mul]

private theorem sum_idealPiV_proj0_mul (q : Bool × Bool) (g : Bool × Bool → ℂ) :
    ∑ p : Bool × Bool,
        ((2⁻¹ : ℂ) • (1 + (sigmaZ ⊗ₖ pureState ket0 + sigmaX ⊗ₖ pureState ket1))) q p * g p =
      (2⁻¹ : ℂ) * (g q + (if q.2 = false then (if q.1 then -1 else 1) * g q else 0) +
        (if q.2 = true then g (!q.1, true) else 0)) := by
  rcases q with ⟨q₁, q₂⟩
  cases q₁ <;> cases q₂ <;>
    simp [Fintype.sum_prod_type, sigmaZ_apply, sigmaX_apply, pureState_apply,
      ket0_apply, ket1_apply] <;> ring

private theorem twoGHZTargetState_apply_explicit {J₁ J₂ J₃ : Type*}
    (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃))
    (v₁ v₂ a₁ a₂ b₁ b₂ : Bool) (j₁ : J₁) (j₂ : J₂) (j₃ : J₃) :
    (twoGHZTargetState ψ').ofLp ((((v₁, v₂), j₁), ((a₁, a₂), j₂)), ((b₁, b₂), j₃)) =
      ghzState.ofLp ((v₁, a₁), b₁) * ghzState.ofLp ((v₂, a₂), b₂) * ψ'.ofLp ((j₁, j₂), j₃) := by
  simp [twoGHZTargetState_ofLp, twoGHZState_ofLp, prodState_apply, twoGHZRegroupEquiv_apply,
    tripleRegroupEquiv_apply]

theorem idealRAB_mulVec_twoGHZTargetState {J₁ J₂ J₃ : Type*}
    [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [Fintype J₃] [DecidableEq J₃]
    (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)) :
    idealRAB J₁ J₂ J₃ *ᵥ (twoGHZTargetState ψ').ofLp =
      tripleOp1 (idealPiV J₁) *ᵥ (twoGHZTargetState ψ').ofLp := by
  ext ⟨⟨⟨⟨v₁, v₂⟩, j₁⟩, ⟨⟨a₁, a₂⟩, j₂⟩⟩, ⟨⟨b₁, b₂⟩, j₃⟩⟩
  rw [idealRAB, add_mulVec, Pi.add_apply, idealPiV]
  have h1 : tripleKron (1 : Matrix ((Bool × Bool) × J₁) ((Bool × Bool) × J₁) ℂ)
      ((sigmaZ ⊗ₖ pureState ket0) ⊗ₖ (1 : Matrix J₂ J₂ ℂ))
      (1 : Matrix ((Bool × Bool) × J₃) ((Bool × Bool) × J₃) ℂ) =
      tripleOp2 ((sigmaZ ⊗ₖ pureState ket0) ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) := rfl
  rw [h1, tripleOp2_idJ_mulVec, tripleKron_one_idJ_mulVec, tripleOp1_idJ_mulVec,
    sum_sigmaZ_ket0_mul, sum_idealPiV_mul]
  have hmid : ∑ p₂ : Bool × Bool, ∑ p₃ : Bool × Bool,
      (sigmaX ⊗ₖ pureState ket1) (a₁, a₂) p₂ * (sigmaX ⊗ₖ (1 : Matrix Bool Bool ℂ)) (b₁, b₂) p₃ *
        (twoGHZTargetState ψ').ofLp ((((v₁, v₂), j₁), (p₂, j₂)), (p₃, j₃)) =
      if a₂ = true then
        (twoGHZTargetState ψ').ofLp ((((v₁, v₂), j₁), ((!a₁, true), j₂)), ((!b₁, b₂), j₃))
      else 0 := by
    have hin : ∀ p₂ : Bool × Bool,
        ∑ p₃ : Bool × Bool, (sigmaX ⊗ₖ pureState ket1) (a₁, a₂) p₂ *
          (sigmaX ⊗ₖ (1 : Matrix Bool Bool ℂ)) (b₁, b₂) p₃ *
          (twoGHZTargetState ψ').ofLp ((((v₁, v₂), j₁), (p₂, j₂)), (p₃, j₃)) =
        (sigmaX ⊗ₖ pureState ket1) (a₁, a₂) p₂ *
          (twoGHZTargetState ψ').ofLp ((((v₁, v₂), j₁), (p₂, j₂)), ((!b₁, b₂), j₃)) := fun p₂ => by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      simpa only [pauliXI_eq_kronecker] using sum_pauliXI_mul (b₁, b₂)
        (fun p₃ => (twoGHZTargetState ψ').ofLp ((((v₁, v₂), j₁), (p₂, j₂)), (p₃, j₃)))
    simp_rw [hin, sum_sigmaX_ket1_mul]
  rw [hmid]
  simp only [twoGHZTargetState_apply_explicit]
  cases v₁ <;> cases v₂ <;> cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    simp [ghzState_apply]

theorem idealPiV_proj0_mulVec_twoGHZTargetState {J₁ J₂ J₃ : Type*}
    [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [Fintype J₃] [DecidableEq J₃]
    (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)) :
    tripleOp1 ((2⁻¹ : ℂ) • (1 + idealPiV J₁)) *ᵥ (twoGHZTargetState ψ').ofLp =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (idealPostState ψ').ofLp := by
  ext ⟨⟨⟨⟨v₁, v₂⟩, j₁⟩, ⟨⟨a₁, a₂⟩, j₂⟩⟩, ⟨⟨b₁, b₂⟩, j₃⟩⟩
  have hM : (2⁻¹ : ℂ) • (1 + idealPiV J₁) =
      ((2⁻¹ : ℂ) • (1 + (sigmaZ ⊗ₖ pureState ket0 + sigmaX ⊗ₖ pureState ket1))) ⊗ₖ
        (1 : Matrix J₁ J₁ ℂ) := by
    symm; rw [smul_kronecker, add_kronecker, one_kronecker_one, idealPiV]
  rw [hM, tripleOp1_idJ_mulVec, sum_idealPiV_proj0_mul]
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 2⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsq4 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 4 = 4⁻¹ := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]; norm_num
  simp only [twoGHZTargetState_apply_explicit, idealPostState, embBranch0, embBranch1,
    WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ket0_apply,
    ket1_apply, ketPlus_apply, eprState_apply]
  cases v₁ <;> cases v₂ <;> cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    simp [ghzState_apply] <;> ring_nf <;> simp only [hsq2, hsq4] <;> ring

theorem pauliIZ_mulVec_embBranch0 {J₁ J₂ J₃ : Type*}
    [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [Fintype J₃] [DecidableEq J₃]
    (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)) :
    tripleOp1 (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) *ᵥ (embBranch0 ψ').ofLp =
      (embBranch0 ψ').ofLp := by
  ext ⟨⟨⟨⟨v₁, v₂⟩, j₁⟩, ⟨⟨a₁, a₂⟩, j₂⟩⟩, ⟨⟨b₁, b₂⟩, j₃⟩⟩
  rw [tripleOp1_idJ_mulVec, sum_pauliIZ_mul]
  cases v₂ <;> simp [embBranch0, ket0_apply]

theorem pauliIZ_mulVec_embBranch1 {J₁ J₂ J₃ : Type*}
    [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [Fintype J₃] [DecidableEq J₃]
    (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)) :
    tripleOp1 (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) *ᵥ (embBranch1 ψ').ofLp =
      -((embBranch1 ψ').ofLp) := by
  ext ⟨⟨⟨⟨v₁, v₂⟩, j₁⟩, ⟨⟨a₁, a₂⟩, j₂⟩⟩, ⟨⟨b₁, b₂⟩, j₃⟩⟩
  rw [tripleOp1_idJ_mulVec, sum_pauliIZ_mul]
  cases v₂ <;> cases a₂ <;> cases b₂ <;> simp [embBranch1, ket1_apply]

theorem pauliIZ_stabilizes_twoGHZTargetState {J₁ J₂ J₃ : Type*}
    [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [Fintype J₃] [DecidableEq J₃]
    (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)) :
    tripleOp2 (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) *ᵥ (twoGHZTargetState ψ').ofLp =
      tripleOp1 (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) *ᵥ (twoGHZTargetState ψ').ofLp := by
  ext ⟨⟨⟨⟨v₁, v₂⟩, j₁⟩, ⟨⟨a₁, a₂⟩, j₂⟩⟩, ⟨⟨b₁, b₂⟩, j₃⟩⟩
  rw [tripleOp2_idJ_mulVec, tripleOp1_idJ_mulVec, sum_pauliIZ_mul, sum_pauliIZ_mul]
  simp only [twoGHZTargetState_apply_explicit]
  cases v₂ <;> cases a₂ <;> cases b₂ <;> simp [ghzState_apply]

theorem pauliZI_stabilizes_twoGHZTargetState {J₁ J₂ J₃ : Type*}
    [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [Fintype J₃] [DecidableEq J₃]
    (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)) :
    tripleOp2 (pauliZI ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) *ᵥ (twoGHZTargetState ψ').ofLp =
      tripleOp1 (pauliZI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) *ᵥ (twoGHZTargetState ψ').ofLp := by
  ext ⟨⟨⟨⟨v₁, v₂⟩, j₁⟩, ⟨⟨a₁, a₂⟩, j₂⟩⟩, ⟨⟨b₁, b₂⟩, j₃⟩⟩
  rw [tripleOp2_idJ_mulVec, tripleOp1_idJ_mulVec, sum_pauliZI_mul, sum_pauliZI_mul]
  simp only [twoGHZTargetState_apply_explicit]
  cases v₁ <;> cases a₁ <;> cases b₁ <;> simp [ghzState_apply]

theorem pauliXI_stabilizes_twoGHZTargetState {J₁ J₂ J₃ : Type*}
    [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [Fintype J₃] [DecidableEq J₃]
    (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)) :
    tripleKron (1 : Matrix ((Bool × Bool) × J₁) ((Bool × Bool) × J₁) ℂ)
        (pauliXI ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) (pauliXI ⊗ₖ (1 : Matrix J₃ J₃ ℂ)) *ᵥ
        (twoGHZTargetState ψ').ofLp =
      tripleOp1 (pauliXI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) *ᵥ (twoGHZTargetState ψ').ofLp := by
  ext ⟨⟨⟨⟨v₁, v₂⟩, j₁⟩, ⟨⟨a₁, a₂⟩, j₂⟩⟩, ⟨⟨b₁, b₂⟩, j₃⟩⟩
  rw [tripleKron_one_idJ_mulVec, tripleOp1_idJ_mulVec, sum_pauliXI_mul]
  have h2 : ∑ p₂ : Bool × Bool, ∑ p₃ : Bool × Bool,
      pauliXI (a₁, a₂) p₂ * pauliXI (b₁, b₂) p₃ *
        (twoGHZTargetState ψ').ofLp ((((v₁, v₂), j₁), (p₂, j₂)), (p₃, j₃)) =
      (twoGHZTargetState ψ').ofLp ((((v₁, v₂), j₁), ((!a₁, a₂), j₂)), ((!b₁, b₂), j₃)) := by
    have hrw : ∀ p₂ : Bool × Bool,
        ∑ p₃ : Bool × Bool, pauliXI (a₁, a₂) p₂ * pauliXI (b₁, b₂) p₃ *
          (twoGHZTargetState ψ').ofLp ((((v₁, v₂), j₁), (p₂, j₂)), (p₃, j₃)) =
        pauliXI (a₁, a₂) p₂ *
          (twoGHZTargetState ψ').ofLp ((((v₁, v₂), j₁), (p₂, j₂)), ((!b₁, b₂), j₃)) := fun p₂ => by
      simp_rw [mul_assoc, ← Finset.mul_sum, sum_pauliXI_mul]
    simp_rw [hrw, sum_pauliXI_mul]
  rw [h2]
  simp only [twoGHZTargetState_apply_explicit]
  cases v₁ <;> cases a₁ <;> cases b₁ <;> simp [ghzState_apply]

theorem pauliIZ_stabilizes_idealPostState {J₁ J₂ J₃ : Type*}
    [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [Fintype J₃] [DecidableEq J₃]
    (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)) :
    tripleOp2 (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) *ᵥ (idealPostState ψ').ofLp =
      tripleOp1 (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) *ᵥ (idealPostState ψ').ofLp := by
  ext ⟨⟨⟨⟨v₁, v₂⟩, j₁⟩, ⟨⟨a₁, a₂⟩, j₂⟩⟩, ⟨⟨b₁, b₂⟩, j₃⟩⟩
  rw [tripleOp2_idJ_mulVec, tripleOp1_idJ_mulVec, sum_pauliIZ_mul, sum_pauliIZ_mul]
  cases v₂ <;> cases a₂ <;> simp [idealPostState, embBranch0, embBranch1, ket0_apply, ket1_apply]

/-! ### Lifting `IsOpIsometric` bounds through `povmExtendIsometry` and norm utilities -/

/-- Extending a Magic Square POVM through an isometry `W` intertwines `msObs` with `W`. -/
theorem msObs_povmExtendIsometry_mul {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (M : POVM (Bool × Bool) ι) (W : Matrix ι' ι ℂ)
    (hW : IsMatrixIsometry W) (a₀ : Bool × Bool) (q : MSQuestion) (k : Fin 3) :
    msObs (povmExtendIsometry M W hW a₀) q k * W = W * msObs M q k := by
  rw [msObs_eq_sum, msObs_eq_sum, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, povmExtendIsometry_mul]

/-- Converts a player-2 `IsOpIsometric3₂` bound on `ψ` into a norm difference bound for the lifted
binary observable `O_ext` vs. `T` on the isometrically mapped state `tripleKron V₁ V₂ V₃ *ᵥ ψ`. -/
theorem norm_tripleOp2_sub_of_isOpIsometric {ι₁ ι₂ ι₃ κ₁ κ₂ κ₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂] [Fintype κ₃] [DecidableEq κ₃]
    {ψ : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)} (hψ : ‖ψ‖ = 1)
    {V₁ : Matrix κ₁ ι₁ ℂ} {V₂ : Matrix κ₂ ι₂ ℂ} {V₃ : Matrix κ₃ ι₃ ℂ}
    (hV₁ : IsMatrixIsometry V₁) (hV₂ : IsMatrixIsometry V₂) (hV₃ : IsMatrixIsometry V₃)
    {O : Matrix ι₂ ι₂ ℂ} {O_ext T : Matrix κ₂ κ₂ ℂ}
    (hO : IsBinaryObs O) (hOe : IsBinaryObs O_ext) (hT : IsBinaryObs T)
    (hinter : O_ext * V₂ = V₂ * O) {δ : ℝ}
    (hiso : IsOpIsometric3₂ ψ δ O T V₂) :
    ‖(WithLp.toLp 2 (tripleOp2 (O_ext - T) *ᵥ (tripleKron V₁ V₂ V₃ *ᵥ ψ.ofLp)) :
      EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃))‖ ≤ Real.sqrt (2 * δ) := by
  let ψ_ext : EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃) :=
    WithLp.toLp 2 (tripleKron V₁ V₂ V₃ *ᵥ ψ.ofLp)
  have hψ_ext : ‖ψ_ext‖ = 1 := by
    dsimp only [ψ_ext, tripleKron]
    rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self ((hV₁.kronecker hV₂).kronecker hV₃), hψ]
  let u : EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃) := WithLp.toLp 2 (tripleOp2 O_ext *ᵥ ψ_ext.ofLp)
  let v : EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃) := WithLp.toLp 2 (tripleOp2 T *ᵥ ψ_ext.ofLp)
  have hsub : (WithLp.toLp 2 (tripleOp2 (O_ext - T) *ᵥ (tripleKron V₁ V₂ V₃ *ᵥ ψ.ofLp)) :
      EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃)) = u - v := by
    ext p; change (tripleKron 1 (O_ext - T) 1 *ᵥ ψ_ext.ofLp) p = _
    rw [tripleKron_sub_mid, sub_mulVec]; rfl
  have hu : ‖u‖ = 1 := by
    have hbin : IsBinaryObs (tripleOp2 (ι₁ := κ₁) (ι₃ := κ₃) O_ext) :=
      (isBinaryObs_one.kronecker hOe).kronecker isBinaryObs_one
    rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self
      (IsMatrixIsometry.of_mem_unitaryGroup hbin.mem_unitaryGroup), hψ_ext]
  have hv : ‖v‖ = 1 := by
    have hbin : IsBinaryObs (tripleOp2 (ι₁ := κ₁) (ι₃ := κ₃) T) :=
      (isBinaryObs_one.kronecker hT).kronecker isBinaryObs_one
    rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self
      (IsMatrixIsometry.of_mem_unitaryGroup hbin.mem_unitaryGroup), hψ_ext]
  let w : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃) := WithLp.toLp 2 (tripleOp2 O *ᵥ ψ.ofLp)
  have hw : ‖w‖ = 1 := by
    have hbin : IsBinaryObs (tripleOp2 (ι₁ := ι₁) (ι₃ := ι₃) O) :=
      (isBinaryObs_one.kronecker hO).kronecker isBinaryObs_one
    rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self
      (IsMatrixIsometry.of_mem_unitaryGroup hbin.mem_unitaryGroup), hψ]
  let z : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃) :=
    WithLp.toLp 2 (tripleOp2 (O - V₂ᴴ * T * V₂) *ᵥ ψ.ofLp)
  have hinner : inner ℂ u v = inner ℂ w (WithLp.toLp 2 (tripleOp2 (V₂ᴴ * T * V₂) *ᵥ ψ.ofLp)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    dsimp only [u, v, w, ψ_ext]
    simp only [tripleOp2_eq_tripleKron, tripleKron]
    rw [mulVec_mulVec, mulVec_mulVec, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, hinter]
    rw [dotProduct_comm]
    conv_rhs => rw [dotProduct_comm]
    rw [star_mulVec, star_mulVec, ← dotProduct_mulVec, ← dotProduct_mulVec,
      mulVec_mulVec, mulVec_mulVec, conjTranspose_kronecker, conjTranspose_kronecker,
      conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_mul, conjTranspose_one,
      ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      hV₁, hV₃]
    simp only [conjTranspose_one, Matrix.mul_one, Matrix.mul_assoc]
  have hre_diff : 1 - (inner ℂ u v).re = (inner ℂ w z).re := by
    have h1 : (inner ℂ w w).re = 1 := by simp [hw]
    have hz : z = w - WithLp.toLp 2 (tripleOp2 (V₂ᴴ * T * V₂) *ᵥ ψ.ofLp) := by
      ext p; change (tripleKron 1 (O - V₂ᴴ * T * V₂) 1 *ᵥ ψ.ofLp) p = _
      rw [tripleKron_sub_mid, sub_mulVec]; rfl
    rw [hz, inner_sub_right, Complex.sub_re, h1, hinner]
  have hre_le : 1 - (inner ℂ u v).re ≤ δ := by
    rw [hre_diff]
    calc (inner ℂ w z).re ≤ ‖inner ℂ w z‖ := Complex.re_le_norm _
      _ ≤ ‖w‖ * ‖z‖ := norm_inner_le_norm w z
      _ = ‖z‖ := by rw [hw, one_mul]
      _ ≤ δ := hiso.2
  rw [hsub]
  refine Real.le_sqrt_of_sq_le ?_
  rw [norm_sub_sq (𝕜 := ℂ), hu, hv]
  simp only [RCLike.re_to_complex]
  linarith

/-- Converts a player-3 `IsOpIsometric3₃` bound on `ψ` into a norm difference bound for the lifted
binary observable `O_ext` vs. `T` on the isometrically mapped state `tripleKron V₁ V₂ V₃ *ᵥ ψ`. -/
theorem norm_tripleOp3_sub_of_isOpIsometric {ι₁ ι₂ ι₃ κ₁ κ₂ κ₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂] [Fintype κ₃] [DecidableEq κ₃]
    {ψ : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)} (hψ : ‖ψ‖ = 1)
    {V₁ : Matrix κ₁ ι₁ ℂ} {V₂ : Matrix κ₂ ι₂ ℂ} {V₃ : Matrix κ₃ ι₃ ℂ}
    (hV₁ : IsMatrixIsometry V₁) (hV₂ : IsMatrixIsometry V₂) (hV₃ : IsMatrixIsometry V₃)
    {O : Matrix ι₃ ι₃ ℂ} {O_ext T : Matrix κ₃ κ₃ ℂ}
    (hO : IsBinaryObs O) (hOe : IsBinaryObs O_ext) (hT : IsBinaryObs T)
    (hinter : O_ext * V₃ = V₃ * O) {δ : ℝ}
    (hiso : IsOpIsometric3₃ ψ δ O T V₃) :
    ‖(WithLp.toLp 2 (tripleOp3 (O_ext - T) *ᵥ (tripleKron V₁ V₂ V₃ *ᵥ ψ.ofLp)) :
      EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃))‖ ≤ Real.sqrt (2 * δ) := by
  let ψ_ext : EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃) :=
    WithLp.toLp 2 (tripleKron V₁ V₂ V₃ *ᵥ ψ.ofLp)
  have hψ_ext : ‖ψ_ext‖ = 1 := by
    dsimp only [ψ_ext, tripleKron]
    rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self ((hV₁.kronecker hV₂).kronecker hV₃), hψ]
  let u : EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃) := WithLp.toLp 2 (tripleOp3 O_ext *ᵥ ψ_ext.ofLp)
  let v : EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃) := WithLp.toLp 2 (tripleOp3 T *ᵥ ψ_ext.ofLp)
  have hsub : (WithLp.toLp 2 (tripleOp3 (O_ext - T) *ᵥ (tripleKron V₁ V₂ V₃ *ᵥ ψ.ofLp)) :
      EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃)) = u - v := by
    ext p; change (tripleKron 1 1 (O_ext - T) *ᵥ ψ_ext.ofLp) p = _
    rw [tripleKron_sub_right, sub_mulVec]; rfl
  have hu : ‖u‖ = 1 := by
    have hbin : IsBinaryObs (tripleOp3 (ι₁ := κ₁) (ι₂ := κ₂) O_ext) :=
      (isBinaryObs_one.kronecker isBinaryObs_one).kronecker hOe
    rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self
      (IsMatrixIsometry.of_mem_unitaryGroup hbin.mem_unitaryGroup), hψ_ext]
  have hv : ‖v‖ = 1 := by
    have hbin : IsBinaryObs (tripleOp3 (ι₁ := κ₁) (ι₂ := κ₂) T) :=
      (isBinaryObs_one.kronecker isBinaryObs_one).kronecker hT
    rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self
      (IsMatrixIsometry.of_mem_unitaryGroup hbin.mem_unitaryGroup), hψ_ext]
  let w : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃) := WithLp.toLp 2 (tripleOp3 O *ᵥ ψ.ofLp)
  have hw : ‖w‖ = 1 := by
    have hbin : IsBinaryObs (tripleOp3 (ι₁ := ι₁) (ι₂ := ι₂) O) :=
      (isBinaryObs_one.kronecker isBinaryObs_one).kronecker hO
    rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self
      (IsMatrixIsometry.of_mem_unitaryGroup hbin.mem_unitaryGroup), hψ]
  let z : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃) :=
    WithLp.toLp 2 (tripleOp3 (O - V₃ᴴ * T * V₃) *ᵥ ψ.ofLp)
  have hinner : inner ℂ u v = inner ℂ w (WithLp.toLp 2 (tripleOp3 (V₃ᴴ * T * V₃) *ᵥ ψ.ofLp)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    dsimp only [u, v, w, ψ_ext]
    simp only [tripleOp3_eq_tripleKron, tripleKron]
    rw [mulVec_mulVec, mulVec_mulVec, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, hinter]
    rw [dotProduct_comm]
    conv_rhs => rw [dotProduct_comm]
    rw [star_mulVec, star_mulVec, ← dotProduct_mulVec, ← dotProduct_mulVec,
      mulVec_mulVec, mulVec_mulVec, conjTranspose_kronecker, conjTranspose_kronecker,
      conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_mul, conjTranspose_one,
      ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      hV₁, hV₂]
    simp only [conjTranspose_one, Matrix.mul_one, Matrix.mul_assoc]
  have hre_diff : 1 - (inner ℂ u v).re = (inner ℂ w z).re := by
    have h1 : (inner ℂ w w).re = 1 := by simp [hw]
    have hz : z = w - WithLp.toLp 2 (tripleOp3 (V₃ᴴ * T * V₃) *ᵥ ψ.ofLp) := by
      ext p; change (tripleKron 1 1 (O - V₃ᴴ * T * V₃) *ᵥ ψ.ofLp) p = _
      rw [tripleKron_sub_right, sub_mulVec]; rfl
    rw [hz, inner_sub_right, Complex.sub_re, h1, hinner]
  have hre_le : 1 - (inner ℂ u v).re ≤ δ := by
    rw [hre_diff]
    calc (inner ℂ w z).re ≤ ‖inner ℂ w z‖ := Complex.re_le_norm _
      _ ≤ ‖w‖ * ‖z‖ := norm_inner_le_norm w z
      _ = ‖z‖ := by rw [hw, one_mul]
      _ ≤ δ := hiso.2
  rw [hsub]
  refine Real.le_sqrt_of_sq_le ?_
  rw [norm_sub_sq (𝕜 := ℂ), hu, hv]
  simp only [RCLike.re_to_complex]
  linarith

/-- Applying a binary observable preserves Euclidean norm. -/
theorem norm_bin_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : IsBinaryObs B) (x : EuclideanSpace ℂ ι) :
    ‖(WithLp.toLp 2 (B *ᵥ x.ofLp) : EuclideanSpace ℂ ι)‖ = ‖x‖ :=
  Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self
    (IsMatrixIsometry.of_mem_unitaryGroup hB.mem_unitaryGroup) x

/-- Applying an orthogonal projection does not increase Euclidean norm. -/
theorem norm_proj_mulVec_le {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (hP2 : P * P = P) (x : EuclideanSpace ℂ ι) :
    ‖(WithLp.toLp 2 (P *ᵥ x.ofLp) : EuclideanSpace ℂ ι)‖ ≤ ‖x‖ := by
  classical
  have hsum : ‖(WithLp.toLp 2 (P *ᵥ x.ofLp) : EuclideanSpace ℂ ι)‖ ^ 2 +
      ‖(WithLp.toLp 2 ((1 - P) *ᵥ x.ofLp) : EuclideanSpace ℂ ι)‖ ^ 2 = ‖x‖ ^ 2 := by
    have h1 := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq
      (WithLp.toLp 2 (P *ᵥ x.ofLp) : EuclideanSpace ℂ ι))
    have h2 := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq
      (WithLp.toLp 2 ((1 - P) *ᵥ x.ofLp) : EuclideanSpace ℂ ι))
    have h3 := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq x)
    simp only [← Complex.ofReal_pow, Complex.ofReal_re] at h1 h2 h3
    rw [← h1, ← h2, ← h3, ← Complex.add_re]
    congr 1
    have hs1 : star (P *ᵥ x.ofLp) ⬝ᵥ (P *ᵥ x.ofLp) = star x.ofLp ⬝ᵥ (P *ᵥ x.ofLp) := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hP.eq, hP2]
    have hs2 : star ((1 - P) *ᵥ x.ofLp) ⬝ᵥ ((1 - P) *ᵥ x.ofLp) =
        star x.ofLp ⬝ᵥ ((1 - P) *ᵥ x.ofLp) := by
      have hid : (1 - P)ᴴ * (1 - P) = 1 - P := by
        rw [conjTranspose_sub, conjTranspose_one, hP.eq, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.mul_sub, hP2]
        simp only [Matrix.one_mul, Matrix.mul_one]
        abel
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hid]
    rw [hs1, hs2, ← dotProduct_add, ← add_mulVec, add_sub_cancel, one_mulVec]
  nlinarith [norm_nonneg (WithLp.toLp 2 (P *ᵥ x.ofLp) : EuclideanSpace ℂ ι), norm_nonneg x,
    sq_nonneg ‖(WithLp.toLp 2 ((1 - P) *ᵥ x.ofLp) : EuclideanSpace ℂ ι)‖]

/-- The difference of two binary observables has operator norm at most `2`. -/
theorem norm_bin_sub_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : IsBinaryObs A) (hB : IsBinaryObs B) (x : EuclideanSpace ℂ ι) :
    ‖(WithLp.toLp 2 ((A - B) *ᵥ x.ofLp) : EuclideanSpace ℂ ι)‖ ≤ 2 * ‖x‖ := by
  have heq : (WithLp.toLp 2 ((A - B) *ᵥ x.ofLp) : EuclideanSpace ℂ ι) =
      WithLp.toLp 2 (A *ᵥ x.ofLp) - WithLp.toLp 2 (B *ᵥ x.ofLp) := by
    ext p; change ((A - B) *ᵥ x.ofLp) p = _; rw [sub_mulVec]; rfl
  rw [heq]
  calc ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℂ ι) -
          WithLp.toLp 2 (B *ᵥ x.ofLp)‖
      ≤ ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℂ ι)‖ +
        ‖(WithLp.toLp 2 (B *ᵥ x.ofLp) : EuclideanSpace ℂ ι)‖ := norm_sub_le _ _
    _ = 2 * ‖x‖ := by rw [norm_bin_mulVec_eq hA, norm_bin_mulVec_eq hB]; ring

/-- Right-subtraction distributivity for complex matrix Kronecker products. -/
theorem kronecker_sub_right {α β γ δ : Type*} (A : Matrix α β ℂ) (B C : Matrix γ δ ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp; ring

/-- Left-subtraction distributivity for complex matrix Kronecker products. -/
theorem sub_kronecker_left {α β γ δ : Type*} (A B : Matrix α β ℂ) (C : Matrix γ δ ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp; ring

/-- Right-negation for complex matrix Kronecker products. -/
theorem kronecker_neg_right {α β γ δ : Type*} (A : Matrix α β ℂ) (B : Matrix γ δ ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp

end Papers.arxiv_1802_04926

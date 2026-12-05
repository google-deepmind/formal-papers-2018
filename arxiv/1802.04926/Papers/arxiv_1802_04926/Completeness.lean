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

public import Papers.arxiv_1802_04926.Game
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Completeness of the three-player embezzlement game (`lem:completeness`)

This module constructs the explicit finite-dimensional honest strategy `honestEmbStrategy d hd`
for the three-player coherent state embezzlement game `game3EMB` and proves Lemma 6
(`lem:completeness`) of Ji, Leung, and Vidick, *A three-player coherent state embezzlement game*
(`arXiv:1802.04926`).

## Main definitions

* `HonestRegV`, `HonestRegAB`: register types for `P_V` (3 qubits, dim `8`) and `P_A, P_B`
  (`d + 3` qubits, dim `2^(d + 3)`).
* `honestEmbState`: the shared entangled state `|GHZ⟩₁ ⊗ |GHZ⟩₂ ⊗ |GHZ⟩₃ ⊗ |Γ_d⟩` (`eq:state`).
* `honestEmbStrategy`: the explicit honest strategy for `game3EMB`.

## Main results

* `honestEmbStrategy_winProb_a`, `honestEmbStrategy_winProb_b`, `honestEmbStrategy_winProb_c`:
  `honestEmbStrategy d hd` wins parts `(a)`, `(b)`, and `(c)` with probability `1`.
* `honestEmbStrategy_winProb_d`: `honestEmbStrategy d hd` wins part `(d)` with probability at
  least `1 - 1 / (2 * d)`.
* `lem_completeness`: combined statement of Lemma 6 (`lem:completeness`).
-/

public section

namespace Papers.arxiv_1802_04926

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Honest strategy registers, unitaries, and POVMs -/

/-- Register type of `P_V` in `honestEmbStrategy`: 3 qubits `(V₁, (V₂, V₃))`. -/
abbrev HonestRegV : Type := Bool × (Bool × Bool)

/-- Register type of `P_A` and `P_B` in `honestEmbStrategy`: `d + 3` qubits
`((A₁, (A₂, A₃)), A')`. -/
abbrev HonestRegAB (d : ℕ) : Type := (Bool × (Bool × Bool)) × (Fin d → Bool)

/-- `P_V` holds 3 qubits (`dim = 2^3`). -/
theorem card_honestRegV : Fintype.card HonestRegV = 2 ^ 3 := by decide

/-- `P_A` and `P_B` each hold `d + 3` qubits (`dim = 2^(d + 3)`). -/
theorem card_honestRegAB (d : ℕ) : Fintype.card (HonestRegAB d) = 2 ^ (d + 3) := by
  simp [HonestRegAB, Fintype.card_prod, pow_add, mul_comm]

/-- Single-qubit Hadamard matrix `(σ_x + σ_z) / √2`. -/
private noncomputable def hadamardMat : Matrix Bool Bool ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (sigmaX + sigmaZ)

private theorem inv_sqrt_two_mul_self :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

private theorem hadamardMat_mem_unitaryGroup : hadamardMat ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hsq2 : ((Real.sqrt 2 : ℂ) ^ 2)⁻¹ * 2 = 1 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  ext a b
  cases a <;> cases b <;>
    simp [hadamardMat, Matrix.star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply,
      sigmaX_apply, sigmaZ_apply] <;>
    ring_nf <;> simp [hsq2]

/-- Controlled-Hadamard on `V₁` controlled on `V₂`, identity on `V₃`. -/
private noncomputable def ctrlHMat : Matrix HonestRegV HonestRegV ℂ :=
  fun p q =>
    if p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 then
      if p.2.1 then hadamardMat p.1 q.1 else (if p.1 = q.1 then 1 else 0)
    else 0

private theorem ctrlHMat_mem_unitaryGroup : ctrlHMat ∈ unitaryGroup HonestRegV ℂ := by
  have hH := Matrix.mem_unitaryGroup_iff'.mp hadamardMat_mem_unitaryGroup
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply]
  simp_rw [Fintype.sum_prod_type]
  by_cases h23 : a₂ = b₂ ∧ a₃ = b₃
  · rcases h23 with ⟨rfl, rfl⟩
    rw [Fintype.sum_bool]
    have hinner : ∀ x : Bool, ∑ y : Bool, ∑ z : Bool,
        ctrlHMatᴴ (a₁, a₂, a₃) (x, y, z) * ctrlHMat (x, y, z) (b₁, a₂, a₃) =
        (if a₂ then star (hadamardMat x a₁) * hadamardMat x b₁
         else (if x = a₁ then 1 else 0) * (if x = b₁ then 1 else 0)) := fun x => by
      rw [Finset.sum_eq_single a₂ (fun y _ hy => by
            refine Finset.sum_eq_zero fun z _ => by simp [ctrlHMat, conjTranspose_apply, hy])
          (by simp)]
      rw [Finset.sum_eq_single a₃ (fun z _ hz => by simp [ctrlHMat, conjTranspose_apply, hz])
          (by simp)]
      cases a₂ <;> simp [ctrlHMat, conjTranspose_apply]
    rw [hinner true, hinner false]
    cases a₂
    · cases a₁ <;> cases b₁ <;> simp
    · have hh := congrFun (congrFun hH a₁) b₁
      simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fintype.sum_bool, conjTranspose_apply,
        Matrix.one_apply] using hh
  · have hne : (a₁, a₂, a₃) ≠ (b₁, b₂, b₃) := fun h => by
      injection h with _ h2; injection h2 with h2' h3'; exact h23 ⟨h2', h3'⟩
    rw [Matrix.one_apply_ne hne]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ =>
      ?_
    by_cases hy : y = a₂ ∧ z = a₃
    · rcases hy with ⟨rfl, rfl⟩
      simp [ctrlHMat, conjTranspose_apply, h23]
    · simp [ctrlHMat, conjTranspose_apply, hy]

/-- Controlled left-shift followed by controlled-`σ_x` on `HonestRegAB d`: when qubit 2 is `true`,
applies `leftShiftUnitary d hd` to `(qubit 1, ancilla)` and then `σ_x` to qubit 1; when qubit 2 is
`false`, acts as identity. -/
private noncomputable def embUnitaryAB (d : ℕ) (hd : 1 ≤ d) :
    Matrix (HonestRegAB d) (HonestRegAB d) ℂ :=
  fun p q =>
    if p.1.2.1 = q.1.2.1 ∧ p.1.2.2 = q.1.2.2 then
      if p.1.2.1 then
        leftShiftUnitary d hd (!p.1.1, p.2) (q.1.1, q.2)
      else
        if p.1.1 = q.1.1 ∧ p.2 = q.2 then 1 else 0
    else 0

private theorem embUnitaryAB_mem_unitaryGroup {d : ℕ} (hd : 1 ≤ d) :
    embUnitaryAB d hd ∈ unitaryGroup (HonestRegAB d) ℂ := by
  have hW := Matrix.mem_unitaryGroup_iff'.mp (leftShiftUnitary_mem_unitaryGroup hd)
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨⟨a₁, a₂, a₃⟩, xa⟩ ⟨⟨b₁, b₂, b₃⟩, xb⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply]
  simp_rw [Fintype.sum_prod_type]
  by_cases h23 : a₂ = b₂ ∧ a₃ = b₃
  · rcases h23 with ⟨rfl, rfl⟩
    have hcollapse : ∑ x₁ : Bool, ∑ x₂ : Bool, ∑ x₃ : Bool, ∑ xx : Fin d → Bool,
        (embUnitaryAB d hd)ᴴ ((a₁, a₂, a₃), xa) ((x₁, x₂, x₃), xx) *
          embUnitaryAB d hd ((x₁, x₂, x₃), xx) ((b₁, a₂, a₃), xb) =
        ∑ x₁ : Bool, ∑ xx : Fin d → Bool,
          (if a₂ then
            star (leftShiftUnitary d hd (!x₁, xx) (a₁, xa)) *
              leftShiftUnitary d hd (!x₁, xx) (b₁, xb)
          else
            (if x₁ = a₁ ∧ xx = xa then (1 : ℂ) else 0) *
              (if x₁ = b₁ ∧ xx = xb then (1 : ℂ) else 0)) := by
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_eq_single a₂ (fun x₂ _ hx₂ => Finset.sum_eq_zero fun x₃ _ =>
            Finset.sum_eq_zero fun xx _ => by simp [embUnitaryAB, conjTranspose_apply, hx₂])
          (by simp)]
      rw [Finset.sum_eq_single a₃ (fun x₃ _ hx₃ => Finset.sum_eq_zero fun xx _ => by
            simp [embUnitaryAB, conjTranspose_apply, hx₃]) (by simp)]
      refine Finset.sum_congr rfl fun xx _ => ?_
      cases a₂ <;> simp [embUnitaryAB, conjTranspose_apply]
    rw [hcollapse]
    cases a₂
    · simp only [Bool.false_eq_true, ite_false]
      rw [Finset.sum_eq_single a₁ (fun x₁ _ hx₁ => Finset.sum_eq_zero fun _ _ => by simp [hx₁])
        (by simp)]
      rw [Finset.sum_eq_single xa (fun xx _ hxx => by simp [hxx]) (by simp)]
      by_cases h1 : a₁ = b₁ ∧ xa = xb
      · rcases h1 with ⟨rfl, rfl⟩; simp
      · have hne : ((a₁, false, a₃), xa) ≠ ((b₁, false, a₃), xb) := fun h => by
          injection h with h1' h2'; injection h1' with h1''; exact h1 ⟨h1'', h2'⟩
        simp [Matrix.one_apply_ne hne, h1]
    · simp only [ite_true]
      have hnot : ∑ x₁ : Bool, ∑ xx : Fin d → Bool,
          star (leftShiftUnitary d hd (!x₁, xx) (a₁, xa)) *
            leftShiftUnitary d hd (!x₁, xx) (b₁, xb) =
          ∑ x₁ : Bool, ∑ xx : Fin d → Bool,
            star (leftShiftUnitary d hd (x₁, xx) (a₁, xa)) *
              leftShiftUnitary d hd (x₁, xx) (b₁, xb) := by
        rw [Fintype.sum_bool, Fintype.sum_bool, add_comm]; rfl
      rw [hnot]
      have hh := congrFun (congrFun hW (a₁, xa)) (b₁, xb)
      simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fintype.sum_prod_type,
        conjTranspose_apply, Matrix.one_apply] at hh
      rw [hh]
      by_cases h1 : a₁ = b₁ ∧ xa = xb
      · rcases h1 with ⟨rfl, rfl⟩; simp
      · have hne1 : (a₁, xa) ≠ (b₁, xb) := fun h => h1 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        have hne2 : ((a₁, true, a₃), xa) ≠ ((b₁, true, a₃), xb) := fun h => by
          injection h with h1' h2'; injection h1' with h1''; exact h1 ⟨h1'', h2'⟩
        simp [hne1, hne2]
  · have hne : ((a₁, a₂, a₃), xa) ≠ ((b₁, b₂, b₃), xb) := fun h => by
      injection h with h1 _; injection h1 with _ h2; injection h2 with h2' h3'; exact h23 ⟨h2', h3'⟩
    rw [Matrix.one_apply_ne hne]
    refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ =>
      Finset.sum_eq_zero fun x₃ _ => Finset.sum_eq_zero fun xx _ => ?_
    by_cases hy : x₂ = a₂ ∧ x₃ = a₃
    · rcases hy with ⟨rfl, rfl⟩
      simp [embUnitaryAB, conjTranspose_apply, h23]
    · simp [embUnitaryAB, conjTranspose_apply, hy]

/-- Conjugating a POVM by a unitary produces a valid POVM. -/
private noncomputable def povmConjUnitary {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) (M : POVM A ι) : POVM A ι where
  effect a := Uᴴ * M.effect a * U
  posSemidef a := (M.posSemidef a).conjTranspose_mul_mul_same U
  sum_effect := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, M.sum_effect, Matrix.mul_one]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

/-- Reindexing a POVM along an equivalence of basis types produces a valid POVM. -/
private noncomputable def povmReindex {A ι κ : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : POVM A ι) : POVM A κ where
  effect a := (M.effect a).submatrix e.symm e.symm
  posSemidef a := (M.posSemidef a).submatrix e.symm
  sum_effect := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.one_apply]
    have h := congrFun (congrFun M.sum_effect (e.symm i)) (e.symm j)
    simpa [Matrix.sum_apply, Matrix.one_apply, e.symm.injective.eq_iff] using h

/-- Tensoring a POVM with the identity matrix on an extra register on the right. -/
private noncomputable def povmKronRight {A ι κ : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : POVM A ι) : POVM A (ι × κ) where
  effect a := M.effect a ⊗ₖ (1 : Matrix κ κ ℂ)
  posSemidef a := (M.posSemidef a).kronecker Matrix.PosSemidef.one
  sum_effect := by
    ext ⟨i, k⟩ ⟨i', k'⟩
    simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.one_apply, ← Finset.sum_mul]
    have h := congrFun (congrFun M.sum_effect i) i'
    simp only [Matrix.sum_apply, Matrix.one_apply] at h
    rw [h]
    by_cases hi : i = i' <;> by_cases hk : k = k' <;> simp [hi, hk]

/-- Tensoring a POVM with the identity matrix on an extra register on the left. -/
private noncomputable def povmKronLeft {A ι κ : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : POVM A κ) : POVM A (ι × κ) where
  effect a := (1 : Matrix ι ι ℂ) ⊗ₖ M.effect a
  posSemidef a := Matrix.PosSemidef.one.kronecker (M.posSemidef a)
  sum_effect := by
    ext ⟨i, k⟩ ⟨i', k'⟩
    simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.one_apply, ← Finset.mul_sum]
    have h := congrFun (congrFun M.sum_effect k) k'
    simp only [Matrix.sum_apply, Matrix.one_apply] at h
    rw [h]
    by_cases hi : i = i' <;> by_cases hk : k = k' <;> simp [hi, hk]

/-- Reassociation equivalence `((Bool × Bool) × Bool) ≃ HonestRegV`. -/
private def regVAssoc : ((Bool × Bool) × Bool) ≃ HonestRegV where
  toFun p := (p.1.1, (p.1.2, p.2))
  invFun p := ((p.1, p.2.1), p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Standard Pauli POVM on the first two qubits `(q₁, q₂)` of `HonestRegV`. -/
private noncomputable def honestMeas12V (q : MSQuestion) : POVM (Bool × Bool) HonestRegV :=
  povmReindex regVAssoc (povmKronRight (stdPauliMeas q))

/-- Standard Pauli POVM on `(q₁, q₂)` embedded into `PVAnswer` (always reporting `u = false`). -/
private noncomputable def honestMeasPV0 (q : MSQuestion) : POVM PVAnswer HonestRegV where
  effect p := if p.1 then 0 else (honestMeas12V q).effect p.2
  posSemidef p := by
    split_ifs
    · exact Matrix.PosSemidef.zero
    · exact (honestMeas12V q).posSemidef p.2
  sum_effect := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [(honestMeas12V q).sum_effect]

/-- Honest `P_V` measurement when `π_V = 1` (`true`): apply `ctrlHMat`, then measure `Z` on `V₁`
(giving `u`) and `stdPauliMeas q` on `(V₂, V₃)` (giving `v`). -/
private noncomputable def honestMeasPV1 (q : MSQuestion) : POVM PVAnswer HonestRegV :=
  let M_raw : POVM PVAnswer HonestRegV :=
    { effect := fun p => pureState (ket p.1) ⊗ₖ (stdPauliMeas q).effect p.2
      posSemidef := fun p => (posSemidef_pureState _).kronecker ((stdPauliMeas q).posSemidef p.2)
      sum_effect := by
        ext ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩
        rw [Fintype.sum_prod_type]
        simp only [Matrix.sum_apply, kroneckerMap_apply, ← Finset.mul_sum]
        have h2 := congrFun (congrFun (stdPauliMeas q).sum_effect (a₂, a₃)) (b₂, b₃)
        simp only [Matrix.sum_apply, Matrix.one_apply] at h2
        simp_rw [h2, ← Finset.sum_mul]
        have h1 : ∑ u : Bool, pureState (ket u) a₁ b₁ = if a₁ = b₁ then 1 else 0 := by
          rw [Fintype.sum_bool]
          cases a₁ <;> cases b₁ <;> simp [pureState_apply, ket]
        rw [h1]
        by_cases h : a₁ = b₁ <;> by_cases h' : (a₂, a₃) = (b₂, b₃) <;>
          simp [h, h', Matrix.one_apply, Prod.mk.injEq] }
  povmConjUnitary ctrlHMat ctrlHMat_mem_unitaryGroup M_raw

/-- Honest `P_A` / `P_B` measurement when `π = 0` (`false`): `stdPauliMeas q` on `(1, 2)`. -/
private noncomputable def honestMeasAB0 (d : ℕ) (q : MSQuestion) : POVM PABAnswer (HonestRegAB d) :=
  povmKronRight (honestMeas12V q)

/-- Honest `P_A` / `P_B` measurement when `π = 1` (`true`): apply `embUnitaryAB d hd`, then
`stdPauliMeas q` on `(2, 3)`. -/
private noncomputable def honestMeasAB1 (d : ℕ) (hd : 1 ≤ d) (q : MSQuestion) :
    POVM PABAnswer (HonestRegAB d) :=
  povmConjUnitary (embUnitaryAB d hd) (embUnitaryAB_mem_unitaryGroup hd)
    (povmKronRight (povmKronLeft (stdPauliMeas q)))

/-- Shared entangled state `|φ⟩ = |GHZ⟩₁ ⊗ |GHZ⟩₂ ⊗ |GHZ⟩₃ ⊗ |Γ_d⟩` (`eq:state`). -/
noncomputable def honestEmbState (d : ℕ) (hd : 1 ≤ d) :
    EuclideanSpace ℂ ((HonestRegV × HonestRegAB d) × HonestRegAB d) :=
  WithLp.toLp 2 fun p =>
    ghzState.ofLp ((p.1.1.1, p.1.2.1.1), p.2.1.1) *
    ghzState.ofLp ((p.1.1.2.1, p.1.2.1.2.1), p.2.1.2.1) *
    ghzState.ofLp ((p.1.1.2.2, p.1.2.1.2.2), p.2.1.2.2) *
    (embezzleState d hd).ofLp (p.1.2.2, p.2.2)

private theorem norm_honestEmbState {d : ℕ} (hd : 1 ≤ d) : ‖honestEmbState d hd‖ = 1 := by
  let e : ((HonestRegV × HonestRegAB d) × HonestRegAB d) ≃
      ((((Bool × Bool) × Bool) × ((Bool × Bool) × Bool)) ×
        (((Bool × Bool) × Bool) × ((Fin d → Bool) × (Fin d → Bool)))) :=
    { toFun := fun ⟨⟨⟨v₁, v₂, v₃⟩, ⟨⟨a₁, a₂, a₃⟩, xa⟩⟩, ⟨⟨b₁, b₂, b₃⟩, xb⟩⟩ =>
        ((((v₁, a₁), b₁), ((v₂, a₂), b₂)), (((v₃, a₃), b₃), (xa, xb)))
      invFun := fun ⟨⟨⟨⟨v₁, a₁⟩, b₁⟩, ⟨⟨v₂, a₂⟩, b₂⟩⟩, ⟨⟨⟨v₃, a₃⟩, b₃⟩, ⟨xa, xb⟩⟩⟩ =>
        ⟨⟨⟨v₁, v₂, v₃⟩, ⟨⟨a₁, a₂, a₃⟩, xa⟩⟩, ⟨⟨b₁, b₂, b₃⟩, xb⟩⟩
      left_inv := fun ⟨⟨⟨_, _, _⟩, ⟨⟨_, _, _⟩, _⟩⟩, ⟨⟨_, _, _⟩, _⟩⟩ => rfl
      right_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩, ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩⟩ => rfl }
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ p, ‖(honestEmbState d hd).ofLp p‖ ^ 2 = 1 := by
    rw [← Equiv.sum_comp e.symm]
    have hghz2 : ∑ p : (Bool × Bool) × Bool, ‖ghzState.ofLp p‖ ^ 2 = 1 := by
      have h := congrArg (· ^ 2) norm_ghzState
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
      simpa using h
    have hemb2 : ∑ p : (Fin d → Bool) × (Fin d → Bool),
        ‖(embezzleState d hd).ofLp p‖ ^ 2 = 1 := by
      have h := congrArg (· ^ 2) (norm_embezzleState hd)
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
      simpa using h
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ ab : (((Bool × Bool) × Bool) × ((Bool × Bool) × Bool)),
        ∑ cd : (((Bool × Bool) × Bool) × ((Fin d → Bool) × (Fin d → Bool))),
          ‖(honestEmbState d hd).ofLp (e.symm (ab, cd))‖ ^ 2 =
        ‖ghzState.ofLp ab.1‖ ^ 2 * ‖ghzState.ofLp ab.2‖ ^ 2 := by
      intro ⟨g₁, g₂⟩
      rw [Fintype.sum_prod_type]
      have hinner : ∀ g₃ : (Bool × Bool) × Bool,
          ∑ x : (Fin d → Bool) × (Fin d → Bool),
            ‖(honestEmbState d hd).ofLp (e.symm ((g₁, g₂), (g₃, x)))‖ ^ 2 =
          ‖ghzState.ofLp g₁‖ ^ 2 * ‖ghzState.ofLp g₂‖ ^ 2 * ‖ghzState.ofLp g₃‖ ^ 2 := by
        intro g₃
        simp only [honestEmbState, e, Equiv.coe_fn_symm_mk, norm_mul, mul_pow]
        rw [← Finset.mul_sum, hemb2, mul_one]
      simp_rw [hinner, ← Finset.mul_sum, hghz2, mul_one]
    simp_rw [hsplit]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hghz2, mul_one]
    exact hghz2
  rw [hsum, Real.sqrt_one]

/-- The explicit honest strategy for `G_{3EMB}` (`lem:completeness`). -/
noncomputable def honestEmbStrategy (d : ℕ) (hd : 1 ≤ d) :
    ThreePlayerStrategy EmbQuestion EmbQuestion EmbQuestion PVAnswer PABAnswer PABAnswer
      HonestRegV (HonestRegAB d) (HonestRegAB d) where
  state := honestEmbState d hd
  norm_state := norm_honestEmbState hd
  meas₁ q := if q.1 then honestMeasPV1 q.2 else honestMeasPV0 q.2
  meas₂ q := if q.1 then honestMeasAB1 d hd q.2 else honestMeasAB0 d q.2
  meas₃ q := if q.1 then honestMeasAB1 d hd q.2 else honestMeasAB0 d q.2

/-! ### Completeness proof for parts (a), (b), (c), and (d) -/

/-- Standard `|GHZ⟩⊗²` with `stdPauliMeas` annihilates every rejecting outcome of
`pauliTestAccepts`. -/
private theorem stdPauliMeas_twoGHZ_reject_zero (q₁ q₂ q₃ : MSQuestion)
    (v a b : Bool × Bool) (hrej : pauliTestAccepts q₁ q₂ q₃ v a b = false) :
    tripleKron ((stdPauliMeas q₁).effect v) ((stdPauliMeas q₂).effect a)
        ((stdPauliMeas q₃).effect b) *ᵥ twoGHZState.ofLp = 0 := by
  have hstab2 := stdPauliMeas_twoGHZ_stabilizes q₁ q₂ q₃
  rw [pauliTestAccepts_eq_false_iff] at hrej
  push Not at hrej
  obtain ⟨⟨s₁, s₂, s₃⟩, htf⟩ := hrej
  cases hst : twoGHZStabSign (msGroupPauli q₁ s₁) (msGroupPauli q₂ s₂) (msGroupPauli q₃ s₃) with
  | none => simp [hst] at htf
  | some s =>
    simp only [hst, ne_eq, decide_eq_true_eq] at htf
    have heig : ∀ (q : MSQuestion) (r : Option (Fin 3)) (x : Bool × Bool),
        (stdPauliMeas q).effect x * msGroupObs (stdPauliMeas q) q r =
          (signVal (msGroupBit q r x) : ℂ) • (stdPauliMeas q).effect x := by
      intro q r x
      rw [msGroupObs_eq_sum, Finset.mul_sum]
      rw [Finset.sum_eq_single x]
      · have hp : (stdPauliMeas q).effect x * (stdPauliMeas q).effect x =
            (stdPauliMeas q).effect x := isProjective_stdPauliMeas q x
        rw [Matrix.mul_smul, hp]
      · intro y _ hy
        rw [Matrix.mul_smul,
          projective_effect_mul_of_ne _ (isProjective_stdPauliMeas q) (Ne.symm hy), smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    let E := tripleKron ((stdPauliMeas q₁).effect v) ((stdPauliMeas q₂).effect a)
      ((stdPauliMeas q₃).effect b)
    let M := tripleKron (msGroupObs (stdPauliMeas q₁) q₁ s₁) (msGroupObs (stdPauliMeas q₂) q₂ s₂)
      (msGroupObs (stdPauliMeas q₃) q₃ s₃)
    have hEM : E * M = (signVal (xor (xor (msGroupBit q₁ s₁ v) (msGroupBit q₂ s₂ a))
        (msGroupBit q₃ s₃ b)) : ℂ) • E := by
      dsimp only [E, M]
      rw [tripleKron_mul_tripleKron, heig q₁ s₁ v, heig q₂ s₂ a, heig q₃ s₃ b]
      ext p q
      simp only [tripleKron, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
      cases msGroupBit q₁ s₁ v <;> cases msGroupBit q₂ s₂ a <;> cases msGroupBit q₃ s₃ b <;>
        simp [signVal]
    have h1 : (E * M) *ᵥ twoGHZState.ofLp = (signVal s : ℂ) • (E *ᵥ twoGHZState.ofLp) := by
      rw [← mulVec_mulVec, hstab2 s₁ s₂ s₃ s hst, mulVec_smul]
    have h2 : (E * M) *ᵥ twoGHZState.ofLp =
        (signVal (xor (xor (msGroupBit q₁ s₁ v) (msGroupBit q₂ s₂ a))
          (msGroupBit q₃ s₃ b)) : ℂ) • (E *ᵥ twoGHZState.ofLp) := by
      rw [hEM, smul_mulVec]
    have hne : (signVal (xor (xor (msGroupBit q₁ s₁ v) (msGroupBit q₂ s₂ a))
        (msGroupBit q₃ s₃ b)) : ℂ) ≠ (signVal s : ℂ) := by
      cases hx : xor (xor (msGroupBit q₁ s₁ v) (msGroupBit q₂ s₂ a)) (msGroupBit q₃ s₃ b) <;>
        cases s <;> simp_all [signVal] <;> norm_num
    have hsub : ((signVal (xor (xor (msGroupBit q₁ s₁ v) (msGroupBit q₂ s₂ a))
        (msGroupBit q₃ s₃ b)) : ℂ) - (signVal s : ℂ)) • (E *ᵥ twoGHZState.ofLp) = 0 := by
      rw [sub_smul, ← h2, ← h1, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

/-- Helper: if a triple of POVM effects annihilates `ψ`, then the outcome probability is `0`. -/
private theorem prob_eq_zero_of_mulVec_eq_zero {Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    [Fintype A₁] [Fintype A₂] [Fintype A₃]
    (S : ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃)
    (q₁ : Q₁) (q₂ : Q₂) (q₃ : Q₃) (a₁ : A₁) (a₂ : A₂) (a₃ : A₃)
    (h0 : tripleKron ((S.meas₁ q₁).effect a₁) ((S.meas₂ q₂).effect a₂) ((S.meas₃ q₃).effect a₃) *ᵥ
      S.state.ofLp = 0) : S.prob q₁ q₂ q₃ a₁ a₂ a₃ = 0 := by
  rw [S.prob_eq, h0, dotProduct_zero, Complex.zero_re]

/-- Completeness for Part (a): `honestEmbStrategy d hd` wins Part (a) with probability `1`. -/
theorem honestEmbStrategy_winProb_a {d : ℕ} (hd : 1 ≤ d) :
    game3EMB_a.winProb (honestEmbStrategy d hd) = 1 := by
  let S := honestEmbStrategy d hd
  rw [ThreePlayerGame.winProb_eq_sum]
  have hquery_one : ∀ r : MSQuestion × MSQuestion × MSQuestion,
      ∑ p, ∑ a, ∑ b, (if game3EMB_a.accepts r p a b = true then
        S.prob (game3EMB_a.query r).1 (game3EMB_a.query r).2.1 (game3EMB_a.query r).2.2 p a b
      else 0) = 1 := by
    intro ⟨qV, qA, qB⟩
    have hrej : ∀ (p : PVAnswer) (a b : PABAnswer),
        pauliTestAccepts qV qA qB p.2 a b = false →
        S.prob (false, qV) (false, qA) (false, qB) p a b = 0 := by
      intro ⟨u, v⟩ a b hacc
      refine prob_eq_zero_of_mulVec_eq_zero S (false, qV) (false, qA) (false, qB) (u, v) a b ?_
      cases u
      · ext ⟨⟨⟨v₁, v₂, v₃⟩, ⟨⟨a₁, a₂, a₃⟩, xa⟩⟩, ⟨⟨b₁, b₂, b₃⟩, xb⟩⟩
        have hzero := congrFun (stdPauliMeas_twoGHZ_reject_zero qV qA qB v a b hacc)
          (((v₁, v₂), (a₁, a₂)), (b₁, b₂))
        simp only [Pi.zero_apply, mulVec, dotProduct, tripleKron, kroneckerMap_apply,
          Fintype.sum_prod_type] at hzero ⊢
        simp only [S, honestEmbStrategy, Bool.false_eq_true, ite_false, honestMeasPV0,
          honestMeasAB0, honestMeas12V, povmKronRight, povmReindex, Matrix.submatrix_apply,
          regVAssoc, Equiv.coe_fn_symm_mk, kroneckerMap_apply, Matrix.one_apply, honestEmbState]
        have hcol : ∑ x₁ : Bool, ∑ x₂ : Bool, ∑ x₃ : Bool,
            ∑ y₁ : Bool, ∑ y₂ : Bool, ∑ y₃ : Bool, ∑ ya : Fin d → Bool,
            ∑ z₁ : Bool, ∑ z₂ : Bool, ∑ z₃ : Bool, ∑ zb : Fin d → Bool,
            ((stdPauliMeas qV).effect v (v₁, v₂) (x₁, x₂) * (if v₃ = x₃ then 1 else 0)) *
            ((stdPauliMeas qA).effect a (a₁, a₂) (y₁, y₂) * (if a₃ = y₃ then 1 else 0) *
              (if xa = ya then 1 else 0)) *
            ((stdPauliMeas qB).effect b (b₁, b₂) (z₁, z₂) * (if b₃ = z₃ then 1 else 0) *
              (if xb = zb then 1 else 0)) *
            (ghzState.ofLp ((x₁, y₁), z₁) * ghzState.ofLp ((x₂, y₂), z₂) *
              ghzState.ofLp ((x₃, y₃), z₃) * (embezzleState d hd).ofLp (ya, zb)) =
            (∑ x₁ : Bool, ∑ x₂ : Bool, ∑ y₁ : Bool, ∑ y₂ : Bool, ∑ z₁ : Bool, ∑ z₂ : Bool,
              (stdPauliMeas qV).effect v (v₁, v₂) (x₁, x₂) *
              (stdPauliMeas qA).effect a (a₁, a₂) (y₁, y₂) *
              (stdPauliMeas qB).effect b (b₁, b₂) (z₁, z₂) *
              (ghzState.ofLp ((x₁, y₁), z₁) * ghzState.ofLp ((x₂, y₂), z₂))) *
            (ghzState.ofLp ((v₃, a₃), b₃) * (embezzleState d hd).ofLp (xa, xb)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_eq_single v₃ (fun x₃ _ hx₃ => by simp [Ne.symm hx₃]) (by simp)]
          simp only [ite_true, mul_one]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y₂ _ => ?_
          rw [Finset.sum_eq_single a₃ (fun y₃ _ hy₃ => by simp [Ne.symm hy₃]) (by simp)]
          simp only [ite_true, mul_one]
          rw [Finset.sum_eq_single xa (fun ya _ hya => by simp [Ne.symm hya]) (by simp)]
          simp only [ite_true, mul_one]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun z₁ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun z₂ _ => ?_
          rw [Finset.sum_eq_single b₃ (fun z₃ _ hz₃ => by simp [Ne.symm hz₃]) (by simp)]
          simp only [ite_true, mul_one]
          rw [Finset.sum_eq_single xb (fun zb _ hzb => by simp [Ne.symm hzb]) (by simp)]
          simp only [ite_true, mul_one]; ring
        rw [hcol]
        have hzero' : ∑ x₁ : Bool, ∑ x₂ : Bool, ∑ y₁ : Bool, ∑ y₂ : Bool, ∑ z₁ : Bool, ∑ z₂ : Bool,
            (stdPauliMeas qV).effect v (v₁, v₂) (x₁, x₂) *
            (stdPauliMeas qA).effect a (a₁, a₂) (y₁, y₂) *
            (stdPauliMeas qB).effect b (b₁, b₂) (z₁, z₂) *
            (ghzState.ofLp ((x₁, y₁), z₁) * ghzState.ofLp ((x₂, y₂), z₂)) = 0 := by
          simpa only [twoGHZState_ofLp, prodState_apply, twoGHZRegroupEquiv_apply]
            using hzero
        rw [hzero', zero_mul]
      · simp [S, honestEmbStrategy, honestMeasPV0, tripleKron]
    have hsum := S.sum_prob (false, qV) (false, qA) (false, qB)
    rw [game3EMB_a_query, ← hsum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    simp only [game3EMB_a_accepts]
    split_ifs with hacc
    · rfl
    · exact (hrej p a b (Bool.eq_false_iff.mpr hacc)).symm
  simp_rw [show honestEmbStrategy d hd = S from rfl, hquery_one, mul_one]
  have h1 := game3EMB_a.seed.tsum_coe
  rw [tsum_fintype] at h1
  rw [← ENNReal.toReal_sum (fun r _ => game3EMB_a.seed.apply_ne_top r), h1, ENNReal.toReal_one]

/-- 6-qubit state `(V₁, V₂, A₁, A₂, B₁, B₂)` obtained from `|GHZ⟩₁ ⊗ |GHZ⟩₂` after `P_V`'s
controlled-Hadamard `ctrlHMat`. -/
private noncomputable def postCtrlHState :
    EuclideanSpace ℂ (((Bool × Bool) × (Bool × Bool)) × (Bool × Bool)) :=
  WithLp.toLp 2 fun ⟨⟨⟨v₁, v₂⟩, ⟨a₁, a₂⟩⟩, ⟨b₁, b₂⟩⟩ =>
    ∑ x₁ : Bool,
      (if v₂ then hadamardMat v₁ x₁ else if v₁ = x₁ then 1 else 0) *
        ghzState.ofLp ((x₁, a₁), b₁) * ghzState.ofLp ((v₂, a₂), b₂)

private theorem tripleOp1_mulVec_apply {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [DecidableEq ι₂] [DecidableEq ι₃]
    (M : Matrix ι₁ ι₁ ℂ) (f : (ι₁ × ι₂) × ι₃ → ℂ) (a : ι₁) (b : ι₂) (c : ι₃) :
    (tripleOp1 M *ᵥ f) ((a, b), c) = ∑ x : ι₁, M a x * f ((x, b), c) := by
  simp only [mulVec, dotProduct, tripleOp1_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single b (fun y _ hy => Finset.sum_eq_zero fun z _ => by simp [Ne.symm hy])
    (by simp)]
  rw [Finset.sum_eq_single c (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
  simp

private theorem tripleKron_mulVec_apply {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) (C : Matrix ι₃ ι₃ ℂ)
    (f : (ι₁ × ι₂) × ι₃ → ℂ) (a : ι₁) (b : ι₂) (c : ι₃) :
    (tripleKron A B C *ᵥ f) ((a, b), c) =
      ∑ x : ι₁, ∑ y : ι₂, ∑ z : ι₃, A a x * B b y * C c z * f ((x, y), z) := by
  simp only [mulVec, dotProduct, tripleKron]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, kronecker_apply]

private theorem ctrlH_on_honestEmbState {d : ℕ} (hd : 1 ≤ d) :
    tripleKron ctrlHMat (1 : Matrix (HonestRegAB d) (HonestRegAB d) ℂ)
        (1 : Matrix (HonestRegAB d) (HonestRegAB d) ℂ) *ᵥ (honestEmbState d hd).ofLp =
      fun ⟨⟨⟨v₁, v₂, v₃⟩, ⟨⟨a₁, a₂, a₃⟩, xa⟩⟩, ⟨⟨b₁, b₂, b₃⟩, xb⟩⟩ =>
        postCtrlHState.ofLp (((v₁, v₂), (a₁, a₂)), (b₁, b₂)) *
          ghzState.ofLp ((v₃, a₃), b₃) * (embezzleState d hd).ofLp (xa, xb) := by
  ext ⟨⟨⟨v₁, v₂, v₃⟩, ⟨⟨a₁, a₂, a₃⟩, xa⟩⟩, ⟨⟨b₁, b₂, b₃⟩, xb⟩⟩
  change (tripleOp1 ctrlHMat *ᵥ (honestEmbState d hd).ofLp)
    (((v₁, v₂, v₃), ((a₁, a₂, a₃), xa)), ((b₁, b₂, b₃), xb)) = _
  rw [tripleOp1_mulVec_apply]
  simp_rw [Fintype.sum_prod_type]
  simp only [ctrlHMat, honestEmbState, postCtrlHState]
  simp_rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_eq_single v₂ (fun x₂ _ hx₂ => Finset.sum_eq_zero fun x₃ _ => by simp [Ne.symm hx₂])
    (by simp)]
  rw [Finset.sum_eq_single v₃ (fun x₃ _ hx₃ => by simp [Ne.symm hx₃]) (by simp)]
  simp only [and_self, ite_true]; ring

/-- 6-qubit rejection annihilation for Part `(b.i)`. -/
private theorem postCtrlHState_partBi_zero (u : Bool) (a b : Bool × Bool)
    (hrej : (a.1 || decide (a.2 = u)) = false) :
    tripleKron (pureState (ket u) ⊗ₖ (1 : Matrix Bool Bool ℂ))
        ((stdPauliMeas .r2).effect a) ((stdPauliMeas .r2).effect b) *ᵥ postCtrlHState.ofLp = 0 := by
  rcases a with ⟨a₁', a₂'⟩
  rcases b with ⟨b₁', b₂'⟩
  have ha1 : a₁' = false := by cases a₁' <;> simp_all
  subst ha1
  have ha2 : a₂' ≠ u := by simp_all
  ext ⟨⟨⟨v₁, v₂⟩, ⟨a₁, a₂⟩⟩, ⟨b₁, b₂⟩⟩
  simp only [Pi.zero_apply, mulVec, dotProduct]
  simp_rw [Fintype.sum_prod_type]
  simp only [tripleKron, kroneckerMap_apply, pureState_apply, Matrix.one_apply,
    stdPauliMeas_effect_r2]
  refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ =>
    Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ =>
    Finset.sum_eq_zero fun z₁ _ => Finset.sum_eq_zero fun z₂ _ => ?_
  by_cases hcond : x₁ = u ∧ x₂ = v₂ ∧ y₂ = false ∧ y₁ = a₂'
  · rcases hcond with ⟨hx1, hx2, hy2, hy1⟩
    rw [hx1, hx2, hy2, hy1]
    have hzero : postCtrlHState.ofLp (((u, v₂), (a₂', false)), (z₁, z₂)) = 0 := by
      simp only [postCtrlHState, Fintype.sum_bool]
      cases v₂ <;> cases u <;> cases a₂' <;> cases z₁ <;> cases z₂ <;>
        simp_all [ghzState_apply, hadamardMat, sigmaX_apply, sigmaZ_apply]
    rw [hzero, mul_zero]
  · simp only [not_and_or] at hcond
    rcases hcond with h1 | h2 | h3 | h4
    · cases u <;> cases x₁ <;> simp_all [ket]
    · simp [Ne.symm h2]
    · cases y₂ <;> simp_all
    · cases y₁ <;> cases a₂' <;> simp_all

/-- 6-qubit rejection annihilation for Part `(b.ii)`. -/
private theorem postCtrlHState_partBii_zero (u : Bool) (a b : Bool × Bool)
    (hrej : ((!a.2) || decide (xor a.1 b.1 = u)) = false) :
    tripleKron (pureState (ket u) ⊗ₖ (1 : Matrix Bool Bool ℂ))
        ((stdPauliMeas .c1).effect a) ((stdPauliMeas .c1).effect b) *ᵥ postCtrlHState.ofLp = 0 := by
  rcases a with ⟨a₁', a₂'⟩
  rcases b with ⟨b₁', b₂'⟩
  have ha2 : a₂' = true := by cases a₂' <;> simp_all
  subst ha2
  have hxor : xor a₁' b₁' ≠ u := by simp_all
  ext ⟨⟨⟨v₁, v₂⟩, ⟨a₁, a₂⟩⟩, ⟨b₁, b₂⟩⟩
  simp only [Pi.zero_apply, mulVec, dotProduct]
  simp_rw [Fintype.sum_prod_type]
  simp only [tripleKron, kroneckerMap_apply, pureState_apply, Matrix.one_apply,
    stdPauliMeas_effect_c1]
  by_cases hfix : v₁ = u ∧ v₂ = true ∧ a₂ = true ∧ b₂ = b₂'
  · rcases hfix with ⟨hv1, hv2, ha2', hb2⟩
    rw [hv1, hv2, ha2', hb2]
    rw [Finset.sum_eq_single u (fun x₁ _ hx₁ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        cases u <;> cases x₁ <;> simp_all [ket]) (by simp)]
    rw [Finset.sum_eq_single true (fun x₂ _ hx₂ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx₂]) (by simp)]
    have hstep : (∑ y₁ : Bool, ∑ y₂ : Bool, ∑ z₁ : Bool, ∑ z₂ : Bool,
        (ket u).ofLp u * star ((ket u).ofLp u) * (if true = true then (1 : ℂ) else 0) *
        (if true = true ∧ y₂ = true then
          (2⁻¹ : ℂ) * (if a₁ = y₁ then 1 else (signVal a₁' : ℂ)) else 0) *
        (if b₂' = b₂' ∧ z₂ = b₂' then
          (2⁻¹ : ℂ) * (if b₁ = z₁ then 1 else (signVal b₁' : ℂ)) else 0) *
        postCtrlHState.ofLp (((u, true), (y₁, y₂)), (z₁, z₂))) =
        ∑ y₁ : Bool, ∑ z₁ : Bool,
          (2⁻¹ : ℂ) * (if a₁ = y₁ then 1 else (signVal a₁' : ℂ)) *
          ((2⁻¹ : ℂ) * (if b₁ = z₁ then 1 else (signVal b₁' : ℂ))) *
          postCtrlHState.ofLp (((u, true), (y₁, true)), (z₁, b₂')) := by
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.sum_eq_single true (fun y₂ _ hy₂ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [hy₂]) (by simp)]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.sum_eq_single b₂' (fun z₂ _ hz₂ => by simp [hz₂]) (by simp)]
      cases u <;> simp [ket]
    rw [hstep]
    cases b₂'
    · refine Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun z₁ _ => ?_
      have hp0 : postCtrlHState.ofLp (((u, true), (y₁, true)), (z₁, false)) = 0 := by
        simp [postCtrlHState, ghzState_apply]
      rw [hp0, mul_zero]
    · have hpost : ∀ y₁ z₁ : Bool,
          postCtrlHState.ofLp (((u, true), (y₁, true)), (z₁, true)) =
            if y₁ = z₁ then (2⁻¹ : ℂ) * hadamardMat u y₁ else 0 := fun y₁ z₁ => by
        have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
          rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
        simp only [postCtrlHState, Fintype.sum_bool]
        cases y₁ <;> cases z₁ <;> simp [ghzState_apply] <;> ring_nf <;> rw [hsq]
      simp_rw [hpost, Fintype.sum_bool]
      have hH : ∀ b : Bool, hadamardMat u b =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if u && b then -1 else 1) := fun b => by
        cases u <;> cases b <;> simp [hadamardMat, sigmaX_apply, sigmaZ_apply]
      simp_rw [hH]
      clear hstep hrej
      cases u <;> cases a₁' <;> cases b₁' <;> cases a₁ <;> cases b₁ <;> simp_all [signVal]
  · refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ =>
      Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ =>
      Finset.sum_eq_zero fun z₁ _ => Finset.sum_eq_zero fun z₂ _ => ?_
    by_cases hnz : v₁ = u ∧ x₁ = u ∧ v₂ = x₂ ∧ a₂ = true ∧ y₂ = true ∧ b₂ = b₂' ∧ z₂ = b₂'
    · rcases hnz with ⟨hv1, hx1, hvx, ha2', hy2, hb2, hz2⟩
      have hv2 : v₂ = false := by
        cases hv : v₂
        · rfl
        · exact absurd ⟨hv1, hv, ha2', hb2⟩ hfix
      rw [hx1, ← hvx, hv2, hy2, hz2]
      have hp0 : postCtrlHState.ofLp (((u, false), (y₁, true)), (z₁, b₂')) = 0 := by
        simp [postCtrlHState, ghzState_apply]
      rw [hp0, mul_zero]
    · simp only [not_and_or] at hnz
      rcases hnz with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · cases u <;> cases v₁ <;> simp_all [ket]
      · cases u <;> cases x₁ <;> simp_all [ket]
      · simp [h3]
      all_goals simp [*]

/-- Completeness for Part (b): `honestEmbStrategy d hd` wins Part (b) with probability `1`. -/
theorem honestEmbStrategy_winProb_b {d : ℕ} (hd : 1 ≤ d) :
    game3EMB_b.winProb (honestEmbStrategy d hd) = 1 := by
  let S := honestEmbStrategy d hd
  rw [ThreePlayerGame.winProb_eq_sum]
  have hquery_one : ∀ r : Bool × MSQuestion,
      ∑ p, ∑ a, ∑ b, (if game3EMB_b.accepts r p a b = true then
        S.prob (game3EMB_b.query r).1 (game3EMB_b.query r).2.1 (game3EMB_b.query r).2.2 p a b
      else 0) = 1 := by
    intro ⟨isBii, qV⟩
    let qAB : MSQuestion := if isBii then .c1 else .r2
    have hrej : ∀ (p : PVAnswer) (a b : PABAnswer),
        game3EMB_b.accepts (isBii, qV) p a b = false →
        S.prob (true, qV) (false, qAB) (false, qAB) p a b = 0 := by
      intro ⟨u, v⟩ a b hacc
      refine prob_eq_zero_of_mulVec_eq_zero S (true, qV) (false, qAB) (false, qAB) (u, v) a b ?_
      have hfac : tripleKron ((S.meas₁ (true, qV)).effect (u, v))
          ((S.meas₂ (false, qAB)).effect a) ((S.meas₃ (false, qAB)).effect b) *ᵥ S.state.ofLp =
          tripleKron ctrlHMatᴴ 1 1 *ᵥ
            (tripleKron (pureState (ket u) ⊗ₖ (stdPauliMeas qV).effect v)
              ((honestMeasAB0 d qAB).effect a) ((honestMeasAB0 d qAB).effect b) *ᵥ
              (tripleKron ctrlHMat 1 1 *ᵥ (honestEmbState d hd).ofLp)) := by
        rw [mulVec_mulVec, mulVec_mulVec, tripleKron_mul_tripleKron, tripleKron_mul_tripleKron]
        simp [S, honestEmbStrategy, honestMeasPV1, povmConjUnitary, Matrix.mul_assoc]
      rw [hfac, ctrlH_on_honestEmbState hd]
      suffices hinner : tripleKron (pureState (ket u) ⊗ₖ (stdPauliMeas qV).effect v)
            ((honestMeasAB0 d qAB).effect a) ((honestMeasAB0 d qAB).effect b) *ᵥ
            (fun ⟨⟨⟨v₁, v₂, v₃⟩, ⟨⟨a₁, a₂, a₃⟩, xa⟩⟩, ⟨⟨b₁, b₂, b₃⟩, xb⟩⟩ =>
              postCtrlHState.ofLp (((v₁, v₂), (a₁, a₂)), (b₁, b₂)) *
                ghzState.ofLp ((v₃, a₃), b₃) * (embezzleState d hd).ofLp (xa, xb)) = 0 by
        rw [hinner, mulVec_zero]
      ext ⟨⟨⟨v₁, v₂, v₃⟩, ⟨⟨a₁, a₂, a₃⟩, xa⟩⟩, ⟨⟨b₁, b₂, b₃⟩, xb⟩⟩
      simp only [Pi.zero_apply]
      rw [tripleKron_mulVec_apply]
      have hB_eff : ∀ (q : MSQuestion) (o : Bool × Bool) (p₁ p₂ : HonestRegAB d),
          (honestMeasAB0 d q).effect o p₁ p₂ =
            (stdPauliMeas q).effect o (p₁.1.1, p₁.1.2.1) (p₂.1.1, p₂.1.2.1) *
              (if p₁.1.2.2 = p₂.1.2.2 then 1 else 0) * (if p₁.2 = p₂.2 then 1 else 0) :=
        fun _ _ _ _ => by
          simp [honestMeasAB0, honestMeas12V, povmKronRight, povmReindex, Matrix.submatrix_apply,
            regVAssoc, kroneckerMap_apply, Matrix.one_apply]
      have hcol : ∑ x : HonestRegV, ∑ y : HonestRegAB d, ∑ z : HonestRegAB d,
          (pureState (ket u) ⊗ₖ (stdPauliMeas qV).effect v) (v₁, v₂, v₃) x *
          (honestMeasAB0 d qAB).effect a ((a₁, a₂, a₃), xa) y *
          (honestMeasAB0 d qAB).effect b ((b₁, b₂, b₃), xb) z *
          (postCtrlHState.ofLp (((x.1, x.2.1), (y.1.1, y.1.2.1)), (z.1.1, z.1.2.1)) *
            ghzState.ofLp ((x.2.2, y.1.2.2), z.1.2.2) * (embezzleState d hd).ofLp (y.2, z.2)) =
          ∑ x₂ : Bool, ∑ x₃ : Bool,
            ((stdPauliMeas qV).effect v (v₂, v₃) (x₂, x₃) * ghzState.ofLp ((x₃, a₃), b₃) *
              (embezzleState d hd).ofLp (xa, xb)) *
            (∑ x₁ : Bool, ∑ y₁ : Bool, ∑ y₂ : Bool, ∑ z₁ : Bool, ∑ z₂ : Bool,
              pureState (ket u) v₁ x₁ *
              (stdPauliMeas qAB).effect a (a₁, a₂) (y₁, y₂) *
              (stdPauliMeas qAB).effect b (b₁, b₂) (z₁, z₂) *
              postCtrlHState.ofLp (((x₁, x₂), (y₁, y₂)), (z₁, z₂))) := by
        have hstep1 : ∀ x : HonestRegV,
            ∑ y : HonestRegAB d, ∑ z : HonestRegAB d,
            (pureState (ket u) ⊗ₖ (stdPauliMeas qV).effect v) (v₁, v₂, v₃) x *
            (honestMeasAB0 d qAB).effect a ((a₁, a₂, a₃), xa) y *
            (honestMeasAB0 d qAB).effect b ((b₁, b₂, b₃), xb) z *
            (postCtrlHState.ofLp (((x.1, x.2.1), (y.1.1, y.1.2.1)), (z.1.1, z.1.2.1)) *
              ghzState.ofLp ((x.2.2, y.1.2.2), z.1.2.2) * (embezzleState d hd).ofLp (y.2, z.2)) =
            ∑ y₁ : Bool, ∑ y₂ : Bool, ∑ z₁ : Bool, ∑ z₂ : Bool,
              ((stdPauliMeas qV).effect v (v₂, v₃) (x.2.1, x.2.2) *
                ghzState.ofLp ((x.2.2, a₃), b₃) * (embezzleState d hd).ofLp (xa, xb)) *
              (pureState (ket u) v₁ x.1 *
                (stdPauliMeas qAB).effect a (a₁, a₂) (y₁, y₂) *
                (stdPauliMeas qAB).effect b (b₁, b₂) (z₁, z₂) *
                postCtrlHState.ofLp (((x.1, x.2.1), (y₁, y₂)), (z₁, z₂))) := by
          intro ⟨x₁, x₂, x₃⟩
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type, hB_eff, kroneckerMap_apply]
          refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
          rw [Finset.sum_eq_single a₃ (fun y₃ _ hy₃ => by simp [Ne.symm hy₃]) (by simp),
            Finset.sum_eq_single xa (fun ya _ hya => by simp [Ne.symm hya]) (by simp)]
          refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
          rw [Finset.sum_eq_single b₃ (fun z₃ _ hz₃ => by simp [Ne.symm hz₃]) (by simp),
            Finset.sum_eq_single xb (fun zb _ hzb => by simp [Ne.symm hzb]) (by simp)]
          simp only [ite_true, mul_one]; ring
        simp_rw [hstep1]
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₃ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₁ _ => by simp_rw [Finset.mul_sum]
      rw [hcol]
      refine Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun x₃ _ => ?_
      have hzero_6 : ∑ x₁ : Bool, ∑ y₁ : Bool, ∑ y₂ : Bool, ∑ z₁ : Bool, ∑ z₂ : Bool,
          pureState (ket u) v₁ x₁ *
          (stdPauliMeas qAB).effect a (a₁, a₂) (y₁, y₂) *
          (stdPauliMeas qAB).effect b (b₁, b₂) (z₁, z₂) *
          postCtrlHState.ofLp (((x₁, x₂), (y₁, y₂)), (z₁, z₂)) = 0 := by
        cases isBii
        · simp only [game3EMB_b_accepts, Bool.false_eq_true, ite_false] at hacc
          have h0 := congrFun (postCtrlHState_partBi_zero u a b hacc)
            (((v₁, x₂), (a₁, a₂)), (b₁, b₂))
          simp only [Pi.zero_apply, mulVec, dotProduct, tripleKron, kroneckerMap_apply,
            Fintype.sum_prod_type, Matrix.one_apply] at h0
          have h0' : ∑ x₁ : Bool, ∑ y₁ : Bool, ∑ y₂ : Bool, ∑ z₁ : Bool, ∑ z₂ : Bool,
              pureState (ket u) v₁ x₁ * (stdPauliMeas .r2).effect a (a₁, a₂) (y₁, y₂) *
                (stdPauliMeas .r2).effect b (b₁, b₂) (z₁, z₂) *
                postCtrlHState.ofLp (((x₁, x₂), (y₁, y₂)), (z₁, z₂)) = 0 := by
            rw [← h0]; symm
            refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [Finset.sum_eq_single x₂ (fun x₂' _ hx₂' => by simp [Ne.symm hx₂']) (by simp)]
            simp
          simpa [qAB] using h0'
        · simp only [game3EMB_b_accepts, ite_true] at hacc
          have h0 := congrFun (postCtrlHState_partBii_zero u a b hacc)
            (((v₁, x₂), (a₁, a₂)), (b₁, b₂))
          simp only [Pi.zero_apply, mulVec, dotProduct, tripleKron, kroneckerMap_apply,
            Fintype.sum_prod_type, Matrix.one_apply] at h0
          have h0' : ∑ x₁ : Bool, ∑ y₁ : Bool, ∑ y₂ : Bool, ∑ z₁ : Bool, ∑ z₂ : Bool,
              pureState (ket u) v₁ x₁ * (stdPauliMeas .c1).effect a (a₁, a₂) (y₁, y₂) *
                (stdPauliMeas .c1).effect b (b₁, b₂) (z₁, z₂) *
                postCtrlHState.ofLp (((x₁, x₂), (y₁, y₂)), (z₁, z₂)) = 0 := by
            rw [← h0]; symm
            refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [Finset.sum_eq_single x₂ (fun x₂' _ hx₂' => by simp [Ne.symm hx₂']) (by simp)]
            simp
          simpa [qAB] using h0'
      rw [hzero_6, mul_zero]
    have hsum := S.sum_prob (true, qV) (false, qAB) (false, qAB)
    have hqeq : game3EMB_b.query (isBii, qV) = ((true, qV), (false, qAB), (false, qAB)) := by
      cases isBii <;> simp [game3EMB_b_query, qAB]
    rw [hqeq, ← hsum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hacc
    · rfl
    · exact (hrej p a b (Bool.eq_false_iff.mpr hacc)).symm
  simp_rw [show honestEmbStrategy d hd = S from rfl, hquery_one, mul_one]
  have h1 := game3EMB_b.seed.tsum_coe
  rw [tsum_fintype] at h1
  rw [← ENNReal.toReal_sum (fun r _ => game3EMB_b.seed.apply_ne_top r), h1, ENNReal.toReal_one]

/-- Completeness for Part (c): `honestEmbStrategy d hd` wins Part (c) with probability `1`. -/
theorem honestEmbStrategy_winProb_c {d : ℕ} (hd : 1 ≤ d) :
    game3EMB_c.winProb (honestEmbStrategy d hd) = 1 := by
  let S := honestEmbStrategy d hd
  rw [ThreePlayerGame.winProb_eq_sum]
  simp only [game3EMB_c_seed, game3EMB_c_query, game3EMB_c_accepts, Fintype.sum_unique,
    PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
  have hrej : ∀ (p : PVAnswer) (a b : PABAnswer),
      decide (a.1 = p.2.2 && b.1 = p.2.2) = false →
      S.prob (true, .r2) (false, .r2) (false, .r2) p a b = 0 := by
    intro ⟨u, v⟩ a b hacc
    refine prob_eq_zero_of_mulVec_eq_zero S (true, .r2) (false, .r2) (false, .r2) (u, v) a b ?_
    have hfac : tripleKron ((S.meas₁ (true, .r2)).effect (u, v))
        ((S.meas₂ (false, .r2)).effect a) ((S.meas₃ (false, .r2)).effect b) *ᵥ S.state.ofLp =
        tripleKron ctrlHMatᴴ 1 1 *ᵥ
          (tripleKron (pureState (ket u) ⊗ₖ (stdPauliMeas .r2).effect v)
            ((honestMeasAB0 d .r2).effect a) ((honestMeasAB0 d .r2).effect b) *ᵥ
            (tripleKron ctrlHMat 1 1 *ᵥ (honestEmbState d hd).ofLp)) := by
      rw [mulVec_mulVec, mulVec_mulVec, tripleKron_mul_tripleKron, tripleKron_mul_tripleKron]
      simp [S, honestEmbStrategy, honestMeasPV1, povmConjUnitary, Matrix.mul_assoc]
    rw [hfac, ctrlH_on_honestEmbState hd]
    suffices h0 : tripleKron (pureState (ket u) ⊗ₖ (stdPauliMeas .r2).effect v)
          ((honestMeasAB0 d .r2).effect a) ((honestMeasAB0 d .r2).effect b) *ᵥ
          (fun ⟨⟨⟨v₁, v₂, v₃⟩, ⟨⟨a₁, a₂, a₃⟩, xa⟩⟩, ⟨⟨b₁, b₂, b₃⟩, xb⟩⟩ =>
            postCtrlHState.ofLp (((v₁, v₂), (a₁, a₂)), (b₁, b₂)) *
              ghzState.ofLp ((v₃, a₃), b₃) * (embezzleState d hd).ofLp (xa, xb)) = 0 by
      rw [h0, mulVec_zero]
    ext ⟨⟨⟨v₁, v₂, v₃⟩, ⟨⟨a₁, a₂, a₃⟩, xa⟩⟩, ⟨⟨b₁, b₂, b₃⟩, xb⟩⟩
    simp only [Pi.zero_apply]
    rw [tripleKron_mulVec_apply]
    refine Finset.sum_eq_zero fun ⟨x₁, x₂, x₃⟩ _ =>
      Finset.sum_eq_zero fun ⟨⟨y₁, y₂, y₃⟩, ya⟩ _ =>
      Finset.sum_eq_zero fun ⟨⟨z₁, z₂, z₃⟩, zb⟩ _ => ?_
    simp only [kroneckerMap_apply, honestMeasAB0, honestMeas12V, povmKronRight, povmReindex,
      Matrix.submatrix_apply, regVAssoc, Equiv.coe_fn_symm_mk, Matrix.one_apply,
      stdPauliMeas_effect_r2]
    by_cases hcond : x₂ = v.2 ∧ y₂ = a.1 ∧ z₂ = b.1
    · rcases hcond with ⟨hx2, hy2, hz2⟩
      rw [hx2, hy2, hz2]
      have hne : ¬ (v.2 = a.1 ∧ a.1 = b.1) := by
        intro ⟨h1, h2⟩
        simp [h1.symm, h2.symm] at hacc
      have hp0 : postCtrlHState.ofLp (((x₁, v.2), (y₁, a.1)), (z₁, b.1)) = 0 := by
        simp only [postCtrlHState]
        refine Finset.sum_eq_zero fun w _ => ?_
        simp [ghzState_apply, hne]
      rw [hp0]; simp
    · simp only [not_and_or] at hcond
      split_ifs <;> grind
  rw [← S.sum_prob (true, .r2) (false, .r2) (false, .r2)]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hacc
  · rfl
  · exact (hrej p a b (Bool.eq_false_iff.mpr hacc)).symm

/-- Ideal post-unitary `u = 0` branch vector for Part (d) (`eq:state-2`):
`(1/√2) |000⟩₁ ⊗ |GHZ⟩₂ ⊗ |GHZ⟩₃ ⊗ |Γ_d⟩`. -/
private noncomputable def idealPartD0 (d : ℕ) (hd : 1 ≤ d) :
    EuclideanSpace ℂ ((HonestRegV × HonestRegAB d) × HonestRegAB d) :=
  WithLp.toLp 2 fun ⟨⟨⟨v₁, v₂, v₃⟩, ⟨⟨a₁, a₂, a₃⟩, xa⟩⟩, ⟨⟨b₁, b₂, b₃⟩, xb⟩⟩ =>
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (if v₁ = false ∧ a₁ = false ∧ b₁ = false then 1 else 0) *
      ghzState.ofLp ((v₂, a₂), b₂) * ghzState.ofLp ((v₃, a₃), b₃) *
      (embezzleState d hd).ofLp (xa, xb)

/-- Explicit coordinate formula for the actual post-measurement Part `(d)` state (`u = 0`). -/
private theorem partD_act0_apply {d : ℕ} (hd : 1 ≤ d)
    (v₁ v₂ v₃ a₁ a₂ a₃ : Bool) (xa : Fin d → Bool) (b₁ b₂ b₃ : Bool) (xb : Fin d → Bool) :
    ((tripleOp1 (pureState (ket false) ⊗ₖ (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)) *
        tripleKron ctrlHMat (embUnitaryAB d hd) (embUnitaryAB d hd)) *ᵥ
        (honestEmbState d hd).ofLp)
      (((v₁, v₂, v₃), ((a₁, a₂, a₃), xa)), ((b₁, b₂, b₃), xb)) =
    if v₁ = false then
      (if v₂ = false ∧ a₂ = false ∧ b₂ = false then
        (if a₁ = false ∧ b₁ = false then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ghzState.ofLp ((v₃, a₃), b₃) * (embezzleState d hd).ofLp (xa, xb)
        else 0)
      else if v₂ = true ∧ a₂ = true ∧ b₂ = true then
        (2⁻¹ : ℂ) *
          ((leftShiftUnitary d hd ⊗ₖ leftShiftUnitary d hd) *ᵥ
            (pairWithAnc eprState (embezzleState d hd)).ofLp) ((!a₁, xa), (!b₁, xb)) *
          ghzState.ofLp ((v₃, a₃), b₃)
      else 0)
    else 0 := by
  let U_tot := tripleKron ctrlHMat (embUnitaryAB d hd) (embUnitaryAB d hd)
  let P0V : Matrix HonestRegV HonestRegV ℂ := pureState (ket false) ⊗ₖ 1
  have hstep : ((tripleOp1 P0V * U_tot) *ᵥ (honestEmbState d hd).ofLp)
      (((v₁, v₂, v₃), ((a₁, a₂, a₃), xa)), ((b₁, b₂, b₃), xb)) =
      (if v₁ = false then 1 else 0) *
        (U_tot *ᵥ (honestEmbState d hd).ofLp)
          (((v₁, v₂, v₃), ((a₁, a₂, a₃), xa)), ((b₁, b₂, b₃), xb)) := by
    rw [← mulVec_mulVec, tripleOp1_mulVec_apply]
    simp_rw [Fintype.sum_prod_type]
    simp only [P0V, kroneckerMap_apply, pureState_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single v₁ (fun x₁ _ hx₁ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by cases v₁ <;> cases x₁ <;> simp_all [ket]) (by simp)]
    rw [Finset.sum_eq_single v₂ (fun x₂ _ hx₂ => Finset.sum_eq_zero fun _ _ =>
      by simp [Ne.symm hx₂]) (by simp)]
    rw [Finset.sum_eq_single v₃ (fun x₃ _ hx₃ => by simp [Ne.symm hx₃]) (by simp)]
    cases v₁ <;> simp [ket]
  change ((tripleOp1 P0V * U_tot) *ᵥ (honestEmbState d hd).ofLp) _ = _
  rw [hstep]
  cases v₁
  · simp only [ite_true, one_mul]
    dsimp only [U_tot]
    rw [tripleKron_mulVec_apply]
    have hcol : ∑ x : HonestRegV, ∑ y : HonestRegAB d, ∑ z : HonestRegAB d,
        ctrlHMat (false, v₂, v₃) x * embUnitaryAB d hd ((a₁, a₂, a₃), xa) y *
        embUnitaryAB d hd ((b₁, b₂, b₃), xb) z * (honestEmbState d hd).ofLp ((x, y), z) =
        ∑ x₁ : Bool, ∑ y₁ : Bool, ∑ ya : Fin d → Bool, ∑ z₁ : Bool, ∑ zb : Fin d → Bool,
          (if v₂ then hadamardMat false x₁ else if false = x₁ then 1 else 0) *
          (if a₂ then leftShiftUnitary d hd (!a₁, xa) (y₁, ya)
            else if a₁ = y₁ ∧ xa = ya then 1 else 0) *
          (if b₂ then leftShiftUnitary d hd (!b₁, xb) (z₁, zb)
            else if b₁ = z₁ ∧ xb = zb then 1 else 0) *
          (ghzState.ofLp ((x₁, y₁), z₁) * ghzState.ofLp ((v₂, a₂), b₂) *
            ghzState.ofLp ((v₃, a₃), b₃) * (embezzleState d hd).ofLp (ya, zb)) := by
      have hpull : ∀ x : HonestRegV,
          ∑ y : HonestRegAB d, ∑ z : HonestRegAB d,
            ctrlHMat (false, v₂, v₃) x * embUnitaryAB d hd ((a₁, a₂, a₃), xa) y *
              embUnitaryAB d hd ((b₁, b₂, b₃), xb) z * (honestEmbState d hd).ofLp ((x, y), z) =
          ctrlHMat (false, v₂, v₃) x * ∑ y : HonestRegAB d, ∑ z : HonestRegAB d,
            embUnitaryAB d hd ((a₁, a₂, a₃), xa) y *
              embUnitaryAB d hd ((b₁, b₂, b₃), xb) z * (honestEmbState d hd).ofLp ((x, y), z) :=
        fun x => by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hpull]; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single v₂ (fun x₂ _ hx₂ => Finset.sum_eq_zero
        fun _ _ => by simp [ctrlHMat, Ne.symm hx₂]) (by simp),
        Finset.sum_eq_single v₃ (fun x₃ _ hx₃ => by simp [ctrlHMat, Ne.symm hx₃]) (by simp)]
      simp only [ctrlHMat, and_self, ite_true]
      have hyz : ∑ y : HonestRegAB d, ∑ z : HonestRegAB d,
          embUnitaryAB d hd ((a₁, a₂, a₃), xa) y * embUnitaryAB d hd ((b₁, b₂, b₃), xb) z *
            (honestEmbState d hd).ofLp (((x₁, v₂, v₃), y), z) =
          ∑ y₁ : Bool, ∑ ya : Fin d → Bool, ∑ z₁ : Bool, ∑ zb : Fin d → Bool,
            (if a₂ then leftShiftUnitary d hd (!a₁, xa) (y₁, ya)
              else if a₁ = y₁ ∧ xa = ya then 1 else 0) *
            (if b₂ then leftShiftUnitary d hd (!b₁, xb) (z₁, zb)
              else if b₁ = z₁ ∧ xb = zb then 1 else 0) *
            (ghzState.ofLp ((x₁, y₁), z₁) * ghzState.ofLp ((v₂, a₂), b₂) *
              ghzState.ofLp ((v₃, a₃), b₃) * (embezzleState d hd).ofLp (ya, zb)) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        dsimp only [embUnitaryAB, honestEmbState]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single a₂ (fun y₂ _ hy₂ => Finset.sum_eq_zero
          fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [Ne.symm hy₂]) (by simp),
          Finset.sum_eq_single a₃ (fun y₃ _ hy₃ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hy₃]) (by simp)]
        refine Finset.sum_congr rfl fun ya _ => ?_
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun z₁ _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single b₂ (fun z₂ _ hz₂ => Finset.sum_eq_zero
          fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hz₂]) (by simp),
          Finset.sum_eq_single b₃ (fun z₃ _ hz₃ => Finset.sum_eq_zero fun _ _ => by
            simp [Ne.symm hz₃]) (by simp)]
        exact Finset.sum_congr rfl fun zb _ => by simp only [and_self, ite_true]
      rw [hyz]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hcol]
    cases v₂ <;> cases a₂ <;> cases b₂ <;> try (simp [ghzState_apply]; done)
    · simp only [Bool.false_eq_true, ite_false, and_self, ite_true]
      rw [Finset.sum_eq_single false (fun x₁ _ hx₁ => by simp [Ne.symm hx₁]) (by simp),
        Finset.sum_eq_single a₁ (fun y₁ _ hy₁ => by simp [Ne.symm hy₁]) (by simp),
        Finset.sum_eq_single xa (fun ya _ hya => by simp [Ne.symm hya]) (by simp),
        Finset.sum_eq_single b₁ (fun z₁ _ hz₁ => by simp [Ne.symm hz₁]) (by simp),
        Finset.sum_eq_single xb (fun zb _ hzb => by simp [Ne.symm hzb]) (by simp)]
      cases a₁ <;> cases b₁ <;> simp [ghzState_apply]
    · simp only [Bool.true_eq_false, ite_true, ite_false, and_self]
      have hx1_sum : ∀ y₁ z₁ : Bool,
          ∑ x₁ : Bool, hadamardMat false x₁ * ghzState.ofLp ((x₁, y₁), z₁) =
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * eprState.ofLp (y₁, z₁) := fun y₁ z₁ => by
        rw [Fintype.sum_bool]
        cases y₁ <;> cases z₁ <;>
          simp [hadamardMat, sigmaX_apply, sigmaZ_apply, ghzState_apply, eprState_apply]
      have hsw : ∑ x₁ : Bool, ∑ y₁ : Bool, ∑ ya : Fin d → Bool, ∑ z₁ : Bool, ∑ zb : Fin d → Bool,
          hadamardMat false x₁ * leftShiftUnitary d hd (!a₁, xa) (y₁, ya) *
            leftShiftUnitary d hd (!b₁, xb) (z₁, zb) *
            (ghzState.ofLp ((x₁, y₁), z₁) * ghzState.ofLp ((true, true), true) *
              ghzState.ofLp ((v₃, a₃), b₃) * (embezzleState d hd).ofLp (ya, zb)) =
          ∑ y₁ : Bool, ∑ ya : Fin d → Bool, ∑ z₁ : Bool, ∑ zb : Fin d → Bool,
            (∑ x₁ : Bool, hadamardMat false x₁ * ghzState.ofLp ((x₁, y₁), z₁)) *
            leftShiftUnitary d hd (!a₁, xa) (y₁, ya) * leftShiftUnitary d hd (!b₁, xb) (z₁, zb) *
            (ghzState.ofLp ((true, true), true) * ghzState.ofLp ((v₃, a₃), b₃) *
              (embezzleState d hd).ofLp (ya, zb)) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ya _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z₁ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun zb _ => ?_
        simp_rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x₁ _ => by ring
      have hghz_ttt : ghzState.ofLp ((true, true), true) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
        simp [ghzState_apply]
      rw [hsw]; simp_rw [hx1_sum, hghz_ttt]
      simp only [mulVec, dotProduct, kroneckerMap_apply, pairWithAnc_ofLp, Fintype.sum_prod_type]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun ya _ =>
        Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun zb _ => ?_
      rw [← inv_sqrt_two_mul_self]; ring
  · simp

/-- Pointwise coordinate formula for the difference between actual and ideal Part `(d)` states. -/
private theorem partD_diff_apply {d : ℕ} (hd : 1 ≤ d)
    (p : (HonestRegV × HonestRegAB d) × HonestRegAB d) :
    ((WithLp.toLp 2 ((tripleOp1 (pureState (ket false) ⊗ₖ
        (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)) *
        tripleKron ctrlHMat (embUnitaryAB d hd) (embUnitaryAB d hd)) *ᵥ
        (honestEmbState d hd).ofLp) : EuclideanSpace ℂ _) - idealPartD0 d hd).ofLp p =
      if p.1.1.1 = false ∧ p.1.1.2.1 = true ∧ p.1.2.1.2.1 = true ∧ p.2.1.2.1 = true then
        (2⁻¹ : ℂ) * (WithLp.toLp 2 ((leftShiftUnitary d hd ⊗ₖ leftShiftUnitary d hd) *ᵥ
            (pairWithAnc eprState (embezzleState d hd)).ofLp) -
          pairWithAnc (prodState ket1 ket1) (embezzleState d hd)).ofLp
            ((!p.1.2.1.1, p.1.2.2), (!p.2.1.1, p.2.2)) *
          ghzState.ofLp ((p.1.1.2.2, p.1.2.1.2.2), p.2.1.2.2)
      else 0 := by
  rcases p with ⟨⟨⟨v₁, v₂, v₃⟩, ⟨⟨a₁, a₂, a₃⟩, xa⟩⟩, ⟨⟨b₁, b₂, b₃⟩, xb⟩⟩
  rw [WithLp.ofLp_sub, Pi.sub_apply]
  change ((tripleOp1 _ * tripleKron _ _ _) *ᵥ (honestEmbState d hd).ofLp) _ - _ = _
  rw [partD_act0_apply hd v₁ v₂ v₃ a₁ a₂ a₃ xa b₁ b₂ b₃ xb]
  simp only [idealPartD0, WithLp.ofLp_sub, Pi.sub_apply, pairWithAnc_ofLp, prodState_apply]
  have hg0 : ghzState.ofLp ((false, false), false) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    simp [ghzState_apply]
  have hg1 : ghzState.ofLp ((true, true), true) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    simp [ghzState_apply]
  have hgz : ∀ x y z : Bool, ¬(x = y ∧ y = z) → ghzState.ofLp ((x, y), z) = 0 := fun x y z h =>
    by simp [ghzState_apply, h]
  cases v₁
  · cases v₂ <;> cases a₂ <;> cases b₂ <;> try (simp [hgz]; done)
    · cases a₁ <;> cases b₁ <;> simp [hg0]
    · have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 2⁻¹ := by
        rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      cases a₁ <;> cases b₁ <;> simp [hg1, ket1_apply]; ring_nf; rw [hsq]; ring
  · simp

/-- Squared norm bound between the actual and ideal post-measurement Part `(d)` states (`u = 0`). -/
private theorem norm_sq_partD_diff_le {d : ℕ} (hd : 1 ≤ d) :
    let U_tot := tripleKron ctrlHMat (embUnitaryAB d hd) (embUnitaryAB d hd)
    let P0V : Matrix HonestRegV HonestRegV ℂ := pureState (ket false) ⊗ₖ 1
    ‖(WithLp.toLp 2 ((tripleOp1 P0V * U_tot) *ᵥ (honestEmbState d hd).ofLp) :
        EuclideanSpace ℂ _) - idealPartD0 d hd‖ ^ 2 ≤ 1 / (2 * (d : ℝ)) := by
  intro U_tot P0V
  let δvec := WithLp.toLp 2 ((leftShiftUnitary d hd ⊗ₖ leftShiftUnitary d hd) *ᵥ
      (pairWithAnc eprState (embezzleState d hd)).ofLp) -
    pairWithAnc (prodState ket1 ket1) (embezzleState d hd)
  have hpt : ∀ p : (HonestRegV × HonestRegAB d) × HonestRegAB d,
      ((WithLp.toLp 2 ((tripleOp1 P0V * U_tot) *ᵥ (honestEmbState d hd).ofLp) :
          EuclideanSpace ℂ _) - idealPartD0 d hd).ofLp p =
        if p.1.1.1 = false ∧ p.1.1.2.1 = true ∧ p.1.2.1.2.1 = true ∧ p.2.1.2.1 = true then
          (2⁻¹ : ℂ) * δvec.ofLp ((!p.1.2.1.1, p.1.2.2), (!p.2.1.1, p.2.2)) *
            ghzState.ofLp ((p.1.1.2.2, p.1.2.1.2.2), p.2.1.2.2)
        else 0 := partD_diff_apply hd
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp_rw [hpt, Fintype.sum_prod_type]
  have hpow2 : (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [Fintype.sum_bool]
  simp only [Bool.true_eq_false, false_and, ite_false, norm_zero, hpow2, Finset.sum_const_zero,
    zero_add, true_and]
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, false_and, ite_false, norm_zero, hpow2, Finset.sum_const_zero,
    add_zero, true_and]
  have hinner_collapse : ∀ v₃ : Bool,
      ∑ a₁ : Bool, ∑ a₂ : Bool, ∑ a₃ : Bool, ∑ xa : Fin d → Bool,
      ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ xb : Fin d → Bool,
      ‖(if a₂ = true ∧ b₂ = true then
        (2⁻¹ : ℂ) * δvec.ofLp ((!a₁, xa), (!b₁, xb)) * ghzState.ofLp ((v₃, a₃), b₃)
      else 0)‖ ^ 2 =
      (4⁻¹ : ℝ) * (∑ a₃ : Bool, ∑ b₃ : Bool, ‖ghzState.ofLp ((v₃, a₃), b₃)‖ ^ 2) *
        ‖δvec‖ ^ 2 := by
    intro v₃
    have h1 : ∀ a₁ : Bool,
        ∑ a₂ : Bool, ∑ a₃ : Bool, ∑ xa : Fin d → Bool,
        ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ xb : Fin d → Bool,
        ‖(if a₂ = true ∧ b₂ = true then
          (2⁻¹ : ℂ) * δvec.ofLp ((!a₁, xa), (!b₁, xb)) * ghzState.ofLp ((v₃, a₃), b₃)
        else 0)‖ ^ 2 =
        ∑ a₃ : Bool, ∑ xa : Fin d → Bool, ∑ b₁ : Bool, ∑ b₃ : Bool, ∑ xb : Fin d → Bool,
          (4⁻¹ : ℝ) * ‖δvec.ofLp ((!a₁, xa), (!b₁, xb))‖ ^ 2 *
            ‖ghzState.ofLp ((v₃, a₃), b₃)‖ ^ 2 := fun a₁ => by
      rw [Fintype.sum_bool]
      simp only [Bool.false_eq_true, false_and, ite_false, norm_zero, hpow2, Finset.sum_const_zero,
        add_zero, true_and]
      refine Finset.sum_congr rfl fun a₃ _ => Finset.sum_congr rfl fun xa _ =>
        Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Fintype.sum_bool]
      simp only [Bool.false_eq_true, ite_false, ite_true, norm_zero, hpow2, Finset.sum_const_zero,
        add_zero]
      refine Finset.sum_congr rfl fun b₃ _ => Finset.sum_congr rfl fun xb _ => ?_
      simp only [norm_mul, mul_pow, norm_inv, Complex.norm_ofNat]; norm_num
    simp_rw [h1]
    have hδ_sum : ∑ a₁ : Bool, ∑ xa : Fin d → Bool, ∑ b₁ : Bool, ∑ xb : Fin d → Bool,
        ‖δvec.ofLp ((!a₁, xa), (!b₁, xb))‖ ^ 2 = ‖δvec‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp only [Fintype.sum_prod_type]
      have hnot1 : ∀ f : Bool → ℝ, ∑ b : Bool, f (!b) = ∑ b : Bool, f b := fun f => by
        rw [Fintype.sum_bool, Fintype.sum_bool, add_comm]; rfl
      rw [hnot1 (fun a₁ => ∑ xa, ∑ b₁, ∑ xb, ‖δvec.ofLp ((a₁, xa), (!b₁, xb))‖ ^ 2)]
      exact Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun xa _ =>
        hnot1 (fun b₁ => ∑ xb, ‖δvec.ofLp ((a₁, xa), (b₁, xb))‖ ^ 2)
    have hstep1 : ∀ a₁ a₃ xa b₁,
        ∑ b₃ : Bool, ∑ xb : Fin d → Bool,
          (4⁻¹ : ℝ) * ‖δvec.ofLp ((!a₁, xa), (!b₁, xb))‖ ^ 2 *
            ‖ghzState.ofLp ((v₃, a₃), b₃)‖ ^ 2 =
        (∑ b₃ : Bool, ‖ghzState.ofLp ((v₃, a₃), b₃)‖ ^ 2) *
          ((4⁻¹ : ℝ) * ∑ xb : Fin d → Bool, ‖δvec.ofLp ((!a₁, xa), (!b₁, xb))‖ ^ 2) :=
      fun a₁ a₃ xa b₁ => by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b₃ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun xb _ => by ring
    simp_rw [hstep1, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hδ_sum]; ring
  simp_rw [hinner_collapse, ← Finset.sum_mul, ← Finset.mul_sum]
  have hghz2 : ∑ v₃ : Bool, ∑ a₃ : Bool, ∑ b₃ : Bool, ‖ghzState.ofLp ((v₃, a₃), b₃)‖ ^ 2 = 1 := by
    have h := congrArg (· ^ 2) norm_ghzState
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fintype.sum_prod_type, Fintype.sum_prod_type] at h
    simpa using h
  rw [hghz2, mul_one]
  have hle := norm_sq_leftShift_embezzleState_sub_le hd
  calc (4⁻¹ : ℝ) * ‖δvec‖ ^ 2 ≤ (4⁻¹ : ℝ) * (2 / (d : ℝ)) := by gcongr
    _ = 1 / (2 * (d : ℝ)) := by ring

/-- Completeness for Part (d): `honestEmbStrategy d hd` wins Part (d) with probability at least
`1 - 1 / (2 * d)`. -/
theorem honestEmbStrategy_winProb_d {d : ℕ} (hd : 1 ≤ d) :
    1 - 1 / (2 * (d : ℝ)) ≤ game3EMB_d.winProb (honestEmbStrategy d hd) := by
  let S := honestEmbStrategy d hd
  let U_tot := tripleKron ctrlHMat (embUnitaryAB d hd) (embUnitaryAB d hd)
  let P0V : Matrix HonestRegV HonestRegV ℂ := pureState (ket false) ⊗ₖ 1
  let ψ_act0 : EuclideanSpace ℂ ((HonestRegV × HonestRegAB d) × HonestRegAB d) :=
    WithLp.toLp 2 ((tripleOp1 P0V * U_tot) *ᵥ (honestEmbState d hd).ofLp)
  let ψ_id0 := idealPartD0 d hd
  have hdiff_sq : ‖ψ_act0 - ψ_id0‖ ^ 2 ≤ 1 / (2 * (d : ℝ)) := norm_sq_partD_diff_le hd
  have hquery_ge : ∀ r : MSQuestion × MSQuestion × MSQuestion,
      1 - 1 / (2 * (d : ℝ)) ≤ ∑ p, ∑ a, ∑ b, (if game3EMB_d.accepts r p a b = true then
        S.prob (game3EMB_d.query r).1 (game3EMB_d.query r).2.1 (game3EMB_d.query r).2.2 p a b
      else 0) := by
    intro ⟨qV, qA, qB⟩
    let M23 (q : MSQuestion) (c : Bool × Bool) : Matrix (HonestRegAB d) (HonestRegAB d) ℂ :=
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ (stdPauliMeas q).effect c) ⊗ₖ
        (1 : Matrix (Fin d → Bool) (Fin d → Bool) ℂ)
    let R : Matrix ((HonestRegV × HonestRegAB d) × HonestRegAB d)
        ((HonestRegV × HonestRegAB d) × HonestRegAB d) ℂ :=
      ∑ v : Bool × Bool, ∑ a : Bool × Bool, ∑ b : Bool × Bool,
        if pauliTestAccepts qV qA qB v a b = false then
          tripleKron (pureState (ket false) ⊗ₖ (stdPauliMeas qV).effect v) (M23 qA a) (M23 qB b)
        else 0
    have hR_proj : R.IsHermitian ∧ R * R = R := by
      have hterm_H : ∀ v a b, (tripleKron (pureState (ket false) ⊗ₖ (stdPauliMeas qV).effect v)
          (M23 qA a) (M23 qB b)).IsHermitian := fun v a b =>
        ((((posSemidef_pureState _).kronecker ((stdPauliMeas qV).posSemidef v)).kronecker
          ((Matrix.PosSemidef.one.kronecker ((stdPauliMeas qA).posSemidef a)).kronecker
            Matrix.PosSemidef.one)).kronecker
          ((Matrix.PosSemidef.one.kronecker ((stdPauliMeas qB).posSemidef b)).kronecker
            Matrix.PosSemidef.one)).isHermitian
      have hterm_mul : ∀ v a b v' a' b',
          tripleKron (pureState (ket false) ⊗ₖ (stdPauliMeas qV).effect v) (M23 qA a) (M23 qB b) *
          tripleKron (pureState (ket false) ⊗ₖ (stdPauliMeas qV).effect v') (M23 qA a')
            (M23 qB b') =
          if v = v' ∧ a = a' ∧ b = b' then
            tripleKron (pureState (ket false) ⊗ₖ (stdPauliMeas qV).effect v) (M23 qA a) (M23 qB b)
          else 0 := by
        intro v a b v' a' b'; rw [tripleKron_mul_tripleKron]
        have h00 := pureState_mul_self_of_norm_eq_one (ket false) (norm_ket false)
        by_cases h : v = v' ∧ a = a' ∧ b = b'
        · rcases h with ⟨rfl, rfl, rfl⟩
          have hv : (stdPauliMeas qV).effect v * (stdPauliMeas qV).effect v =
              (stdPauliMeas qV).effect v := isProjective_stdPauliMeas qV v
          have ha : (stdPauliMeas qA).effect a * (stdPauliMeas qA).effect a =
              (stdPauliMeas qA).effect a := isProjective_stdPauliMeas qA a
          have hb : (stdPauliMeas qB).effect b * (stdPauliMeas qB).effect b =
              (stdPauliMeas qB).effect b := isProjective_stdPauliMeas qB b
          simp only [and_self, ite_true, M23, ← mul_kronecker_mul, Matrix.mul_one, h00, hv, ha, hb]
        · simp only [h, ite_false]; simp only [not_and_or] at h
          rcases h with hv | ha | hb
          · rw [← mul_kronecker_mul,
              projective_effect_mul_of_ne _ (isProjective_stdPauliMeas qV) hv,
              kronecker_zero, tripleKron, zero_kronecker, zero_kronecker]
          · simp only [M23, ← mul_kronecker_mul,
              projective_effect_mul_of_ne _ (isProjective_stdPauliMeas qA) ha,
              kronecker_zero, zero_kronecker, tripleKron]
          · simp only [M23, ← mul_kronecker_mul,
              projective_effect_mul_of_ne _ (isProjective_stdPauliMeas qB) hb,
              kronecker_zero, zero_kronecker, tripleKron]
      refine ⟨?_, ?_⟩
      · rw [Matrix.IsHermitian]; dsimp only [R]; simp only [conjTranspose_sum]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => by
            split_ifs <;> [exact (hterm_H v a b).eq; exact conjTranspose_zero]
      · dsimp only [R]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => ?_
        split_ifs with hacc
        · rw [Finset.sum_eq_single v (fun v' _ hv' => Finset.sum_eq_zero fun a' _ =>
              Finset.sum_eq_zero fun b' _ => by
                split_ifs <;> [rw [hterm_mul]; skip] <;> simp [Ne.symm hv']) (by simp)]
          rw [Finset.sum_eq_single a (fun a' _ ha' => Finset.sum_eq_zero fun b' _ => by
                split_ifs <;> [rw [hterm_mul]; skip] <;> simp [Ne.symm ha']) (by simp)]
          rw [Finset.sum_eq_single b (fun b' _ hb' => by
                split_ifs <;> [rw [hterm_mul]; skip] <;> simp [Ne.symm hb']) (by simp)]
          simp [hacc, hterm_mul]
        · simp
    have hR_id0 : R *ᵥ ψ_id0.ofLp = 0 := by
      dsimp only [R]
      simp only [sum_mulVec]
      refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun a _ =>
        Finset.sum_eq_zero fun b _ => ?_
      split_ifs with hacc
      · ext ⟨⟨⟨v₁, v₂, v₃⟩, ⟨⟨a₁, a₂, a₃⟩, xa⟩⟩, ⟨⟨b₁, b₂, b₃⟩, xb⟩⟩
        have hzero := congrFun (stdPauliMeas_twoGHZ_reject_zero qV qA qB v a b hacc)
          (((v₂, v₃), (a₂, a₃)), (b₂, b₃))
        simp only [Pi.zero_apply, mulVec, dotProduct, tripleKron, kroneckerMap_apply,
          Fintype.sum_prod_type] at hzero ⊢
        simp only [M23, kroneckerMap_apply, pureState_apply, Matrix.one_apply, ψ_id0, idealPartD0]
        have hcol : ∑ x₁ : Bool, ∑ x₂ : Bool, ∑ x₃ : Bool,
            ∑ y₁ : Bool, ∑ y₂ : Bool, ∑ y₃ : Bool, ∑ ya : Fin d → Bool,
            ∑ z₁ : Bool, ∑ z₂ : Bool, ∑ z₃ : Bool, ∑ zb : Fin d → Bool,
            (ket false).ofLp v₁ * star ((ket false).ofLp x₁) *
              (stdPauliMeas qV).effect v (v₂, v₃) (x₂, x₃) *
            ((if a₁ = y₁ then 1 else 0) * (stdPauliMeas qA).effect a (a₂, a₃) (y₂, y₃) *
              (if xa = ya then 1 else 0)) *
            ((if b₁ = z₁ then 1 else 0) * (stdPauliMeas qB).effect b (b₂, b₃) (z₂, z₃) *
              (if xb = zb then 1 else 0)) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if x₁ = false ∧ y₁ = false ∧ z₁ = false then 1 else 0) *
              ghzState.ofLp ((x₂, y₂), z₂) * ghzState.ofLp ((x₃, y₃), z₃) *
              (embezzleState d hd).ofLp (ya, zb)) =
            ((ket false).ofLp v₁ * (if a₁ = false then 1 else 0) * (if b₁ = false then 1 else 0) *
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (embezzleState d hd).ofLp (xa, xb)) *
            (∑ x₂ : Bool, ∑ x₃ : Bool, ∑ y₂ : Bool, ∑ y₃ : Bool, ∑ z₂ : Bool, ∑ z₃ : Bool,
              (stdPauliMeas qV).effect v (v₂, v₃) (x₂, x₃) *
              (stdPauliMeas qA).effect a (a₂, a₃) (y₂, y₃) *
              (stdPauliMeas qB).effect b (b₂, b₃) (z₂, z₃) *
              (ghzState.ofLp ((x₂, y₂), z₂) * ghzState.ofLp ((x₃, y₃), z₃))) := by
          rw [Finset.sum_eq_single false (fun x₁ _ hx₁ => by simp [hx₁]) (by simp), Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₃ _ => ?_
          rw [Finset.sum_eq_single false (fun y₁ _ hy₁ => by simp [hy₁]) (by simp), Finset.mul_sum]
          refine Finset.sum_congr rfl fun y₂ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y₃ _ => ?_
          rw [Finset.sum_eq_single xa (fun ya _ hya => by simp [Ne.symm hya]) (by simp),
            Finset.sum_eq_single false (fun z₁ _ hz₁ => by simp [hz₁]) (by simp), Finset.mul_sum]
          refine Finset.sum_congr rfl fun z₂ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z₃ _ => ?_
          rw [Finset.sum_eq_single xb (fun zb _ hzb => by simp [Ne.symm hzb]) (by simp)]
          cases v₁ <;> cases a₁ <;> cases b₁ <;> simp [ket]; ring
        rw [hcol]
        have hzero' : ∑ x₂ : Bool, ∑ x₃ : Bool, ∑ y₂ : Bool, ∑ y₃ : Bool, ∑ z₂ : Bool, ∑ z₃ : Bool,
            (stdPauliMeas qV).effect v (v₂, v₃) (x₂, x₃) *
            (stdPauliMeas qA).effect a (a₂, a₃) (y₂, y₃) *
            (stdPauliMeas qB).effect b (b₂, b₃) (z₂, z₃) *
            (ghzState.ofLp ((x₂, y₂), z₂) * ghzState.ofLp ((x₃, y₃), z₃)) = 0 := by
          simpa only [twoGHZState_ofLp, prodState_apply, twoGHZRegroupEquiv_apply]
            using hzero
        rw [hzero', mul_zero]
      · simp
    have hrej_eq : 1 - ∑ p, ∑ a, ∑ b, (if game3EMB_d.accepts (qV, qA, qB) p a b = true then
          S.prob (true, qV) (true, qA) (true, qB) p a b else 0) =
        ‖(WithLp.toLp 2 (R *ᵥ ψ_act0.ofLp) : EuclideanSpace ℂ _)‖ ^ 2 := by
      have hsub : 1 - ∑ p, ∑ a, ∑ b, (if game3EMB_d.accepts (qV, qA, qB) p a b = true then
            S.prob (true, qV) (true, qA) (true, qB) p a b else 0) =
          ∑ v, ∑ a, ∑ b, if pauliTestAccepts qV qA qB v a b = false then
            S.prob (true, qV) (true, qA) (true, qB) (false, v) a b else 0 := by
        rw [← S.sum_prob (true, qV) (true, qA) (true, qB)]
        simp_rw [Fintype.sum_prod_type (f := fun p : PVAnswer => _), Fintype.sum_bool,
          game3EMB_d_accepts, Bool.true_or, ite_true, Bool.false_or]
        rw [add_sub_add_left_eq_sub]
        simp_rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => by cases pauliTestAccepts qV qA qB v a b <;> simp
      rw [hsub]
      have hnorm_R : ‖(WithLp.toLp 2 (R *ᵥ ψ_act0.ofLp) : EuclideanSpace ℂ _)‖ ^ 2 =
          (star ψ_act0.ofLp ⬝ᵥ (R *ᵥ ψ_act0.ofLp)).re := by
        have h := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq
          (WithLp.toLp 2 (R *ᵥ ψ_act0.ofLp) : EuclideanSpace ℂ _))
        simp only [← Complex.ofReal_pow, Complex.ofReal_re] at h
        rw [← h, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hR_proj.1.eq, hR_proj.2]
      rw [hnorm_R]
      have hterm_prob : ∀ v a b,
          (star ψ_act0.ofLp ⬝ᵥ
            (tripleKron (pureState (ket false) ⊗ₖ (stdPauliMeas qV).effect v)
              (M23 qA a) (M23 qB b) *ᵥ ψ_act0.ofLp)).re =
            S.prob (true, qV) (true, qA) (true, qB) (false, v) a b := by
        intro v a b
        rw [S.prob_eq]
        congr 1
        dsimp only [ψ_act0]
        rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
          conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
        have hP0_H : (tripleOp1 (ι₂ := HonestRegAB d) (ι₃ := HonestRegAB d) P0V)ᴴ =
            tripleOp1 P0V :=
          ((((posSemidef_pureState _).kronecker Matrix.PosSemidef.one).kronecker
            Matrix.PosSemidef.one).kronecker Matrix.PosSemidef.one).isHermitian.eq
        have hP0_abs : tripleOp1 P0V *
            (tripleKron (pureState (ket false) ⊗ₖ (stdPauliMeas qV).effect v)
              (M23 qA a) (M23 qB b) * tripleOp1 P0V) =
            tripleKron (pureState (ket false) ⊗ₖ (stdPauliMeas qV).effect v)
              (M23 qA a) (M23 qB b) := by
          have h00 := pureState_mul_self_of_norm_eq_one (ket false) (norm_ket false)
          rw [tripleOp1_eq_tripleKron, tripleKron_mul_tripleKron, tripleKron_mul_tripleKron]
          simp only [P0V, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, h00]
        rw [hP0_H, ← Matrix.mul_assoc (tripleKron _ _ _), ← Matrix.mul_assoc (tripleOp1 P0V),
          hP0_abs]
        have hconj : U_totᴴ *
            (tripleKron (pureState (ket false) ⊗ₖ (stdPauliMeas qV).effect v)
              (M23 qA a) (M23 qB b) * U_tot) =
            tripleKron ((S.meas₁ (true, qV)).effect (false, v))
              ((S.meas₂ (true, qA)).effect a) ((S.meas₃ (true, qB)).effect b) := by
          rw [← Matrix.mul_assoc]
          dsimp only [U_tot, M23, S, honestEmbStrategy, honestMeasPV1, honestMeasAB1,
            povmConjUnitary, povmKronRight, povmKronLeft]
          rw [conjTranspose_tripleKron, tripleKron_mul_tripleKron, tripleKron_mul_tripleKron]
          simp only [ite_true]
        rw [hconj]; rfl
      dsimp only [R]
      simp only [sum_mulVec, dotProduct_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by split_ifs <;> [exact (hterm_prob v a b).symm; simp]
    have hR_le : ‖(WithLp.toLp 2 (R *ᵥ ψ_act0.ofLp) : EuclideanSpace ℂ _)‖ ^ 2 ≤
        ‖ψ_act0 - ψ_id0‖ ^ 2 := by
      classical
      have heq : R *ᵥ ψ_act0.ofLp = R *ᵥ (ψ_act0 - ψ_id0).ofLp := by
        rw [WithLp.ofLp_sub, mulVec_sub, hR_id0, sub_zero]
      rw [heq]; let w := ψ_act0 - ψ_id0
      have hdecomp : ‖(WithLp.toLp 2 (R *ᵥ w.ofLp) : EuclideanSpace ℂ _)‖ ^ 2 +
          ‖(WithLp.toLp 2 ((1 - R) *ᵥ w.ofLp) : EuclideanSpace ℂ _)‖ ^ 2 = ‖w‖ ^ 2 := by
        have hre : ∀ u : EuclideanSpace ℂ ((HonestRegV × HonestRegAB d) × HonestRegAB d),
            ‖u‖ ^ 2 = (star u.ofLp ⬝ᵥ u.ofLp).re := fun u => by
          have h := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq u)
          simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using h.symm
        rw [hre, hre, hre, ← Complex.add_re]; congr 1
        have hs1 : star (R *ᵥ w.ofLp) ⬝ᵥ (R *ᵥ w.ofLp) = star w.ofLp ⬝ᵥ (R *ᵥ w.ofLp) := by
          rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hR_proj.1.eq, hR_proj.2]
        have hs2 : star ((1 - R) *ᵥ w.ofLp) ⬝ᵥ ((1 - R) *ᵥ w.ofLp) =
            star w.ofLp ⬝ᵥ ((1 - R) *ᵥ w.ofLp) := by
          have hid : (1 - R)ᴴ * (1 - R) = 1 - R := by
            rw [conjTranspose_sub, conjTranspose_one, hR_proj.1.eq, Matrix.sub_mul, Matrix.mul_sub,
              Matrix.mul_sub, hR_proj.2]; simp only [Matrix.one_mul, Matrix.mul_one]; abel
          rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hid]
        rw [hs1, hs2, ← dotProduct_add, ← add_mulVec, add_sub_cancel, one_mulVec]
      nlinarith [sq_nonneg ‖(WithLp.toLp 2 ((1 - R) *ᵥ w.ofLp) : EuclideanSpace ℂ _)‖]
    rw [game3EMB_d_query]
    linarith [hrej_eq, hR_le, hdiff_sq]
  rw [ThreePlayerGame.winProb_eq_sum]
  have h1 := game3EMB_d.seed.tsum_coe
  rw [tsum_fintype] at h1
  have hsum1 : ∑ r : MSQuestion × MSQuestion × MSQuestion, (game3EMB_d.seed r).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun r _ => game3EMB_d.seed.apply_ne_top r), h1, ENNReal.toReal_one]
  calc 1 - 1 / (2 * (d : ℝ))
      = ∑ r : MSQuestion × MSQuestion × MSQuestion,
          (game3EMB_d.seed r).toReal * (1 - 1 / (2 * (d : ℝ))) := by
        rw [← Finset.sum_mul, hsum1, one_mul]
    _ ≤ ∑ r : MSQuestion × MSQuestion × MSQuestion,
          (game3EMB_d.seed r).toReal * ∑ p, ∑ a, ∑ b, (if game3EMB_d.accepts r p a b = true then
            S.prob (game3EMB_d.query r).1 (game3EMB_d.query r).2.1 (game3EMB_d.query r).2.2 p a b
          else 0) :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hquery_ge r) ENNReal.toReal_nonneg

/-- Lemma 6 (`lem:completeness`): for every integer `d ≥ 1`, there exists a finite-dimensional
strategy for `G_{3EMB}` in which `P_V` has 3 qubits (`dim = 2^3`) and `P_A, P_B` each have `d + 3`
qubits (`dim = 2^(d + 3)`), accepted with probability `1` in parts `(a)`, `(b)`, and `(c)` and
with probability at least `1 - 1 / (2 * d)` in part `(d)` (hence at least `1 - 1 / (8 * d)`
overall). -/
theorem lem_completeness (d : ℕ) (hd : 1 ≤ d) :
    ∃ (ιV ιA ιB : Type) (_ : Fintype ιV) (_ : DecidableEq ιV)
      (_ : Fintype ιA) (_ : DecidableEq ιA) (_ : Fintype ιB) (_ : DecidableEq ιB)
      (S : ThreePlayerStrategy EmbQuestion EmbQuestion EmbQuestion PVAnswer PABAnswer PABAnswer
        ιV ιA ιB),
      Fintype.card ιV = 2 ^ 3 ∧
      Fintype.card ιA = 2 ^ (d + 3) ∧
      Fintype.card ιB = 2 ^ (d + 3) ∧
      game3EMB_a.winProb S = 1 ∧
      game3EMB_b.winProb S = 1 ∧
      game3EMB_c.winProb S = 1 ∧
      1 - 1 / (2 * (d : ℝ)) ≤ game3EMB_d.winProb S ∧
      1 - 1 / (8 * (d : ℝ)) ≤ game3EMB.winProb S := by
  refine ⟨HonestRegV, HonestRegAB d, HonestRegAB d, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, honestEmbStrategy d hd, card_honestRegV,
    card_honestRegAB d, card_honestRegAB d, honestEmbStrategy_winProb_a hd,
    honestEmbStrategy_winProb_b hd, honestEmbStrategy_winProb_c hd,
    honestEmbStrategy_winProb_d hd, ?_⟩
  rw [game3EMB_winProb_eq_avg, honestEmbStrategy_winProb_a hd, honestEmbStrategy_winProb_b hd,
    honestEmbStrategy_winProb_c hd]
  have hd_ge := honestEmbStrategy_winProb_d hd
  have hdiv : (1 + 1 + 1 + (1 - 1 / (2 * (d : ℝ)))) / 4 = 1 - 1 / (8 * (d : ℝ)) := by ring
  linarith

end Papers.arxiv_1802_04926

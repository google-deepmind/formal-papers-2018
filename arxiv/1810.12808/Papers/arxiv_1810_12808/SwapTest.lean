module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João F. Doriguello, Ashley Montanaro,
   "Quantum sketching protocols for Hamming distance and beyond", arXiv:1810.12808,
   https://arxiv.org/abs/1810.12808, DOI: https://doi.org/10.1103/PhysRevA.99.062331. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Papers.arxiv_1810_12808.Defs

import CslibFrontier.Foundations.Quantum.POVM.Postprocessing
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.JohnsonLindenstrauss
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

/-!
# Swap Test, Yao's Estimation Lemma (Lemma 1), and Johnson–Lindenstrauss Compression (Lemmas 3–4)

Formalization of:
- Parallel composition of `QuantumSMPProtocol`s (`QuantumSMPProtocol.prod`,
  `QuantumSMPProtocol.finPi`).
- Definition 1 (`hammingState`, `|h_x⟩ = (1 / √N) ∑_i |i⟩|x_i⟩`).
- The genuine swap-test POVM (`swapTestPOVM`) with failure probability `(1 - |⟨φ|ψ⟩|²) / 2`.
- Lemma 1 (`\label{lem:lem1}`, Yao 2003): estimating `|⟨φ|ψ⟩|` and `d(x, y)` up to additive
  accuracy `N * ε` with failure probability `≤ δ` using `O(log(1/δ) / ε⁴)` copies.
- Lemma 3 (`\label{lem:jl}`, Johnson–Lindenstrauss, reusing
  `Cslib.Probability.exists_linearMap_forall_norm_sq_mem_Icc`) and Lemma 4
  (`lemma4_jl_inner_product`): inner-product distortion `≤ 4 * ε` after normalizing JL-projected
  unit vectors, plus the perturbed swap-test bound (`perturbed_swapTest_tail`) and quantum equality
  fingerprinting (`exists_equality_fingerprint_smp`).
-/

public section

namespace Papers.arxiv_1810_12808

open Cslib.Quantum Cslib.Probability.PMF Matrix Finset
open scoped Kronecker ComplexOrder unitInterval

/-! ### Parallel composition of `QuantumSMPProtocol`s -/

/-- Equivalence splitting a `(q₁ + q₂)`-qubit register into a `q₁`-qubit and a `q₂`-qubit
register. -/
def qubitRegAddEquiv (q₁ q₂ : ℕ) : QubitReg (q₁ + q₂) ≃ QubitReg q₁ × QubitReg q₂ where
  toFun b := (fun i ↦ b (Fin.castAdd q₂ i), fun j ↦ b (Fin.natAdd q₁ j))
  invFun p k := if h : k.val < q₁ then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val - q₁, by omega⟩
  left_inv b := by
    ext k
    dsimp only
    split_ifs with h
    · congr 1
    · congr 1; ext; dsimp only [Fin.natAdd]; omega
  right_inv p := by
    ext i
    · simp
    · have h : ¬ (q₁ + i.val < q₁) := by omega
      simp [Fin.natAdd, h]

/-- Reindexing a density matrix along an equivalence preserves `IsDensityMatrix`. -/
theorem isDensityMatrix_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (ρ.submatrix e.symm e.symm) := by
  refine ⟨hρ.posSemidef.submatrix e.symm, ?_⟩
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  rw [Equiv.sum_comp e.symm (fun i ↦ ρ i i)]
  exact hρ.trace_eq_one

/-- The trace of a product of two positive semidefinite matrices has zero imaginary part. -/
private theorem trace_mul_im_eq_zero {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B).trace.im = 0 := by
  classical
  open scoped MatrixOrder in
  obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have hAL : A = Lᴴ * L := by rwa [star_eq_conjTranspose] at hL
  have hcyc : (A * B).trace = (L * B * Lᴴ).trace := by
    rw [hAL, Matrix.mul_assoc, Matrix.trace_mul_comm Lᴴ (L * B), Matrix.mul_assoc]
  rw [hcyc]
  exact (Complex.nonneg_iff.mp (hB.mul_mul_conjTranspose_same L).trace_nonneg).2.symm

/-- Outcome probabilities of a Kronecker product POVM factorize on product density matrices. -/
theorem POVM.densityProb_kronecker {Ω₁ Ω₂ ι₁ ι₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (M₁ : POVM Ω₁ ι₁) (M₂ : POVM Ω₂ ι₂) (ρ₁ : Matrix ι₁ ι₁ ℂ) (ρ₂ : Matrix ι₂ ι₂ ℂ)
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef) (ω₁ : Ω₁) (ω₂ : Ω₂) :
    (M₁.kronecker M₂).densityProb (ρ₁ ⊗ₖ ρ₂) (ω₁, ω₂) =
      M₁.densityProb ρ₁ ω₁ * M₂.densityProb ρ₂ ω₂ := by
  have him₁ : (M₁.effect ω₁ * ρ₁).trace.im = 0 := trace_mul_im_eq_zero (M₁.posSemidef ω₁) hρ₁
  have him₂ : (M₂.effect ω₂ * ρ₂).trace.im = 0 := trace_mul_im_eq_zero (M₂.posSemidef ω₂) hρ₂
  change (((M₁.effect ω₁ ⊗ₖ M₂.effect ω₂) * (ρ₁ ⊗ₖ ρ₂)).trace).re =
    (M₁.effect ω₁ * ρ₁).trace.re * (M₂.effect ω₂ * ρ₂).trace.re
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Complex.mul_re, him₁, him₂,
    mul_zero, sub_zero]

/-- Outcome probabilities are invariant under simultaneous reindexing of POVM and density
matrix. -/
theorem POVM.densityProb_reindex {Ω ι κ : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : POVM Ω ι) (e : ι ≃ κ) (ρ : Matrix ι ι ℂ) (ω : Ω) :
    (M.reindex e).densityProb (ρ.submatrix e.symm e.symm) ω = M.densityProb ρ ω := by
  simp only [POVM.densityProb, POVM.reindex]
  refine congrArg Complex.re ?_
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.submatrix_apply]
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← e.symm.sum_comp]

/-- Trivial 0-qubit SMP protocol outputting a constant value `z₀`. -/
noncomputable def QuantumSMPProtocol.const {X Y Z : Type*} (z₀ : Z) :
    QuantumSMPProtocol X Y Z where
  qubitsA := 0
  qubitsB := 0
  Outcome := Unit
  stateA _ := (1 : Matrix (QubitReg 0) (QubitReg 0) ℂ)
  isDensityA _ := ⟨Matrix.PosSemidef.one, by simp [Matrix.trace_one]⟩
  stateB _ := (1 : Matrix (QubitReg 0) (QubitReg 0) ℂ)
  isDensityB _ := ⟨Matrix.PosSemidef.one, by simp [Matrix.trace_one]⟩
  referee := POVM.const ()
  decode _ := z₀

/-- Output distribution of `QuantumSMPProtocol.const z₀` is `PMF.pure z₀`. -/
theorem QuantumSMPProtocol.outputDist_const {X Y Z : Type*} (z₀ : Z) (x : X) (y : Y) :
    (QuantumSMPProtocol.const (X := X) (Y := Y) z₀).outputDist x y = PMF.pure z₀ := by
  rw [QuantumSMPProtocol.outputDist_eq_map_measureDensity]
  unfold QuantumSMPProtocol.const
  dsimp only
  have hmeas : ((POVM.const ()).measureDensity
      ((1 : Matrix (QubitReg 0) (QubitReg 0) ℂ) ⊗ₖ (1 : Matrix (QubitReg 0) (QubitReg 0) ℂ))
      (isDensityMatrix_kronecker ⟨Matrix.PosSemidef.one, by simp [Matrix.trace_one]⟩
        ⟨Matrix.PosSemidef.one, by simp [Matrix.trace_one]⟩)) = PMF.pure () := by
    ext u
    cases u
    rw [POVM.measureDensity_apply, PMF.pure_apply_self]
    simp [POVM.densityProb, POVM.const, Matrix.trace_one]
  rw [hmeas, PMF.pure_map]

/-- Independent parallel composition of two quantum SMP protocols. -/
noncomputable def QuantumSMPProtocol.prod {X Y Z₁ Z₂ : Type*}
    (P₁ : QuantumSMPProtocol X Y Z₁) (P₂ : QuantumSMPProtocol X Y Z₂) :
    QuantumSMPProtocol X Y (Z₁ × Z₂) :=
  let eA := qubitRegAddEquiv P₁.qubitsA P₂.qubitsA
  let eB := qubitRegAddEquiv P₁.qubitsB P₂.qubitsB
  let eSwap : ((QubitReg P₁.qubitsA × QubitReg P₁.qubitsB) ×
      (QubitReg P₂.qubitsA × QubitReg P₂.qubitsB)) ≃
      (QubitReg (P₁.qubitsA + P₂.qubitsA) × QubitReg (P₁.qubitsB + P₂.qubitsB)) :=
    { toFun := fun p ↦ (eA.symm (p.1.1, p.2.1), eB.symm (p.1.2, p.2.2))
      invFun := fun q ↦ (((eA q.1).1, (eB q.2).1), ((eA q.1).2, (eB q.2).2))
      left_inv := fun ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ ↦ by simp
      right_inv := fun ⟨a, b⟩ ↦ by simp }
  { qubitsA := P₁.qubitsA + P₂.qubitsA
    qubitsB := P₁.qubitsB + P₂.qubitsB
    Outcome := P₁.Outcome × P₂.Outcome
    stateA := fun x ↦ (P₁.stateA x ⊗ₖ P₂.stateA x).submatrix eA eA
    isDensityA := fun x ↦ isDensityMatrix_submatrix eA.symm
      (isDensityMatrix_kronecker (P₁.isDensityA x) (P₂.isDensityA x))
    stateB := fun y ↦ (P₁.stateB y ⊗ₖ P₂.stateB y).submatrix eB eB
    isDensityB := fun y ↦ isDensityMatrix_submatrix eB.symm
      (isDensityMatrix_kronecker (P₁.isDensityB y) (P₂.isDensityB y))
    referee := (P₁.referee.kronecker P₂.referee).reindex eSwap
    decode := fun ω ↦ (P₁.decode ω.1, P₂.decode ω.2) }

/-- Output distribution of `P₁.prod P₂` is the independent product of the output distributions
of `P₁` and `P₂`. -/
theorem QuantumSMPProtocol.outputDist_prod {X Y Z₁ Z₂ : Type*}
    (P₁ : QuantumSMPProtocol X Y Z₁) (P₂ : QuantumSMPProtocol X Y Z₂) (x : X) (y : Y) :
    (P₁.prod P₂).outputDist x y =
      (P₁.outputDist x y).bind fun z₁ ↦ (P₂.outputDist x y).map fun z₂ ↦ (z₁, z₂) := by
  let eA := qubitRegAddEquiv P₁.qubitsA P₂.qubitsA
  let eB := qubitRegAddEquiv P₁.qubitsB P₂.qubitsB
  let eSwap : ((QubitReg P₁.qubitsA × QubitReg P₁.qubitsB) ×
      (QubitReg P₂.qubitsA × QubitReg P₂.qubitsB)) ≃
      (QubitReg (P₁.qubitsA + P₂.qubitsA) × QubitReg (P₁.qubitsB + P₂.qubitsB)) :=
    { toFun := fun p ↦ (eA.symm (p.1.1, p.2.1), eB.symm (p.1.2, p.2.2))
      invFun := fun q ↦ (((eA q.1).1, (eB q.2).1), ((eA q.1).2, (eB q.2).2))
      left_inv := fun ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ ↦ by simp
      right_inv := fun ⟨a, b⟩ ↦ by simp }
  let μ₁ := P₁.referee.measureDensity (P₁.stateA x ⊗ₖ P₁.stateB y)
    (isDensityMatrix_kronecker (P₁.isDensityA x) (P₁.isDensityB y))
  let μ₂ := P₂.referee.measureDensity (P₂.stateA x ⊗ₖ P₂.stateB y)
    (isDensityMatrix_kronecker (P₂.isDensityA x) (P₂.isDensityB y))
  have hstate :
      ((P₁.stateA x ⊗ₖ P₂.stateA x).submatrix eA eA ⊗ₖ
        (P₁.stateB y ⊗ₖ P₂.stateB y).submatrix eB eB) =
      ((P₁.stateA x ⊗ₖ P₁.stateB y) ⊗ₖ (P₂.stateA x ⊗ₖ P₂.stateB y)).submatrix
        eSwap.symm eSwap.symm := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [kroneckerMap_apply, Matrix.submatrix_apply, eSwap, Equiv.coe_fn_symm_mk]
    ring
  rw [QuantumSMPProtocol.outputDist_eq_map_measureDensity,
    QuantumSMPProtocol.outputDist_eq_map_measureDensity,
    QuantumSMPProtocol.outputDist_eq_map_measureDensity]
  unfold QuantumSMPProtocol.prod
  dsimp only
  have hmeas :
      (((P₁.referee.kronecker P₂.referee).reindex eSwap).measureDensity
        ((P₁.stateA x ⊗ₖ P₂.stateA x).submatrix eA eA ⊗ₖ
          (P₁.stateB y ⊗ₖ P₂.stateB y).submatrix eB eB)
        (isDensityMatrix_kronecker
          (isDensityMatrix_submatrix eA.symm
            (isDensityMatrix_kronecker (P₁.isDensityA x) (P₂.isDensityA x)))
          (isDensityMatrix_submatrix eB.symm
            (isDensityMatrix_kronecker (P₁.isDensityB y) (P₂.isDensityB y))))) =
      μ₁.bind fun ω₁ ↦ μ₂.map fun ω₂ ↦ (ω₁, ω₂) := by
    ext ⟨ω₁, ω₂⟩
    rw [POVM.measureDensity_apply, bind_map_prodMk_apply]
    have hprob : ((P₁.referee.kronecker P₂.referee).reindex eSwap).densityProb
        ((P₁.stateA x ⊗ₖ P₂.stateA x).submatrix eA eA ⊗ₖ
          (P₁.stateB y ⊗ₖ P₂.stateB y).submatrix eB eB) (ω₁, ω₂) =
        P₁.referee.densityProb (P₁.stateA x ⊗ₖ P₁.stateB y) ω₁ *
          P₂.referee.densityProb (P₂.stateA x ⊗ₖ P₂.stateB y) ω₂ := by
      rw [hstate]
      have hre := POVM.densityProb_reindex (P₁.referee.kronecker P₂.referee) eSwap
        ((P₁.stateA x ⊗ₖ P₁.stateB y) ⊗ₖ (P₂.stateA x ⊗ₖ P₂.stateB y)) (ω₁, ω₂)
      rw [hre, POVM.densityProb_kronecker _ _ _ _
        (isDensityMatrix_kronecker (P₁.isDensityA x) (P₁.isDensityB y)).posSemidef
        (isDensityMatrix_kronecker (P₂.isDensityA x) (P₂.isDensityB y)).posSemidef]
    rw [hprob, ENNReal.ofReal_mul (P₁.referee.densityProb_nonneg
      (isDensityMatrix_kronecker (P₁.isDensityA x) (P₁.isDensityB y)).posSemidef ω₁)]
    simp only [μ₁, μ₂, POVM.measureDensity_apply]
  rw [hmeas]
  change (μ₁.bind fun ω₁ ↦ μ₂.map fun ω₂ ↦ (ω₁, ω₂)).map (fun ω ↦ (P₁.decode ω.1, P₂.decode ω.2)) =
    (μ₁.map P₁.decode).bind fun z₁ ↦ (μ₂.map P₂.decode).map fun z₂ ↦ (z₁, z₂)
  simp only [PMF.map_bind, PMF.map_comp, PMF.bind_map]
  rfl

/-- Independent parallel composition of a `Fin m`-indexed family of quantum SMP protocols. -/
noncomputable def QuantumSMPProtocol.finPi {X Y Z : Type*} :
    ∀ {m : ℕ}, (Fin m → QuantumSMPProtocol X Y Z) → QuantumSMPProtocol X Y (Fin m → Z)
  | 0, _ => QuantumSMPProtocol.const Fin.elim0
  | _ + 1, Ps =>
    ((Ps 0).prod (QuantumSMPProtocol.finPi fun i ↦ Ps i.succ)).map (fun p ↦ Fin.cons p.1 p.2)

/-- Alice's qubit cost of `finPi Ps` is the sum of Alice's qubit costs. -/
theorem QuantumSMPProtocol.qubitsA_finPi {X Y Z : Type*} :
    ∀ {m : ℕ} (Ps : Fin m → QuantumSMPProtocol X Y Z),
      (QuantumSMPProtocol.finPi Ps).qubitsA = ∑ i : Fin m, (Ps i).qubitsA
  | 0, _ => by simp [QuantumSMPProtocol.finPi, QuantumSMPProtocol.const]
  | _ + 1, Ps => by
    simp only [QuantumSMPProtocol.finPi, QuantumSMPProtocol.qubitsA_map, Fin.sum_univ_succ]
    change (Ps 0).qubitsA + (QuantumSMPProtocol.finPi fun i ↦ Ps i.succ).qubitsA = _
    rw [qubitsA_finPi]

/-- Bob's qubit cost of `finPi Ps` is the sum of Bob's qubit costs. -/
theorem QuantumSMPProtocol.qubitsB_finPi {X Y Z : Type*} :
    ∀ {m : ℕ} (Ps : Fin m → QuantumSMPProtocol X Y Z),
      (QuantumSMPProtocol.finPi Ps).qubitsB = ∑ i : Fin m, (Ps i).qubitsB
  | 0, _ => by simp [QuantumSMPProtocol.finPi, QuantumSMPProtocol.const]
  | _ + 1, Ps => by
    simp only [QuantumSMPProtocol.finPi, QuantumSMPProtocol.qubitsB_map, Fin.sum_univ_succ]
    change (Ps 0).qubitsB + (QuantumSMPProtocol.finPi fun i ↦ Ps i.succ).qubitsB = _
    rw [qubitsB_finPi]

/-- Total qubit cost of `finPi Ps` is the sum of the component total qubit costs. -/
theorem QuantumSMPProtocol.totalQubits_finPi {X Y Z : Type*} {m : ℕ}
    (Ps : Fin m → QuantumSMPProtocol X Y Z) :
    (QuantumSMPProtocol.finPi Ps).totalQubits = ∑ i : Fin m, (Ps i).totalQubits := by
  simp only [QuantumSMPProtocol.totalQubits_eq, qubitsA_finPi, qubitsB_finPi,
    Finset.sum_add_distrib]

/-- Output distribution of `finPi Ps` is the independent product `Cslib.Probability.PMF.pi` of
the component output distributions. -/
theorem QuantumSMPProtocol.outputDist_finPi {X Y Z : Type*} [Finite Z] :
    ∀ {m : ℕ} (Ps : Fin m → QuantumSMPProtocol X Y Z) (x : X) (y : Y),
      (QuantumSMPProtocol.finPi Ps).outputDist x y =
        Cslib.Probability.PMF.pi (fun i ↦ (Ps i).outputDist x y)
  | 0, Ps, x, y => by
    ext f
    have hf : f = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    subst hf
    simp [QuantumSMPProtocol.finPi, QuantumSMPProtocol.outputDist_const, pi_apply]
  | m + 1, Ps, x, y => by
    classical
    let _ := Fintype.ofFinite Z
    ext f
    rw [QuantumSMPProtocol.finPi, QuantumSMPProtocol.outputDist_map,
      QuantumSMPProtocol.outputDist_prod, QuantumSMPProtocol.outputDist_finPi]
    rw [PMF.map_apply]
    have hcons : ∀ p : Z × (Fin m → Z),
        (f = Fin.cons p.1 p.2) ↔ p = (f 0, fun i ↦ f i.succ) := by
      intro ⟨z, g⟩
      constructor
      · intro h
        ext
        · have := congrFun h 0; simpa using this.symm
        · rename_i i; have := congrFun h i.succ; simpa using this.symm
      · intro h
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        ext i; refine Fin.cases ?_ ?_ i <;> simp
    rw [tsum_eq_single (f 0, fun i ↦ f i.succ) (fun p hp ↦ by simp [hcons, hp])]
    have hf0 : f = Fin.cons (f 0) (fun i ↦ f i.succ) :=
      (hcons (f 0, fun i ↦ f i.succ)).mpr rfl
    dsimp only
    split_ifs
    simp only [bind_map_prodMk_apply, pi_apply, Fin.prod_univ_succ]

/-! ### Hilbert space embedding and Definition 1 (`|h_x⟩`) -/

/-- Isometric embedding of `EuclideanSpace ℂ ι` into `EuclideanSpace ℂ κ` induced by an
injection `e : ι ↪ κ`. -/
noncomputable def embedState {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (e : ι ↪ κ) (ψ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ κ :=
  ∑ i : ι, ψ.ofLp i • ket (e i)

/-- Entry formula for `embedState e ψ`. -/
theorem embedState_apply {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (e : ι ↪ κ) (ψ : EuclideanSpace ℂ ι) (k : κ) :
    (embedState e ψ).ofLp k =
      ∑ i : ι, if k = e i then ψ.ofLp i else 0 := by
  simp only [embedState, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero]

/-- `embedState e` preserves complex inner products. -/
theorem inner_embedState {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (e : ι ↪ κ) (ψ φ : EuclideanSpace ℂ ι) :
    inner ℂ (embedState e ψ) (embedState e φ) = inner ℂ ψ φ := by
  classical
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, embedState_apply]
  have h1 : ∀ k : κ,
      (∑ i : ι, if k = e i then φ.ofLp i else 0) *
        star (∑ j : ι, if k = e j then ψ.ofLp j else 0) =
      ∑ i : ι, if k = e i then φ.ofLp i * star (ψ.ofLp i) else 0 := by
    intro k
    by_cases hk : ∃ i, k = e i
    · obtain ⟨i₀, rfl⟩ := hk
      have huniq : ∀ i : ι, (e i₀ = e i) ↔ i = i₀ := fun i ↦ by
        rw [e.injective.eq_iff, eq_comm]
      simp_rw [huniq]
      simp
    · push Not at hk
      simp [hk]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (e i) (fun k _ hne ↦ by simp only [hne, ite_false]) (by simp)]
  simp only [ite_true]

/-- `embedState e` preserves Euclidean norms. -/
theorem norm_embedState {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (e : ι ↪ κ) (ψ : EuclideanSpace ℂ ι) :
    ‖embedState e ψ‖ = ‖ψ‖ := by
  have hsq : ‖embedState e ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [← @inner_self_eq_norm_sq ℂ _ _ _ _ (embedState e ψ), inner_embedState,
      @inner_self_eq_norm_sq ℂ]
  nlinarith [norm_nonneg (embedState e ψ), norm_nonneg ψ]

/-- Any finite index type `ι` embeds into `QubitReg q` whenever `Fintype.card ι ≤ 2 ^ q`. -/
theorem nonempty_embedding_qubitReg {ι : Type*} [Fintype ι] {q : ℕ}
    (hq : Fintype.card ι ≤ 2 ^ q) : Nonempty (ι ↪ QubitReg q) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa only [card_qubitReg] using hq

/-- **Definition 1 (`main.tex:158-164`)**: Given an `N`-bit string `x`, define the quantum state
`|h_x⟩ = (1 / √N) ∑_{i=1}^N |i⟩|x_i⟩` in `ℂ^{N × 2}`. -/
noncomputable def hammingState {N : ℕ} (x : Fin N → Bool) :
    EuclideanSpace ℂ (Fin N × Bool) :=
  (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • ∑ i : Fin N, ket (i, x i)

/-- Coordinate value of `hammingState x`. -/
theorem hammingState_apply {N : ℕ} (x : Fin N → Bool) (i : Fin N) (b : Bool) :
    (hammingState x).ofLp (i, b) = if b = x i then (((Real.sqrt N)⁻¹ : ℝ) : ℂ) else 0 := by
  simp only [hammingState, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
    Finset.sum_apply, ket_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
  simp only [true_and, mul_ite, mul_one, mul_zero]

/-- **Inner product identity (`main.tex:173`)**: for `N > 0` and `N`-bit strings `x, y`,
`⟨h_y | h_x⟩ = 1 - d(x, y) / N`. -/
theorem inner_hammingState {N : ℕ} (hN : 0 < N) (x y : Fin N → Bool) :
    inner ℂ (hammingState y) (hammingState x) = 1 - (hammingDist x y : ℂ) / (N : ℂ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    Fintype.sum_prod_type, hammingState_apply]
  have hpair (i : Fin N) :
      (∑ b : Bool, (if b = x i then (((Real.sqrt N)⁻¹ : ℝ) : ℂ) else 0) *
        star (if b = y i then (((Real.sqrt N)⁻¹ : ℝ) : ℂ) else 0)) =
      if x i = y i then ((N : ℂ)⁻¹) else 0 := by
    have hsq : ((Real.sqrt N : ℂ)⁻¹) * ((Real.sqrt N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hNpos.le,
        Complex.ofReal_inv, Complex.ofReal_natCast]
    by_cases hxy : x i = y i
    · rw [hxy]
      cases y i <;> simp [hsq]
    · cases hx : x i <;> cases hy : y i <;> simp_all
  simp_rw [hpair]
  have hcard : (Finset.univ.filter fun i : Fin N ↦ x i = y i).card + hammingDist x y = N := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun i ↦ x i = y i)
    simpa [hammingDist, Finset.card_univ] using this
  have hsum : (∑ i : Fin N, if x i = y i then (N : ℂ)⁻¹ else 0) =
      ((Finset.univ.filter fun i : Fin N ↦ x i = y i).card : ℂ) * (N : ℂ)⁻¹ := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  rw [hsum]
  have hcardC : ((Finset.univ.filter fun i : Fin N ↦ x i = y i).card : ℂ) =
      (N : ℂ) - (hammingDist x y : ℂ) := by
    have : ((Finset.univ.filter fun i : Fin N ↦ x i = y i).card : ℂ) + (hammingDist x y : ℂ) =
        (N : ℂ) := by exact_mod_cast hcard
    linear_combination this
  rw [hcardC]
  field_simp

/-- For `N > 0`, `|h_x⟩` is a unit vector. -/
theorem norm_hammingState {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) :
    ‖hammingState x‖ = 1 := by
  have hsq : ‖hammingState x‖ ^ 2 = 1 := by
    rw [← @inner_self_eq_norm_sq ℂ, inner_hammingState hN x x, hammingDist_self, Nat.cast_zero,
      zero_div, sub_zero, RCLike.one_re]
  nlinarith [norm_nonneg (hammingState x)]

/-- The modulus of `⟨h_y | h_x⟩` equals `1 - d(x, y) / N` (since `d(x, y) ≤ N`). -/
theorem norm_inner_hammingState {N : ℕ} (hN : 0 < N) (x y : Fin N → Bool) :
    ‖inner ℂ (hammingState y) (hammingState x)‖ = 1 - (hammingDist x y : ℝ) / (N : ℝ) := by
  rw [inner_hammingState hN x y]
  have hle : (hammingDist x y : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (hammingDist_le_card_fintype (x := x) (y := y)).trans_eq (Fintype.card_fin N)
  have hnonneg : 0 ≤ 1 - (hammingDist x y : ℝ) / (N : ℝ) := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [sub_nonneg, div_le_one hNpos]
    exact hle
  have hreal : (1 : ℂ) - (hammingDist x y : ℂ) / (N : ℂ) =
      ((1 - (hammingDist x y : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal, Complex.norm_real, Real.norm_of_nonneg hnonneg]

/-! ### Swap test POVM -/

/-- The unitary Hermitian SWAP operator on `ℂ^{ι × ι}` exchanging the two tensor factors. -/
def swapMatrix (ι : Type*) [DecidableEq ι] : Matrix (ι × ι) (ι × ι) ℂ :=
  fun p q ↦ if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- `swapMatrix ι` is Hermitian. -/
theorem swapMatrix_isHermitian (ι : Type*) [DecidableEq ι] :
    (swapMatrix ι).IsHermitian := by
  ext p q
  dsimp only [conjTranspose_apply, swapMatrix]
  split_ifs with h1 h2 h2
  · exact star_one ℂ
  · exfalso; exact h2 ⟨h1.2.symm, h1.1.symm⟩
  · exfalso; exact h1 ⟨h2.2.symm, h2.1.symm⟩
  · exact star_zero ℂ

/-- `swapMatrix ι` is an involution: `S * S = I`. -/
theorem swapMatrix_mul_self (ι : Type*) [Fintype ι] [DecidableEq ι] :
    swapMatrix ι * swapMatrix ι = 1 := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.mul_apply, swapMatrix, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single (j₁, i₁) (fun r _ hr ↦ by
    have : ¬ (i₁ = r.2 ∧ j₁ = r.1) := fun ⟨h1, h2⟩ ↦ hr (Prod.ext h2.symm h1.symm)
    simp [this]) (by simp)]
  simp only [and_self, ite_true, one_mul]
  by_cases h : i₁ = i₂ ∧ j₁ = j₂
  · simp [h.1, h.2]
  · have h' : ¬ (j₁ = j₂ ∧ i₁ = i₂) := fun ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩
    simp [h, h']

/-- **The swap-test POVM** on `ℂ^{ι × ι}`: outcomes `false` (accept / `0`, projector `(I + S)/2`)
and `true` (reject / `1`, projector `(I - S)/2`). -/
noncomputable def swapTestPOVM (ι : Type*) [Fintype ι] [DecidableEq ι] : POVM Bool (ι × ι) :=
  POVM.ofObservable (swapMatrix ι) (swapMatrix_isHermitian ι) (swapMatrix_mul_self ι)

/-- **Swap test outcome probability (`main.tex:177`)**: on any product of unit states
`|ψ⟩ ⊗ |φ⟩`, the swap test outputs `true` (`1`) with probability `(1 - |⟨φ | ψ⟩|²) / 2`. -/
theorem swapTestPOVM_prob_true {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ φ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    (swapTestPOVM ι).prob (prodState ψ φ) true = (1 - ‖inner ℂ φ ψ‖ ^ 2) / 2 := by
  have hofC : ((swapTestPOVM ι).prob (prodState ψ φ) true : ℂ) =
      (((1 - ‖inner ℂ φ ψ‖ ^ 2) / 2 : ℝ) : ℂ) := by
    rw [POVM.ofReal_prob]
    simp only [swapTestPOVM, POVM.ofObservable_effect, Bool.cond_true]
    have hnorm : star (prodState ψ φ).ofLp ⬝ᵥ (prodState ψ φ).ofLp = (1 : ℂ) := by
      have h1 := @inner_self_eq_norm_sq_to_K ℂ _ _ _ _ (prodState ψ φ)
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
      rw [h1, norm_prodState, hψ, hφ, mul_one]
      simp
    have hswapVec : swapMatrix ι *ᵥ (prodState ψ φ).ofLp = (prodState φ ψ).ofLp := by
      ext ⟨i, j⟩
      simp only [mulVec, dotProduct, swapMatrix, prodState_apply]
      rw [Finset.sum_eq_single (j, i) (fun r _ hr ↦ by
        have : ¬ (i = r.2 ∧ j = r.1) := fun ⟨h1, h2⟩ ↦ hr (Prod.ext h2.symm h1.symm)
        simp [this]) (by simp)]
      simp [mul_comm]
    have hswapDot : star (prodState ψ φ).ofLp ⬝ᵥ (swapMatrix ι *ᵥ (prodState ψ φ).ofLp) =
        ((‖inner ℂ φ ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [hswapVec]
      have hinner : star (prodState ψ φ).ofLp ⬝ᵥ (prodState φ ψ).ofLp =
          inner ℂ (prodState ψ φ) (prodState φ ψ) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rw [hinner, inner_prodState, ← inner_conj_symm ψ φ, RCLike.conj_mul]
      norm_cast
    have hexpand : star (prodState ψ φ).ofLp ⬝ᵥ
        (((2⁻¹ : ℂ) • (1 - swapMatrix ι)) *ᵥ (prodState ψ φ).ofLp) =
        (2⁻¹ : ℂ) * (star (prodState ψ φ).ofLp ⬝ᵥ (prodState ψ φ).ofLp -
          star (prodState ψ φ).ofLp ⬝ᵥ (swapMatrix ι *ᵥ (prodState ψ φ).ofLp)) := by
      rw [smul_mulVec, dotProduct_smul, sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
        smul_eq_mul]
    rw [hexpand, hnorm, hswapDot]
    push_cast
    ring
  exact Complex.ofReal_injective hofC

/-- The swap-test probability `(1 - |⟨φ|ψ⟩|²) / 2` lies in `[0, 1]`. -/
theorem swapTestProb_mem_unitInterval {ι : Type*} [Fintype ι]
    (ψ φ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    (1 - ‖inner ℂ φ ψ‖ ^ 2) / 2 ∈ I := by
  have hcs : ‖inner ℂ φ ψ‖ ≤ 1 := by
    have := @norm_inner_le_norm ℂ _ _ _ _ φ ψ
    rwa [hψ, hφ, mul_one] at this
  have hsq : ‖inner ℂ φ ψ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (inner ℂ φ ψ)]
  exact ⟨by linarith, by nlinarith [sq_nonneg ‖inner ℂ φ ψ‖]⟩

/-- Single-copy swap-test quantum SMP protocol for unit states `ψA x`, `ψB y` on `q` qubits. -/
noncomputable def singleSwapTestSMP {X Y : Type*} (q : ℕ)
    (ψA : X → EuclideanSpace ℂ (QubitReg q)) (hA : ∀ x, ‖ψA x‖ = 1)
    (ψB : Y → EuclideanSpace ℂ (QubitReg q)) (hB : ∀ y, ‖ψB y‖ = 1) :
    QuantumSMPProtocol X Y Bool :=
  QuantumSMPProtocol.ofPure q q Bool ψA hA ψB hB (swapTestPOVM (QubitReg q)) id

/-- The single-copy swap-test SMP protocol outputs `Bernoulli((1 - |⟨ψB y | ψA x⟩|²) / 2)`. -/
theorem outputDist_singleSwapTestSMP {X Y : Type*} (q : ℕ)
    (ψA : X → EuclideanSpace ℂ (QubitReg q)) (hA : ∀ x, ‖ψA x‖ = 1)
    (ψB : Y → EuclideanSpace ℂ (QubitReg q)) (hB : ∀ y, ‖ψB y‖ = 1) (x : X) (y : Y) :
    (singleSwapTestSMP q ψA hA ψB hB).outputDist x y =
      coin ⟨(1 - ‖inner ℂ (ψB y) (ψA x)‖ ^ 2) / 2,
        swapTestProb_mem_unitInterval (ψA x) (ψB y) (hA x) (hB y)⟩ := by
  unfold singleSwapTestSMP
  rw [QuantumSMPProtocol.outputDist_ofPure, PMF.map_id]
  ext b
  rw [POVM.measure_apply, coin_apply]
  have htrue := swapTestPOVM_prob_true (ψA x) (ψB y) (hA x) (hB y)
  have hsum := (swapTestPOVM (QubitReg q)).sum_prob (prodState (ψA x) (ψB y))
  rw [norm_prodState, hA x, hB y, mul_one, one_pow, Fintype.sum_bool] at hsum
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    congr 1
    linarith
  · simp only [ite_true]
    rw [htrue]

/-- `k`-copy independent swap-test SMP protocol communicating `2 * k * q` qubits total. -/
noncomputable def iteratedSwapTestSMP {X Y : Type*} (k q : ℕ)
    (ψA : X → EuclideanSpace ℂ (QubitReg q)) (hA : ∀ x, ‖ψA x‖ = 1)
    (ψB : Y → EuclideanSpace ℂ (QubitReg q)) (hB : ∀ y, ‖ψB y‖ = 1) :
    QuantumSMPProtocol X Y (Fin k → Bool) :=
  QuantumSMPProtocol.finPi (fun _ : Fin k ↦ singleSwapTestSMP q ψA hA ψB hB)

/-- Qubit cost of `iteratedSwapTestSMP k q`: `2 * k * q` total qubits (`k * q` per player). -/
theorem totalQubits_iteratedSwapTestSMP {X Y : Type*} (k q : ℕ)
    (ψA : X → EuclideanSpace ℂ (QubitReg q)) (hA : ∀ x, ‖ψA x‖ = 1)
    (ψB : Y → EuclideanSpace ℂ (QubitReg q)) (hB : ∀ y, ‖ψB y‖ = 1) :
    (iteratedSwapTestSMP k q ψA hA ψB hB).totalQubits = 2 * k * q := by
  unfold iteratedSwapTestSMP
  rw [QuantumSMPProtocol.totalQubits_finPi]
  simp only [singleSwapTestSMP, QuantumSMPProtocol.totalQubits_eq,
    QuantumSMPProtocol.qubitsA_ofPure, QuantumSMPProtocol.qubitsB_ofPure,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Output distribution of `iteratedSwapTestSMP k q` is `k` i.i.d. swap-test coins. -/
theorem outputDist_iteratedSwapTestSMP {X Y : Type*} (k q : ℕ)
    (ψA : X → EuclideanSpace ℂ (QubitReg q)) (hA : ∀ x, ‖ψA x‖ = 1)
    (ψB : Y → EuclideanSpace ℂ (QubitReg q)) (hB : ∀ y, ‖ψB y‖ = 1) (x : X) (y : Y) :
    (iteratedSwapTestSMP k q ψA hA ψB hB).outputDist x y =
      Cslib.Probability.PMF.pi (fun _ : Fin k ↦
        coin ⟨(1 - ‖inner ℂ (ψB y) (ψA x)‖ ^ 2) / 2,
          swapTestProb_mem_unitInterval (ψA x) (ψB y) (hA x) (hB y)⟩) := by
  unfold iteratedSwapTestSMP
  rw [QuantumSMPProtocol.outputDist_finPi]
  simp_rw [outputDist_singleSwapTestSMP]

/-! ### Lemma 1 (`\label{lem:lem1}`, Yao 2003) -/

/-- Yao's inner-product estimator `η̃ = √(1 - (2 / k) ∑_i X_i)` (`main.tex:183`). -/
noncomputable def etaHat {k : ℕ} (outcomes : Fin k → Bool) : ℝ :=
  Real.sqrt (1 - (2 / (k : ℝ)) * ∑ i : Fin k, if outcomes i then (1 : ℝ) else 0)

/-- Yao's Hamming distance estimator `d̃ = N * (1 - η̃)` (`main.tex:187`). -/
noncomputable def distHat (N : ℕ) {k : ℕ} (outcomes : Fin k → Bool) : ℝ :=
  (N : ℝ) * (1 - etaHat outcomes)

/-- Elementary square-root stability: if `a ≥ 0`, `ε ≥ 0`, and `|√b - a| ≥ ε`, then
`|b - a²| ≥ ε²`. -/
private theorem sq_le_abs_sub_sq_of_le_abs_sqrt_sub {a b ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (h : ε ≤ |Real.sqrt b - a|) : ε ^ 2 ≤ |b - a ^ 2| := by
  by_cases hb : b ≤ 0
  · have hsqrt : Real.sqrt b = 0 := Real.sqrt_eq_zero_of_nonpos hb
    rw [hsqrt, zero_sub, abs_neg, abs_of_nonneg ha] at h
    have hneg : b - a ^ 2 ≤ 0 := by nlinarith
    rw [abs_of_nonpos hneg]
    nlinarith
  · push Not at hb
    have hsb : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
    have hsum : ε ≤ Real.sqrt b + a := by
      have : |Real.sqrt b - a| ≤ Real.sqrt b + a := by
        rw [abs_le]
        constructor <;> linarith
      linarith
    have hprod : |b - a ^ 2| = |Real.sqrt b - a| * (Real.sqrt b + a) := by
      have hdiff : b - a ^ 2 = (Real.sqrt b - a) * (Real.sqrt b + a) := by
        have := Real.mul_self_sqrt hb.le
        nlinarith
      rw [hdiff, abs_mul, abs_of_nonneg (show 0 ≤ Real.sqrt b + a by linarith)]
    rw [hprod]
    nlinarith

/-- **Yao's inner-product tail bound (`main.tex:181`)**: for any `k ≥ 1`, `ε ≥ 0`, and unit
states `ψ, φ`, `k` independent swap tests satisfy
`Pr[|η̃ - |⟨φ | ψ⟩|| ≥ ε] ≤ 2 * exp(-k * ε⁴ / 32)`. -/
theorem yao_inner_tail {k : ℕ} (hk : 0 < k) {η ε : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hε : 0 ≤ ε) :
    let p : I := ⟨(1 - η ^ 2) / 2, by nlinarith, by nlinarith⟩
    ((Cslib.Probability.PMF.pi (fun _ : Fin k ↦ coin p)).toOuterMeasure
      {outcomes | ε ≤ |etaHat outcomes - η|}).toReal ≤
      2 * Real.exp (-(k : ℝ) * ε ^ 4 / 32) := by
  intro p
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hmean : (∑ _i : Fin k, ∑ b : Bool, (coin p b).toReal * (if b then (1 : ℝ) else 0)) =
      (k : ℝ) * (p : ℝ) := by
    simp [coin_apply_toReal]
  have hhoeff := pi_sum_abs_sub_mean_ge_card_mul (fun _ : Fin k ↦ coin p)
    (fun _ b ↦ if b then (1 : ℝ) else 0)
    (fun _ b _ ↦ by cases b <;> norm_num) (γ := ε ^ 2 / 2) (by positivity)
  rw [hmean, Fintype.card_fin] at hhoeff
  have hsub : {outcomes : Fin k → Bool | ε ≤ |etaHat outcomes - η|} ⊆
      {outcomes : Fin k → Bool | (k : ℝ) * (ε ^ 2 / 2) ≤
        |(∑ i : Fin k, if outcomes i then (1 : ℝ) else 0) - (k : ℝ) * (p : ℝ)|} := by
    intro outcomes ho
    simp only [Set.mem_ofPred_eq, etaHat] at ho ⊢
    have hsq := sq_le_abs_sub_sq_of_le_abs_sqrt_sub hη0 hε ho
    set S : ℝ := ∑ i : Fin k, if outcomes i then (1 : ℝ) else 0
    have hid : 1 - 2 / (k : ℝ) * S - η ^ 2 = -(2 / (k : ℝ)) * (S - (k : ℝ) * (p : ℝ)) := by
      dsimp only [p]
      field_simp
      ring
    rw [hid, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 / (k : ℝ))] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)
    have hcancel : (k : ℝ) / 2 * (2 / (k : ℝ) * |S - (k : ℝ) * (p : ℝ)|) =
        |S - (k : ℝ) * (p : ℝ)| := by
      field_simp
    rw [hcancel] at hmul
    linarith
  have hmono : ((Cslib.Probability.PMF.pi (fun _ : Fin k ↦ coin p)).toOuterMeasure
      {outcomes | ε ≤ |etaHat outcomes - η|}).toReal ≤
      2 * Real.exp (-2 * (k : ℝ) * (ε ^ 2 / 2) ^ 2) :=
    (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((Cslib.Probability.PMF.pi (fun _ : Fin k ↦ coin p)).toOuterMeasure.mono hsub)).trans hhoeff
  refine hmono.trans ?_
  have hexp_le : -2 * (k : ℝ) * (ε ^ 2 / 2) ^ 2 ≤ -(k : ℝ) * ε ^ 4 / 32 := by
    nlinarith [sq_nonneg (ε ^ 2)]
  gcongr

/-- **Yao's Hamming distance tail bound (`main.tex:185`)**: for `N ≥ 1`, `k ≥ 1`, `ε ≥ 0`,
and `N`-bit strings `x, y`, `k` independent swap tests on `|h_x⟩` and `|h_y⟩` satisfy
`Pr[|distHat N - d(x, y)| ≥ N * ε] ≤ 2 * exp(-k * ε⁴ / 32)`. -/
theorem yao_hamming_tail {N k : ℕ} (hN : 0 < N) (hk : 0 < k) {ε : ℝ} (hε : 0 ≤ ε)
    (x y : Fin N → Bool) :
    let p : I := ⟨(1 - ‖inner ℂ (hammingState y) (hammingState x)‖ ^ 2) / 2,
      swapTestProb_mem_unitInterval (hammingState x) (hammingState y)
        (norm_hammingState hN x) (norm_hammingState hN y)⟩
    ((Cslib.Probability.PMF.pi (fun _ : Fin k ↦ coin p)).toOuterMeasure
      {outcomes | (N : ℝ) * ε ≤ |distHat N outcomes - (hammingDist x y : ℝ)|}).toReal ≤
      2 * Real.exp (-(k : ℝ) * ε ^ 4 / 32) := by
  intro p
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hη0 : 0 ≤ ‖inner ℂ (hammingState y) (hammingState x)‖ := norm_nonneg _
  have hη1 : ‖inner ℂ (hammingState y) (hammingState x)‖ ≤ 1 := by
    have := @norm_inner_le_norm ℂ _ _ _ _ (hammingState y) (hammingState x)
    rwa [norm_hammingState hN x, norm_hammingState hN y, mul_one] at this
  have hinner := norm_inner_hammingState hN x y
  have hevent : {outcomes : Fin k → Bool |
      (N : ℝ) * ε ≤ |distHat N outcomes - (hammingDist x y : ℝ)|} =
      {outcomes : Fin k → Bool |
        ε ≤ |etaHat outcomes - ‖inner ℂ (hammingState y) (hammingState x)‖|} := by
    ext outcomes
    simp only [Set.mem_ofPred_eq, distHat, hinner]
    have hid : (N : ℝ) * (1 - etaHat outcomes) - (hammingDist x y : ℝ) =
        -(N : ℝ) * (etaHat outcomes - (1 - (hammingDist x y : ℝ) / (N : ℝ))) := by
      field_simp
      ring
    rw [hid, abs_mul, abs_neg, abs_of_pos hNpos]
    exact mul_le_mul_iff_right₀ hNpos
  rw [hevent]
  exact yao_inner_tail hk hη0 hη1 hε

/-- **Lemma 1 (`\label{lem:lem1}`, Yao 2003, `main.tex:166-188`)**: Given `N ≥ 1`, `ε > 0`,
and `δ ∈ (0, 1)`, there is a quantum SMP protocol sending
`k = max 1 ⌈32 * log(2 / δ) / ε⁴⌉₊` copies of `|h_x⟩` and `|h_y⟩` (each encoded in
`Nat.clog 2 (2 * N)` qubits) that estimates `d(x, y)` up to additive error `< N * ε`
with failure probability at most `δ`. -/
theorem lemma1_yao_hamming_estimation {N : ℕ} (hN : 0 < N) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    let k : ℕ := max 1 (Nat.ceil (32 * Real.log (2 / δ) / ε ^ 4))
    let q : ℕ := Nat.clog 2 (2 * N)
    ∃ P : QuantumSMPProtocol (Fin N → Bool) (Fin N → Bool) ℝ,
      P.qubitsA = k * q ∧ P.qubitsB = k * q ∧
      P.Solves (fun x y dHat ↦ |dHat - (hammingDist x y : ℝ)| < (N : ℝ) * ε) δ := by
  intro k q
  have hcard : Fintype.card (Fin N × Bool) ≤ 2 ^ q := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
    exact Nat.le_pow_clog (by norm_num) (2 * N)
  obtain ⟨e⟩ := nonempty_embedding_qubitReg hcard
  let ψ : (Fin N → Bool) → EuclideanSpace ℂ (QubitReg q) := fun x ↦ embedState e (hammingState x)
  have hψ (x : Fin N → Bool) : ‖ψ x‖ = 1 := by
    rw [norm_embedState, norm_hammingState hN x]
  let P : QuantumSMPProtocol (Fin N → Bool) (Fin N → Bool) ℝ :=
    (iteratedSwapTestSMP k q ψ hψ ψ hψ).map (distHat N)
  refine ⟨P, ?_, ?_, ?_⟩
  · simp [P, iteratedSwapTestSMP, QuantumSMPProtocol.qubitsA_finPi, singleSwapTestSMP]
  · simp [P, iteratedSwapTestSMP, QuantumSMPProtocol.qubitsB_finPi, singleSwapTestSMP]
  · rw [QuantumSMPProtocol.solves_iff]
    intro x y
    rw [QuantumSMPProtocol.failProb_eq]
    simp only [P, QuantumSMPProtocol.outputDist_map, outputDist_iteratedSwapTestSMP, not_lt]
    have hinner : inner ℂ (ψ y) (ψ x) = inner ℂ (hammingState y) (hammingState x) :=
      inner_embedState e (hammingState y) (hammingState x)
    let p : I := ⟨(1 - ‖inner ℂ (hammingState y) (hammingState x)‖ ^ 2) / 2,
      swapTestProb_mem_unitInterval (hammingState x) (hammingState y)
        (norm_hammingState hN x) (norm_hammingState hN y)⟩
    have hdist_eq : Cslib.Probability.PMF.pi (fun _ : Fin k ↦
        coin ⟨(1 - ‖inner ℂ (ψ y) (ψ x)‖ ^ 2) / 2,
          swapTestProb_mem_unitInterval (ψ x) (ψ y) (hψ x) (hψ y)⟩) =
        Cslib.Probability.PMF.pi (fun _ : Fin k ↦ coin p) := by
      congr 1; funext _; congr 1; exact Subtype.ext (by simp [p, hinner])
    rw [hdist_eq]
    have hmap : (((Cslib.Probability.PMF.pi (fun _ : Fin k ↦ coin p)).map
        (distHat N)).toOuterMeasure
        {dHat | (N : ℝ) * ε ≤ |dHat - (hammingDist x y : ℝ)|}).toReal =
        ((Cslib.Probability.PMF.pi (fun _ : Fin k ↦ coin p)).toOuterMeasure
          {outcomes | (N : ℝ) * ε ≤ |distHat N outcomes - (hammingDist x y : ℝ)|}).toReal := by
      congr 1
      exact PMF.toOuterMeasure_map_apply _ _ _
    rw [hmap]
    have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have htail := yao_hamming_tail hN hk_pos hε.le x y
    refine htail.trans ?_
    have hk_ge : 32 * Real.log (2 / δ) / ε ^ 4 ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have hexp : -(k : ℝ) * ε ^ 4 / 32 ≤ -Real.log (2 / δ) := by
      have hε4 : 0 < ε ^ 4 := by positivity
      have h1 := (div_le_iff₀ hε4).mp hk_ge
      linarith
    calc 2 * Real.exp (-(k : ℝ) * ε ^ 4 / 32)
        ≤ 2 * Real.exp (-Real.log (2 / δ)) := by gcongr
      _ = 2 * (Real.exp (Real.log (2 / δ)))⁻¹ := by rw [Real.exp_neg]
      _ = 2 * (2 / δ)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = δ := by field_simp

/-! ### Johnson–Lindenstrauss Lemmas (Lemmas 3 & 4) and Equality Fingerprinting -/

/-- **Lemma 3 (`\label{lem:jl}`, Johnson–Lindenstrauss lemma, `main.tex:321-327`)**:
Direct specialization of `Cslib.Probability.exists_linearMap_forall_norm_sq_mem_Icc`: for any
`0 < ε < 1 / 2`, any `k` vectors in `ℝ^n`, and `m ≥ 24 * log k / ε²`, there exists a linear
map `f : ℝ^n →ₗ[ℝ] ℝ^m` preserving all squared pairwise distances within `1 ± ε`. -/
theorem lemma3_johnson_lindenstrauss {n k m : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (p : Fin k → EuclideanSpace ℝ (Fin n)) (hm : 24 / ε ^ 2 * Real.log k ≤ (m : ℝ)) :
    ∃ f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m),
      ∀ i j : Fin k,
        (1 - ε) * ‖p i - p j‖ ^ 2 ≤ ‖f (p i) - f (p j)‖ ^ 2 ∧
        ‖f (p i) - f (p j)‖ ^ 2 ≤ (1 + ε) * ‖p i - p j‖ ^ 2 := by
  obtain ⟨f, hf⟩ := Cslib.Probability.exists_linearMap_forall_norm_sq_mem_Icc
    p hε0 (by linarith) hm
  exact ⟨f, fun i j ↦ hf i j⟩

/-- **Lemma 4 (`main.tex:331-364`)**: If `0 < ε < 1 / 2` and a linear map `f : ℝ^n →ₗ[ℝ] ℝ^m`
preserves squared distances among a set `U` of unit vectors together with `0` within `1 ± ε`,
then the normalized images `ũ = f u / ‖f u‖` satisfy `||⟨ũ, ṽ⟩| - |⟨u, v⟩|| ≤ 4 * ε` for
all `u, v ∈ U`. -/
theorem lemma4_jl_inner_product {ι κ : Type*} [Fintype ι] [Fintype κ] {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ)
    {u v : EuclideanSpace ℝ ι} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hfu_lo : 1 - ε ≤ ‖f u‖ ^ 2) (hfu_hi : ‖f u‖ ^ 2 ≤ 1 + ε)
    (hfv_lo : 1 - ε ≤ ‖f v‖ ^ 2) (hfv_hi : ‖f v‖ ^ 2 ≤ 1 + ε)
    (hdiff_lo : (1 - ε) * ‖u - v‖ ^ 2 ≤ ‖f u - f v‖ ^ 2)
    (hdiff_hi : ‖f u - f v‖ ^ 2 ≤ (1 + ε) * ‖u - v‖ ^ 2) :
    let uTilde : EuclideanSpace ℝ κ := ‖f u‖⁻¹ • f u
    let vTilde : EuclideanSpace ℝ κ := ‖f v‖⁻¹ • f v
    ‖uTilde‖ = 1 ∧ ‖vTilde‖ = 1 ∧
      |(|inner ℝ uTilde vTilde|) - (|inner ℝ u v|)| ≤ 4 * ε := by
  intro uTilde vTilde
  have ha_pos : 0 < ‖f u‖ := by nlinarith [norm_nonneg (f u)]
  have hb_pos : 0 < ‖f v‖ := by nlinarith [norm_nonneg (f v)]
  have huT : ‖uTilde‖ = 1 := by
    simp [uTilde, norm_smul, inv_mul_cancel₀ ha_pos.ne']
  have hvT : ‖vTilde‖ = 1 := by
    simp [vTilde, norm_smul, inv_mul_cancel₀ hb_pos.ne']
  refine ⟨huT, hvT, ?_⟩
  set a : ℝ := ‖f u‖
  set b : ℝ := ‖f v‖
  set D : ℝ := a * b
  set c : ℝ := inner ℝ u v
  set d : ℝ := inner ℝ (f u) (f v)
  set cT : ℝ := inner ℝ uTilde vTilde
  have hD_pos : 0 < D := mul_pos ha_pos hb_pos
  have hD_lo : 1 - ε ≤ D := by
    have hsq : (1 - ε) ^ 2 ≤ D ^ 2 := by
      have : D ^ 2 = a ^ 2 * b ^ 2 := by dsimp only [D]; ring
      rw [this]; nlinarith
    nlinarith
  have hD_hi : D ≤ 1 + ε := by
    have hsq : D ^ 2 ≤ (1 + ε) ^ 2 := by
      have : D ^ 2 = a ^ 2 * b ^ 2 := by dsimp only [D]; ring
      rw [this]; nlinarith
    nlinarith
  have hcT_eq : cT = d / D := by
    simp only [cT, uTilde, vTilde, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    dsimp only [a, b, d, D]
    field_simp
  have hc_abs : |c| ≤ 1 := by
    have := abs_real_inner_le_norm u v
    rwa [hu, hv, mul_one] at this
  have hcT_abs : |cT| ≤ 1 := by
    have := abs_real_inner_le_norm uTilde vTilde
    rwa [huT, hvT, mul_one] at this
  have hnorm_uv : ‖u - v‖ ^ 2 = 2 - 2 * c := by
    rw [norm_sub_sq_real, hu, hv, one_pow]
    ring
  have hnorm_fuv : ‖f u - f v‖ ^ 2 = a ^ 2 + b ^ 2 - 2 * d := by
    rw [norm_sub_sq_real]
    dsimp only [a, b, d]
    ring
  rw [hnorm_uv, hnorm_fuv] at hdiff_lo hdiff_hi
  -- Prove the stronger signed bound `|cT - c| ≤ 4 * ε`, then apply reverse triangle inequality.
  suffices hsigned : |cT - c| ≤ 4 * ε from
    (abs_abs_sub_abs_le_abs_sub cT c).trans hsigned
  rw [abs_le]
  have hDcT : D * cT = d := by rw [hcT_eq]; field_simp
  constructor
  · -- Lower bound: `c - cT ≤ 4 * ε`.
    by_cases hc_low : 1 + c ≤ 2 * ε
    · linarith [(abs_le.mp hcT_abs).1]
    · push Not at hc_low
      have hamgm : 2 * D ≤ a ^ 2 + b ^ 2 := by
        have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
        have : (a - b) ^ 2 = a ^ 2 + b ^ 2 - 2 * D := by dsimp only [D]; ring
        linarith
      have hd_ge : 2 * D - (1 + ε) * (2 - 2 * c) ≤ 2 * d := by linarith
      have hmul : D * (c - cT) ≤ (1 + ε - D) * (1 - c) := by
        have h1 : D * (c - cT) = D * c - d := by rw [mul_sub, hDcT]
        have h2 : (1 + ε - D) * (1 - c) - (D * c - d) =
            (2 * d - (2 * D - (1 + ε) * (2 - 2 * c))) / 2 := by ring
        linarith
      have h1 : 1 + ε - D ≤ 2 * ε := by linarith
      have h2 : 1 - c ≤ 2 * (1 - ε) := by linarith
      have h3 : 0 ≤ 1 - c := by linarith [(abs_le.mp hc_abs).2]
      have h4 : 0 ≤ 1 + ε - D := by linarith
      have hbound1 : (1 + ε - D) * (1 - c) ≤ (2 * ε) * (2 * (1 - ε)) :=
        mul_le_mul h1 h2 h3 (by linarith)
      have hbound2 : (2 * ε) * (2 * (1 - ε)) ≤ 4 * ε * D := by
        have : 4 * ε * D - (2 * ε) * (2 * (1 - ε)) = 4 * ε * (D - (1 - ε)) := by ring
        have hnn : 0 ≤ 4 * ε * (D - (1 - ε)) := mul_nonneg (by linarith) (by linarith)
        linarith
      have hle := le_of_mul_le_mul_left (show D * (c - cT) ≤ D * (4 * ε) by linarith) hD_pos
      linarith
  · -- Upper bound: `cT - c ≤ 4 * ε`.
    have hd_le : 2 * d ≤ a ^ 2 + b ^ 2 - (1 - ε) * (2 - 2 * c) := by linarith
    suffices hmul : D * (cT - c) ≤ D * (4 * ε) by
      exact le_of_mul_le_mul_left hmul hD_pos
    have h1 : 2 * (d - D * c) ≤ (a ^ 2 + b ^ 2 - 2 * (1 - ε)) + 2 * (1 - ε - D) * c := by
      linarith
    have hsub : D * (cT - c) = d - D * c := by rw [mul_sub, hDcT]
    by_cases hc0 : 0 ≤ c
    · have h2 : (1 - ε - D) * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hc0
      have h3 : a ^ 2 + b ^ 2 - 2 * (1 - ε) ≤ 4 * ε := by linarith
      have h4 : 4 * ε ≤ 8 * ε * D := by
        have : 8 * ε * D - 4 * ε = 4 * ε * (2 * D - 1) := by ring
        have hnn : 0 ≤ 4 * ε * (2 * D - 1) := mul_nonneg (by linarith) (by linarith)
        linarith
      linarith
    · have hc_ge : -1 ≤ c := (abs_le.mp hc_abs).1
      have h2 : (1 - ε - D) * c ≤ D - (1 - ε) := by
        have : D - (1 - ε) - (1 - ε - D) * c = (D - (1 - ε)) * (1 + c) := by ring
        have hnn : 0 ≤ (D - (1 - ε)) * (1 + c) := mul_nonneg (by linarith) (by linarith)
        linarith
      have hquad : a ^ 2 + b ^ 2 + 2 * (1 - 4 * ε) * D ≤ 4 * (1 - ε) := by
        by_cases h4 : 1 - 4 * ε ≤ 0
        · have hDterm : (1 - 4 * ε) * D ≤ (1 - 4 * ε) * (1 - ε) :=
            mul_le_mul_of_nonpos_left hD_lo h4
          have heps : 2 * (1 + ε) + 2 * (1 - 4 * ε) * (1 - ε) - 4 * (1 - ε) =
              8 * ε * (ε - 1 / 2) := by ring
          have hneg : 8 * ε * (ε - 1 / 2) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
          linarith
        · push Not at h4
          have hDterm : (1 - 4 * ε) * D ≤ (1 - 4 * ε) * (1 + ε) :=
            mul_le_mul_of_nonneg_left hD_hi h4.le
          have heps : 2 * (1 + ε) + 2 * (1 - 4 * ε) * (1 + ε) - 4 * (1 - ε) =
              -8 * ε ^ 2 := by ring
          have hneg : -8 * ε ^ 2 ≤ 0 := by nlinarith [sq_nonneg ε]
          linarith
      linarith

/-- Embedding a real Euclidean vector into `EuclideanSpace ℂ ι` preserves norms and inner
products. -/
noncomputable def realToComplexState {ι : Type*}
    (v : EuclideanSpace ℝ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun i ↦ ((v.ofLp i : ℝ) : ℂ))

/-- `realToComplexState` preserves inner products (as real scalars embedded in `ℂ`). -/
theorem inner_realToComplexState {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℝ ι) :
    inner ℂ (realToComplexState u) (realToComplexState v) = ((inner ℝ u v : ℝ) : ℂ) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, realToComplexState,
    Pi.star_apply, Complex.star_def, Complex.conj_ofReal, star_trivial,
    Complex.ofReal_sum, Complex.ofReal_mul]

/-- `realToComplexState` preserves Euclidean norms. -/
theorem norm_realToComplexState {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) : ‖realToComplexState v‖ = ‖v‖ := by
  have hsq : ‖realToComplexState v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← @inner_self_eq_norm_sq ℂ, inner_realToComplexState, ← @inner_self_eq_norm_sq ℝ]
    change (((inner ℝ v v : ℝ) : ℂ)).re = inner ℝ v v
    exact Complex.ofReal_re _
  nlinarith [norm_nonneg (realToComplexState v), norm_nonneg v]

/-- **Perturbed swap-test tail bound (`main.tex:368-374`)**: if `|η' - η| ≤ 4 * ε` (for example
from Lemma 4), then `k` independent swap tests on states with overlap `η'` estimate `η` within
`5 * ε` with failure probability at most `2 * exp(-k * ε⁴ / 32)`. -/
theorem perturbed_swapTest_tail {k : ℕ} (hk : 0 < k) {η η' ε : ℝ}
    (hη'0 : 0 ≤ η') (hη'1 : η' ≤ 1) (hε : 0 ≤ ε) (hpert : |η' - η| ≤ 4 * ε) :
    let p : I := ⟨(1 - η' ^ 2) / 2, by nlinarith, by nlinarith⟩
    ((Cslib.Probability.PMF.pi (fun _ : Fin k ↦ coin p)).toOuterMeasure
      {outcomes | 5 * ε ≤ |etaHat outcomes - η|}).toReal ≤
      2 * Real.exp (-(k : ℝ) * ε ^ 4 / 32) := by
  intro p
  have hsub : {outcomes : Fin k → Bool | 5 * ε ≤ |etaHat outcomes - η|} ⊆
      {outcomes : Fin k → Bool | ε ≤ |etaHat outcomes - η'|} := by
    intro outcomes ho
    simp only [Set.mem_ofPred_eq] at ho ⊢
    have htri : |etaHat outcomes - η| ≤ |etaHat outcomes - η'| + |η' - η| := by
      have := abs_add_le (etaHat outcomes - η') (η' - η)
      simpa [sub_add_sub_cancel] using this
    linarith
  exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    ((Cslib.Probability.PMF.pi (fun _ : Fin k ↦ coin p)).toOuterMeasure.mono hsub)).trans
    (yao_inner_tail hk hη'0 hη'1 hε)

/-- **Quantum fingerprinting protocol for equality** (used for the `d = 0` threshold of
Protocols 1 and 2): for any finite set `V` and any `δ > 0`, there is a quantum SMP protocol
deciding `u = v` with failure probability at most `δ` using
`2 * max 1 ⌈32 * log(2 / δ) / (1/4)⁴⌉₊ * Nat.clog 2 (max 1 ⌈24 * 256 * log(|V| + 1)⌉₊)`
qubits — i.e., `O(log(1/δ) * log(log |V|))` qubits. -/
theorem exists_equality_fingerprint_smp {V : Type*} [Fintype V] [DecidableEq V]
    {δ : ℝ} (hδ : 0 < δ) :
    let m : ℕ := max 1 (Nat.ceil (24 * 256 * Real.log ((Fintype.card V : ℝ) + 1)))
    let q : ℕ := Nat.clog 2 m
    let k : ℕ := max 1 (Nat.ceil (32 * 256 * Real.log (2 / δ)))
    ∃ P : QuantumSMPProtocol V V Bool,
      P.qubitsA = k * q ∧ P.qubitsB = k * q ∧
      P.Solves (fun u v b ↦ b = decide (u = v)) δ := by
  intro m q k
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let pts : Fin (Fintype.card V + 1) → EuclideanSpace ℝ V :=
    fun i ↦ if h : i.val < Fintype.card V then
      EuclideanSpace.single (eV.symm ⟨i.val, h⟩) (1 : ℝ)
    else 0
  have hm_ge : 24 / ((1 / 16 : ℝ) ^ 2) * Real.log ((Fintype.card V + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
    have hnorm : (24 : ℝ) / ((1 / 16 : ℝ) ^ 2) = 24 * 256 := by norm_num
    rw [hnorm, Nat.cast_add, Nat.cast_one]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  obtain ⟨f, hf⟩ := Cslib.Probability.exists_linearMap_forall_norm_sq_mem_Icc
    pts (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num : (1 / 16 : ℝ) ≤ 1) hm_ge
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hcard_q : Fintype.card (Fin m) ≤ 2 ^ q := by
    rw [Fintype.card_fin]
    exact Nat.le_pow_clog (by norm_num) m
  obtain ⟨emb⟩ := nonempty_embedding_qubitReg hcard_q
  let basisVec (v : V) : EuclideanSpace ℝ V := EuclideanSpace.single v (1 : ℝ)
  have hbasis_pts (v : V) : pts ⟨(eV v).val, by omega⟩ = basisVec v := by
    simp [pts, basisVec, (eV v).isLt]
  have hzero_pts : pts ⟨Fintype.card V, by omega⟩ = 0 := by
    simp [pts]
  let uNorm (v : V) : EuclideanSpace ℝ (Fin m) := ‖f (basisVec v)‖⁻¹ • f (basisVec v)
  have hunit (v : V) : ‖basisVec v‖ = 1 := by simp [basisVec, PiLp.norm_single]
  have hf_norm (v : V) :
      1 - (1 / 16 : ℝ) ≤ ‖f (basisVec v)‖ ^ 2 ∧ ‖f (basisVec v)‖ ^ 2 ≤ 1 + (1 / 16 : ℝ) := by
    have h := hf ⟨(eV v).val, by omega⟩ ⟨Fintype.card V, by omega⟩
    rw [hbasis_pts, hzero_pts, map_zero, sub_zero, sub_zero, hunit, one_pow, mul_one, mul_one] at h
    exact h
  have huNorm_unit (v : V) : ‖uNorm v‖ = 1 := by
    have hpos : 0 < ‖f (basisVec v)‖ := by nlinarith [(hf_norm v).1, norm_nonneg (f (basisVec v))]
    simp [uNorm, norm_smul, inv_mul_cancel₀ hpos.ne']
  let ψ (v : V) : EuclideanSpace ℂ (QubitReg q) := embedState emb (realToComplexState (uNorm v))
  have hψ (v : V) : ‖ψ v‖ = 1 := by
    rw [norm_embedState, norm_realToComplexState, huNorm_unit v]
  let P : QuantumSMPProtocol V V Bool :=
    (iteratedSwapTestSMP k q ψ hψ ψ hψ).map (fun outcomes ↦ decide ((1 / 2 : ℝ) < etaHat outcomes))
  refine ⟨P, ?_, ?_, ?_⟩
  · simp [P, iteratedSwapTestSMP, QuantumSMPProtocol.qubitsA_finPi, singleSwapTestSMP]
  · simp [P, iteratedSwapTestSMP, QuantumSMPProtocol.qubitsB_finPi, singleSwapTestSMP]
  · rw [QuantumSMPProtocol.solves_iff]
    intro u v
    rw [QuantumSMPProtocol.failProb_eq]
    simp only [P, QuantumSMPProtocol.outputDist_map, outputDist_iteratedSwapTestSMP]
    have hinnerC : ‖inner ℂ (ψ v) (ψ u)‖ = |inner ℝ (uNorm v) (uNorm u)| := by
      rw [inner_embedState, inner_realToComplexState, Complex.norm_real, Real.norm_eq_abs]
    have hjl : |(|inner ℝ (uNorm u) (uNorm v)|) - (|inner ℝ (basisVec u) (basisVec v)|)| ≤
        4 * (1 / 16 : ℝ) := by
      have hdiff := hf ⟨(eV u).val, by omega⟩ ⟨(eV v).val, by omega⟩
      rw [hbasis_pts, hbasis_pts] at hdiff
      exact (lemma4_jl_inner_product (by norm_num) (by norm_num) f (hunit u) (hunit v)
        (hf_norm u).1 (hf_norm u).2 (hf_norm v).1 (hf_norm v).2 hdiff.1 hdiff.2).2.2
    have hη_symm : |inner ℝ (uNorm v) (uNorm u)| = |inner ℝ (uNorm u) (uNorm v)| := by
      rw [real_inner_comm]
    let pCoin : I := ⟨(1 - ‖inner ℂ (ψ v) (ψ u)‖ ^ 2) / 2,
      swapTestProb_mem_unitInterval (ψ u) (ψ v) (hψ u) (hψ v)⟩
    let μ := Cslib.Probability.PMF.pi (fun _ : Fin k ↦ coin pCoin)
    have hmap : ((μ.map (fun outcomes ↦ decide ((1 / 2 : ℝ) < etaHat outcomes))).toOuterMeasure
        {b | ¬ (b = decide (u = v))}).toReal =
        (μ.toOuterMeasure
          {outcomes | decide ((1 / 2 : ℝ) < etaHat outcomes) ≠ decide (u = v)}).toReal := by
      congr 1
      exact PMF.toOuterMeasure_map_apply _ _ _
    rw [hmap]
    have hsub : {outcomes : Fin k → Bool |
        decide ((1 / 2 : ℝ) < etaHat outcomes) ≠ decide (u = v)} ⊆
        {outcomes : Fin k → Bool |
          (1 / 4 : ℝ) ≤ |etaHat outcomes - ‖inner ℂ (ψ v) (ψ u)‖|} := by
      intro outcomes ho
      simp only [Set.mem_ofPred_eq] at ho ⊢
      by_cases huv : u = v
      · subst huv
        have h1 : ‖inner ℂ (ψ u) (ψ u)‖ = 1 := by
          rw [hinnerC, real_inner_self_eq_norm_sq, huNorm_unit u, one_pow, abs_one]
        rw [h1]
        have hnot : ¬ ((1 / 2 : ℝ) < etaHat outcomes) := by simpa using ho
        push Not at hnot
        have : etaHat outcomes - 1 ≤ -(1 / 2 : ℝ) := by linarith
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have h0 : inner ℝ (basisVec u) (basisVec v) = 0 := by
          simp only [basisVec, EuclideanSpace.inner_single_left, EuclideanSpace.single,
            PiLp.ofLp_single, Pi.single_apply, huv, ite_false, mul_zero]
        rw [h0, abs_zero, sub_zero, abs_of_nonneg (abs_nonneg _)] at hjl
        have hsmall : ‖inner ℂ (ψ v) (ψ u)‖ ≤ 1 / 4 := by
          rw [hinnerC, hη_symm]; linarith
        have hlt : (1 / 2 : ℝ) < etaHat outcomes := by simpa [huv] using ho
        rw [abs_of_nonneg (by linarith)]
        linarith
    have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hη0 : 0 ≤ ‖inner ℂ (ψ v) (ψ u)‖ := norm_nonneg _
    have hη1 : ‖inner ℂ (ψ v) (ψ u)‖ ≤ 1 := by
      have := @norm_inner_le_norm ℂ _ _ _ _ (ψ v) (ψ u)
      rwa [hψ u, hψ v, mul_one] at this
    have htail := (ENNReal.toReal_mono (toOuterMeasure_ne_top μ _)
      (μ.toOuterMeasure.mono hsub)).trans
      (yao_inner_tail hk_pos hη0 hη1 (by norm_num : (0 : ℝ) ≤ 1 / 4))
    refine htail.trans ?_
    have hk_ge : 32 * 256 * Real.log (2 / δ) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hexp : -(k : ℝ) * (1 / 4 : ℝ) ^ 4 / 32 ≤ -Real.log (2 / δ) := by
      nlinarith
    calc 2 * Real.exp (-(k : ℝ) * (1 / 4 : ℝ) ^ 4 / 32)
        ≤ 2 * Real.exp (-Real.log (2 / δ)) := by gcongr
      _ = 2 * (Real.exp (Real.log (2 / δ)))⁻¹ := by rw [Real.exp_neg]
      _ = 2 * (2 / δ)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = δ := by field_simp

end Papers.arxiv_1810_12808

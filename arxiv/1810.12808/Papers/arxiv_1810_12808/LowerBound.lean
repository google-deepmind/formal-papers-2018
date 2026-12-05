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

public import Papers.arxiv_1810_12808.Defs
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam

import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
import CslibFrontier.Foundations.Quantum.POVM.Mixture
import CslibFrontier.Foundations.Quantum.POVM.Postprocessing
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Papers.arxiv_1810_12808.SwapTest

/-!
# One-Way and SMP Quantum Communication Lower Bounds (Lemma 5, Theorems 3 & 6)

Formalization of Section 3.1 (`main.tex:395-445`) and the Section 4 `Ω(k)` lower bound remark
(`main.tex:457`) of João F. Doriguello and Ashley Montanaro, *Quantum sketching protocols for
Hamming distance and beyond* (`arXiv:1810.12808`), proved unconditionally under standard Lean
axioms via Holevo's bound and Fano's inequality (`CslibFrontier`).

## Main definitions

- `OneWayQuantumProtocol.comap`, `OneWayQuantumProtocol.map`, `OneWayQuantumProtocol.prod`,
  `OneWayQuantumProtocol.finPi`: standard combinators for one-way quantum protocols.
- `adaptivePOVM`, `OneWayQuantumProtocol.adaptiveSeq`: two-register adaptive measurement in a
  one-way quantum protocol (Alice sends `ρ₁ ⊗ ρ₂`, Bob measures register 1, then chooses the
  measurement on register 2 adaptively).
- `medianOdd`: order-statistic median `sup_{|S|=r+1} inf_{i ∈ S} v_i` of `2r + 1` real estimates.
- `gtHolevoConst`: explicit Holevo–Fano constant `1 - H₂(1 / 3) > 0`.

## Main results

- `oneWayQuantumCC_greaterThan_ge`, `oneWayQuantumCC_greaterThan_le`: unconditional proof of
  Zhang's `Q¹(GT_m) = Θ(m)` bound (`main.tex:442`) via Nayak–Holevo binary splitting.
- `lemma5_gt_le_mod`, `lemma5_gt_le_mod_same_size` (Lemma 5):
  `Q¹(GT) = O(Q¹(MOD_ε))` for every `0 ≤ ε < 1 / 4`.
- `exists_isometric_path_of_diam`: every connected graph embeds an isometric path of length
  `diam(G)`.
- `thm_lb`, `thm_lb_smp` (Theorems 3 & 6): for every finite connected graph `G`
  with `7 ≤ diam(G)` and `0 ≤ ε < 1 / 4`, any one-way (hence any SMP) quantum protocol solving
  `GraphDistApprox G ε` with error `≤ 1 / 3` communicates `Ω(log diam(G))` qubits.
- `l1Vec_dim_one_lower_bound` (Section 4 remark, `main.tex:457`): `Ω(k)` qubits are required to
  approximate `‖x - y‖₁` for `k`-bit signed binary fractions even in dimension `1`.
-/

public section

namespace Papers.arxiv_1810_12808

open Cslib.Quantum Cslib.Probability.PMF Finset Matrix
open scoped Kronecker ComplexOrder

/-! ### One-way protocol combinators and adaptive two-query composition -/

/-- Precomposition of a one-way quantum protocol with input maps `gA : X' → X`, `gB : Y' → Y`. -/
def OneWayQuantumProtocol.comap {X X' Y Y' Z : Type*}
    (P : OneWayQuantumProtocol X Y Z) (gA : X' → X) (gB : Y' → Y) :
    OneWayQuantumProtocol X' Y' Z where
  qubits := P.qubits
  Outcome := P.Outcome
  state x' := P.state (gA x')
  isDensity x' := P.isDensity (gA x')
  measure y' := P.measure (gB y')
  decode y' := P.decode (gB y')

@[simp]
theorem OneWayQuantumProtocol.qubits_comap {X X' Y Y' Z : Type*}
    (P : OneWayQuantumProtocol X Y Z) (gA : X' → X) (gB : Y' → Y) :
    (P.comap gA gB).qubits = P.qubits := by rfl

/-- Output distribution of a precomposed one-way protocol. -/
theorem OneWayQuantumProtocol.outputDist_comap {X X' Y Y' Z : Type*}
    (P : OneWayQuantumProtocol X Y Z) (gA : X' → X) (gB : Y' → Y) (x' : X') (y' : Y') :
    (P.comap gA gB).outputDist x' y' = P.outputDist (gA x') (gB y') := by
  rw [OneWayQuantumProtocol.outputDist_eq_map_measureDensity,
    OneWayQuantumProtocol.outputDist_eq_map_measureDensity]
  rfl

/-- Classical post-processing of a one-way protocol's output depending also on Bob's input `y`. -/
private def OneWayQuantumProtocol.mapWithY {X Y Z W : Type*}
    (P : OneWayQuantumProtocol X Y Z) (f : Y → Z → W) :
    OneWayQuantumProtocol X Y W where
  qubits := P.qubits
  Outcome := P.Outcome
  state := P.state
  isDensity := P.isDensity
  measure := P.measure
  decode y ω := f y (P.decode y ω)

private theorem OneWayQuantumProtocol.outputDist_mapWithY {X Y Z W : Type*}
    (P : OneWayQuantumProtocol X Y Z) (f : Y → Z → W) (x : X) (y : Y) :
    (P.mapWithY f).outputDist x y = (P.outputDist x y).map (f y) := by
  rw [OneWayQuantumProtocol.outputDist_eq_map_measureDensity,
    OneWayQuantumProtocol.outputDist_eq_map_measureDensity]
  simp only [OneWayQuantumProtocol.mapWithY, PMF.map_comp]
  rfl

/-- Classical post-processing of a one-way quantum protocol's output. -/
def OneWayQuantumProtocol.map {X Y Z W : Type*}
    (P : OneWayQuantumProtocol X Y Z) (f : Z → W) :
    OneWayQuantumProtocol X Y W :=
  P.mapWithY (fun _ ↦ f)

@[simp]
theorem OneWayQuantumProtocol.qubits_map {X Y Z W : Type*}
    (P : OneWayQuantumProtocol X Y Z) (f : Z → W) :
    (P.map f).qubits = P.qubits := by rfl

/-- Output distribution of a post-processed one-way protocol. -/
theorem OneWayQuantumProtocol.outputDist_map {X Y Z W : Type*}
    (P : OneWayQuantumProtocol X Y Z) (f : Z → W) (x : X) (y : Y) :
    (P.map f).outputDist x y = (P.outputDist x y).map f :=
  P.outputDist_mapWithY (fun _ ↦ f) x y

/-- Trivial 0-qubit one-way protocol outputting a constant value `z₀`. -/
noncomputable def OneWayQuantumProtocol.const {X Y Z : Type*} (z₀ : Z) :
    OneWayQuantumProtocol X Y Z where
  qubits := 0
  Outcome := Unit
  state _ := (1 : Matrix (QubitReg 0) (QubitReg 0) ℂ)
  isDensity _ := ⟨Matrix.PosSemidef.one, by simp [Matrix.trace_one]⟩
  measure _ := POVM.const ()
  decode _ _ := z₀

/-- Output distribution of `OneWayQuantumProtocol.const z₀`. -/
theorem OneWayQuantumProtocol.outputDist_const {X Y Z : Type*} (z₀ : Z) (x : X) (y : Y) :
    (OneWayQuantumProtocol.const (X := X) (Y := Y) z₀).outputDist x y = PMF.pure z₀ := by
  rw [OneWayQuantumProtocol.outputDist_eq_map_measureDensity]
  unfold OneWayQuantumProtocol.const
  dsimp only
  have hmeas : ((POVM.const ()).measureDensity (1 : Matrix (QubitReg 0) (QubitReg 0) ℂ)
      ⟨Matrix.PosSemidef.one, by simp [Matrix.trace_one]⟩) = PMF.pure () := by
    ext u
    cases u
    rw [POVM.measureDensity_apply, PMF.pure_apply_self]
    simp [POVM.densityProb, POVM.const, Matrix.trace_one]
  rw [hmeas, PMF.pure_map]

/-- Adaptive two-register POVM on `ι₁ × ι₂`: measures register 1 with `M₁`, obtaining `ω₁`,
and then measures register 2 with the adaptively chosen POVM `M₂ ω₁`. -/
noncomputable def adaptivePOVM {Ω₁ Ω₂ ι₁ ι₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (M₁ : POVM Ω₁ ι₁) (M₂ : Ω₁ → POVM Ω₂ ι₂) : POVM (Ω₁ × Ω₂) (ι₁ × ι₂) where
  effect p := M₁.effect p.1 ⊗ₖ (M₂ p.1).effect p.2
  posSemidef p := Matrix.PosSemidef.kronecker (M₁.posSemidef p.1) ((M₂ p.1).posSemidef p.2)
  sum_effect := by
    rw [Fintype.sum_prod_type]
    have hinner (ω₁ : Ω₁) : (∑ ω₂ : Ω₂, M₁.effect ω₁ ⊗ₖ (M₂ ω₁).effect ω₂) =
        M₁.effect ω₁ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [Matrix.sum_apply, kroneckerMap_apply, ← Finset.mul_sum]
      have hsum : (∑ ω₂ : Ω₂, (M₂ ω₁).effect ω₂ i₂ j₂) = (1 : Matrix ι₂ ι₂ ℂ) i₂ j₂ := by
        rw [← Matrix.sum_apply, (M₂ ω₁).sum_effect]
      rw [hsum]
    simp_rw [hinner]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.sum_apply, kroneckerMap_apply, ← Finset.sum_mul]
    have hsum1 : (∑ ω₁ : Ω₁, M₁.effect ω₁ i₁ j₁) = (1 : Matrix ι₁ ι₁ ℂ) i₁ j₁ := by
      rw [← Matrix.sum_apply, M₁.sum_effect]
    rw [hsum1]
    simp only [Matrix.one_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
    split_ifs <;> tauto

/-- Outcome probability of `adaptivePOVM` on a product density matrix factorizes as
`M₁.densityProb ρ₁ ω₁ * (M₂ ω₁).densityProb ρ₂ ω₂`. -/
theorem adaptivePOVM_densityProb {Ω₁ Ω₂ ι₁ ι₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (M₁ : POVM Ω₁ ι₁) (M₂ : Ω₁ → POVM Ω₂ ι₂) (ρ₁ : Matrix ι₁ ι₁ ℂ) (ρ₂ : Matrix ι₂ ι₂ ℂ)
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef) (ω₁ : Ω₁) (ω₂ : Ω₂) :
    (adaptivePOVM M₁ M₂).densityProb (ρ₁ ⊗ₖ ρ₂) (ω₁, ω₂) =
      M₁.densityProb ρ₁ ω₁ * (M₂ ω₁).densityProb ρ₂ ω₂ := by
  have h := POVM.densityProb_kronecker M₁ (M₂ ω₁) ρ₁ ρ₂ hρ₁ hρ₂ ω₁ ω₂
  simpa only [POVM.densityProb, adaptivePOVM, POVM.kronecker] using h

/-- Adaptive two-query one-way quantum protocol: Alice sends `P₁.state x ⊗ₖ P₂.state x`, Bob
runs `P₁` on input `y` to obtain `z₀`, computes `nextY y z₀`, and runs `P₂` on the second register
with input `nextY y z₀`. -/
noncomputable def OneWayQuantumProtocol.adaptiveSeq {X Y Y₂ Z₁ Z₂ : Type*}
    (P₁ : OneWayQuantumProtocol X Y Z₁) (P₂ : OneWayQuantumProtocol X Y₂ Z₂)
    (nextY : Y → Z₁ → Y₂) : OneWayQuantumProtocol X Y (Z₁ × Z₂) :=
  let e := qubitRegAddEquiv P₁.qubits P₂.qubits
  { qubits := P₁.qubits + P₂.qubits
    Outcome := P₁.Outcome × P₂.Outcome
    state x := (P₁.state x ⊗ₖ P₂.state x).submatrix e e
    isDensity x := isDensityMatrix_submatrix e.symm
      (isDensityMatrix_kronecker (P₁.isDensity x) (P₂.isDensity x))
    measure y := (adaptivePOVM (P₁.measure y)
      (fun ω₁ ↦ P₂.measure (nextY y (P₁.decode y ω₁)))).reindex e.symm
    decode y p := (P₁.decode y p.1, P₂.decode (nextY y (P₁.decode y p.1)) p.2) }

@[simp]
theorem OneWayQuantumProtocol.qubits_adaptiveSeq {X Y Y₂ Z₁ Z₂ : Type*}
    (P₁ : OneWayQuantumProtocol X Y Z₁) (P₂ : OneWayQuantumProtocol X Y₂ Z₂)
    (nextY : Y → Z₁ → Y₂) :
    (P₁.adaptiveSeq P₂ nextY).qubits = P₁.qubits + P₂.qubits := by rfl

/-- Helper: `((μ₁.bind fun ω₁ ↦ (μ₂ ω₁).map (ω₁, ·)) (ω₁, ω₂)) = μ₁ ω₁ * μ₂ ω₁ ω₂`. -/
private theorem bind_map_pair_apply {α β : Type*} (μ₁ : PMF α) (μ₂ : α → PMF β)
    (a : α) (b : β) :
    (μ₁.bind fun x ↦ (μ₂ x).map fun y ↦ (x, y)) (a, b) = μ₁ a * μ₂ a b := by
  classical
  rw [PMF.bind_apply]
  have hzero : ∀ x : α, x ≠ a → μ₁ x * ((μ₂ x).map fun y : β ↦ (x, y)) (a, b) = 0 := by
    intro x hx
    have hmap0 : ((μ₂ x).map fun y : β ↦ (x, y)) (a, b) = 0 := by
      rw [PMF.map_apply]
      simp only [Prod.mk.injEq, hx.symm, false_and, ite_false, tsum_zero]
    rw [hmap0, mul_zero]
  rw [tsum_eq_single a hzero]
  congr 1
  rw [PMF.map_apply, tsum_eq_single b (fun y hy ↦ by simp [hy.symm])]
  simp

/-- Output distribution of `P₁.adaptiveSeq P₂ nextY` is the exact adaptive sequential bind. -/
theorem OneWayQuantumProtocol.outputDist_adaptiveSeq {X Y Y₂ Z₁ Z₂ : Type*}
    (P₁ : OneWayQuantumProtocol X Y Z₁) (P₂ : OneWayQuantumProtocol X Y₂ Z₂)
    (nextY : Y → Z₁ → Y₂) (x : X) (y : Y) :
    (P₁.adaptiveSeq P₂ nextY).outputDist x y =
      (P₁.outputDist x y).bind fun z₀ ↦ (P₂.outputDist x (nextY y z₀)).map fun z₁ ↦ (z₀, z₁) := by
  let e := qubitRegAddEquiv P₁.qubits P₂.qubits
  let μ₁ := (P₁.measure y).measureDensity (P₁.state x) (P₁.isDensity x)
  let μ₂ (ω₁ : P₁.Outcome) :=
    (P₂.measure (nextY y (P₁.decode y ω₁))).measureDensity (P₂.state x) (P₂.isDensity x)
  rw [OneWayQuantumProtocol.outputDist_eq_map_measureDensity]
  unfold OneWayQuantumProtocol.adaptiveSeq
  dsimp only
  have hmeas :
      (((adaptivePOVM (P₁.measure y) (fun ω₁ ↦ P₂.measure (nextY y (P₁.decode y ω₁)))).reindex
        e.symm).measureDensity ((P₁.state x ⊗ₖ P₂.state x).submatrix e e)
        (isDensityMatrix_submatrix e.symm
          (isDensityMatrix_kronecker (P₁.isDensity x) (P₂.isDensity x)))) =
      μ₁.bind fun ω₁ ↦ (μ₂ ω₁).map fun ω₂ ↦ (ω₁, ω₂) := by
    ext ⟨ω₁, ω₂⟩
    rw [POVM.measureDensity_apply, bind_map_pair_apply]
    have hre := POVM.densityProb_reindex
      (adaptivePOVM (P₁.measure y) (fun ω₁ ↦ P₂.measure (nextY y (P₁.decode y ω₁))))
      e.symm (P₁.state x ⊗ₖ P₂.state x) (ω₁, ω₂)
    have hsub : (P₁.state x ⊗ₖ P₂.state x).submatrix e.symm.symm e.symm.symm =
        (P₁.state x ⊗ₖ P₂.state x).submatrix e e := rfl
    rw [hsub] at hre
    rw [hre, adaptivePOVM_densityProb _ _ _ _ (P₁.isDensity x).posSemidef
      (P₂.isDensity x).posSemidef,
      ENNReal.ofReal_mul ((P₁.measure y).densityProb_nonneg (P₁.isDensity x).posSemidef ω₁)]
    simp only [μ₁, μ₂, POVM.measureDensity_apply]
  rw [hmeas]
  simp only [OneWayQuantumProtocol.outputDist_eq_map_measureDensity, PMF.map_bind, PMF.map_comp,
    PMF.bind_map]
  rfl

/-- Independent parallel product of two one-way quantum protocols. -/
noncomputable def OneWayQuantumProtocol.prod {X Y Z₁ Z₂ : Type*}
    (P₁ : OneWayQuantumProtocol X Y Z₁) (P₂ : OneWayQuantumProtocol X Y Z₂) :
    OneWayQuantumProtocol X Y (Z₁ × Z₂) :=
  P₁.adaptiveSeq P₂ (fun y _ ↦ y)

/-- Independent `Fin m`-indexed parallel composition of one-way quantum protocols. -/
noncomputable def OneWayQuantumProtocol.finPi {X Y Z : Type*} :
    ∀ {m : ℕ}, (Fin m → OneWayQuantumProtocol X Y Z) → OneWayQuantumProtocol X Y (Fin m → Z)
  | 0, _ => OneWayQuantumProtocol.const Fin.elim0
  | _ + 1, Ps =>
    ((Ps 0).prod (OneWayQuantumProtocol.finPi fun i ↦ Ps i.succ)).map (fun p ↦ Fin.cons p.1 p.2)

/-- Qubit cost of `OneWayQuantumProtocol.finPi Ps`. -/
theorem OneWayQuantumProtocol.qubits_finPi {X Y Z : Type*} :
    ∀ {m : ℕ} (Ps : Fin m → OneWayQuantumProtocol X Y Z),
      (OneWayQuantumProtocol.finPi Ps).qubits = ∑ i : Fin m, (Ps i).qubits
  | 0, _ => by simp [OneWayQuantumProtocol.finPi, OneWayQuantumProtocol.const]
  | _ + 1, Ps => by
    simp only [OneWayQuantumProtocol.finPi, OneWayQuantumProtocol.qubits_map,
      OneWayQuantumProtocol.prod, OneWayQuantumProtocol.qubits_adaptiveSeq, Fin.sum_univ_succ]
    rw [qubits_finPi]

/-- Output distribution of `OneWayQuantumProtocol.finPi Ps` is `Cslib.Probability.PMF.pi`. -/
theorem OneWayQuantumProtocol.outputDist_finPi {X Y Z : Type*} [Finite Z] :
    ∀ {m : ℕ} (Ps : Fin m → OneWayQuantumProtocol X Y Z) (x : X) (y : Y),
      (OneWayQuantumProtocol.finPi Ps).outputDist x y =
        Cslib.Probability.PMF.pi (fun i ↦ (Ps i).outputDist x y)
  | 0, Ps, x, y => by
    ext f
    have hf : f = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    subst hf
    simp [OneWayQuantumProtocol.finPi, OneWayQuantumProtocol.outputDist_const, pi_apply]
  | m + 1, Ps, x, y => by
    classical
    let _ := Fintype.ofFinite Z
    ext f
    rw [OneWayQuantumProtocol.finPi, OneWayQuantumProtocol.outputDist_map,
      OneWayQuantumProtocol.prod, OneWayQuantumProtocol.outputDist_adaptiveSeq,
      OneWayQuantumProtocol.outputDist_finPi, PMF.map_apply]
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
    have hf0 : f = Fin.cons (f 0) (fun i ↦ f i.succ) := (hcons (f 0, fun i ↦ f i.succ)).mpr rfl
    dsimp only
    split_ifs
    rw [bind_map_pair_apply, pi_apply, pi_apply, Fin.prod_univ_succ]

/-- Classical `m`-qubit computational-basis POVM on `QubitReg m`. -/
private noncomputable def basisPOVM (m : ℕ) : POVM (QubitReg m) (QubitReg m) where
  effect r := pureState (ket r)
  posSemidef r := (isDensityMatrix_pureState (norm_ket r)).posSemidef
  sum_effect := by
    ext i j
    simp only [Matrix.sum_apply, pureState_apply, ket_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i (fun r _ hr ↦ by simp [Ne.symm hr]) (by simp)]
    by_cases hij : i = j <;> simp [hij, eq_comm]

/-- Trivial deterministic `m`-qubit classical one-way protocol evaluating any function
`f : Fin (2 ^ m) → Y → Z` with zero error. -/
private noncomputable def classicalOneWayProtocol {Y Z : Type*} (m : ℕ)
    (f : Fin (2 ^ m) → Y → Z) : OneWayQuantumProtocol (Fin (2 ^ m)) Y Z :=
  let e : Fin (2 ^ m) ≃ QubitReg m := (Fintype.equivFinOfCardEq (card_qubitReg m)).symm
  { qubits := m
    Outcome := QubitReg m
    state x := pureState (ket (e x))
    isDensity x := isDensityMatrix_pureState (norm_ket (e x))
    measure _ := basisPOVM m
    decode y r := f (e.symm r) y }

private theorem outputDist_classicalOneWayProtocol {Y Z : Type*} (m : ℕ)
    (f : Fin (2 ^ m) → Y → Z) (x : Fin (2 ^ m)) (y : Y) :
    (classicalOneWayProtocol m f).outputDist x y = PMF.pure (f x y) := by
  let e : Fin (2 ^ m) ≃ QubitReg m := (Fintype.equivFinOfCardEq (card_qubitReg m)).symm
  rw [OneWayQuantumProtocol.outputDist_eq_map_measureDensity]
  unfold classicalOneWayProtocol
  dsimp only
  have hmeas : ((basisPOVM m).measureDensity (pureState (ket (e x)))
      (isDensityMatrix_pureState (norm_ket (e x)))) = PMF.pure (e x) := by
    ext r
    rw [POVM.measureDensity_apply, POVM.densityProb_pureState, PMF.pure_apply]
    have hprob : (basisPOVM m).prob (ket (e x)) r = if r = e x then 1 else 0 := by
      have h1 : ((basisPOVM m).prob (ket (e x)) r : ℂ) = if r = e x then 1 else 0 := by
        rw [POVM.ofReal_prob]
        simp only [basisPOVM, pureState_apply, dotProduct, mulVec, ket_apply, Pi.star_apply]
        rw [Finset.sum_eq_single (e x) (fun i _ hi ↦ by simp [hi]) (by simp)]
        rw [Finset.sum_eq_single (e x) (fun j _ hj ↦ by simp [hj]) (by simp)]
        by_cases h : r = e x <;> simp [h, eq_comm]
      exact Complex.ofReal_injective (by split_ifs at h1 ⊢ <;> simpa using h1)
    rw [hprob]
    split_ifs <;> simp
  rw [hmeas, PMF.pure_map]
  change PMF.pure (f (e.symm (e x)) y) = PMF.pure (f x y)
  rw [e.symm_apply_apply]

/-! ### Part A: Holevo–Nayak lower bound for `GreaterThanRel` (`Q¹(GT_m) = Θ(m)`) -/

/-- Explicit Holevo–Fano constant `1 - H₂(1 / 3) > 0` for the one-way `GT` lower bound. -/
noncomputable def gtHolevoConst : ℝ :=
  1 - Real.binEntropy (1 / 3 : ℝ) / Real.log 2

/-- Positivity of `gtHolevoConst`: `1 - H₂(1 / 3) > 0`. -/
theorem gtHolevoConst_pos : 0 < gtHolevoConst := by
  unfold gtHolevoConst
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : Real.binEntropy (1 / 3 : ℝ) < Real.log 2 :=
    Real.binEntropy_lt_log_two.mpr (by norm_num)
  have hdiv : Real.binEntropy (1 / 3 : ℝ) / Real.log 2 < 1 := (div_lt_one hlog2).mpr hlt
  linarith

/-- Equivalence splitting `Fin (2 ^ (k + 1))` into `Fin (2 ^ k) ⊕ Fin (2 ^ k)`. -/
private def finSplitEquiv (k : ℕ) : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) where
  toFun
    | .inl i => ⟨i.val, by rw [pow_succ']; omega⟩
    | .inr i => ⟨i.val + 2 ^ k, by rw [pow_succ']; omega⟩
  invFun x :=
    if h : x.val < 2 ^ k then .inl ⟨x.val, h⟩
    else .inr ⟨x.val - 2 ^ k, by rw [pow_succ'] at x; omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.isLt]
    | inr i =>
      have h : ¬ (i.val + 2 ^ k < 2 ^ k) := by omega
      simp only [h, dite_false, Sum.inr.injEq]
      exact Fin.ext (by dsimp only; omega)
  right_inv x := by
    dsimp only
    split_ifs with h
    · rfl
    · exact Fin.ext (by dsimp only; omega)

/-- **Holevo binary-splitting identity**: for any `2^(k+1)`-state ensemble,
`χ(2^(k+1)) = χ({(1/2, σ_L), (1/2, σ_R)}) + (1/2) χ(L) + (1/2) χ(R)`. -/
private theorem holevo_binary_split {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (ρ : Fin (2 ^ (k + 1)) → Matrix ι ι ℂ) :
    let ρL : Fin (2 ^ k) → Matrix ι ι ℂ := fun i ↦ ρ ⟨i.val, by rw [pow_succ']; omega⟩
    let ρR : Fin (2 ^ k) → Matrix ι ι ℂ := fun i ↦ ρ ⟨i.val + 2 ^ k, by rw [pow_succ']; omega⟩
    let σL : Matrix ι ι ℂ :=
      ∑ i : Fin (2 ^ k), (uniformOfFintype (Fin (2 ^ k)) i).toReal • ρL i
    let σR : Matrix ι ι ℂ :=
      ∑ i : Fin (2 ^ k), (uniformOfFintype (Fin (2 ^ k)) i).toReal • ρR i
    holevoInformation (uniformOfFintype (Fin (2 ^ (k + 1)))) ρ =
      holevoInformation (uniformOfFintype Bool) (fun b : Bool ↦ if b then σR else σL) +
        (1 / 2 : ℝ) * holevoInformation (uniformOfFintype (Fin (2 ^ k))) ρL +
        (1 / 2 : ℝ) * holevoInformation (uniformOfFintype (Fin (2 ^ k))) ρR := by
  intro ρL ρR σL σR
  have hunif (n : ℕ) [NeZero n] (a : Fin n) :
      (uniformOfFintype (Fin n) a).toReal = (n : ℝ)⁻¹ := by
    rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin]
  have hunif_bool (b : Bool) : (uniformOfFintype Bool b).toReal = (2 : ℝ)⁻¹ := by
    rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_bool]
    norm_num
  have hhalf_mat :
      (∑ x : Fin (2 ^ (k + 1)), (uniformOfFintype (Fin (2 ^ (k + 1))) x).toReal • ρ x) =
      (∑ b : Bool, (uniformOfFintype Bool b).toReal • (if b then σR else σL)) := by
    rw [← (finSplitEquiv k).sum_comp, Fintype.sum_sum_type]
    have hL : (∑ i : Fin (2 ^ k),
        (uniformOfFintype (Fin (2 ^ (k + 1))) (finSplitEquiv k (.inl i))).toReal •
          ρ (finSplitEquiv k (.inl i))) = (1 / 2 : ℝ) • σL := by
      simp only [σL, Finset.smul_sum, smul_smul, finSplitEquiv, Equiv.coe_fn_mk]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [hunif, hunif]
      push_cast [pow_succ']
      field_simp
    have hR : (∑ i : Fin (2 ^ k),
        (uniformOfFintype (Fin (2 ^ (k + 1))) (finSplitEquiv k (.inr i))).toReal •
          ρ (finSplitEquiv k (.inr i))) = (1 / 2 : ℝ) • σR := by
      simp only [σR, Finset.smul_sum, smul_smul, finSplitEquiv, Equiv.coe_fn_mk]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [hunif, hunif]
      push_cast [pow_succ']
      field_simp
    rw [hL, hR, Fintype.sum_bool]
    simp only [hunif_bool, ite_true, Bool.false_eq_true, ite_false, one_div]
    rw [add_comm]
  have hhalf_ent :
      (∑ x : Fin (2 ^ (k + 1)),
        (uniformOfFintype (Fin (2 ^ (k + 1))) x).toReal * vonNeumannEntropy (ρ x)) =
      (1 / 2 : ℝ) * (∑ i : Fin (2 ^ k),
        (uniformOfFintype (Fin (2 ^ k)) i).toReal * vonNeumannEntropy (ρL i)) +
      (1 / 2 : ℝ) * (∑ i : Fin (2 ^ k),
        (uniformOfFintype (Fin (2 ^ k)) i).toReal * vonNeumannEntropy (ρR i)) := by
    rw [← (finSplitEquiv k).sum_comp, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
    · simp only [finSplitEquiv, Equiv.coe_fn_mk, ρL, ρR]
      rw [hunif, hunif]
      push_cast [pow_succ']
      field_simp
  have hbool_ent :
      (∑ b : Bool, (uniformOfFintype Bool b).toReal *
        vonNeumannEntropy (if b then σR else σL)) =
      (1 / 2 : ℝ) * vonNeumannEntropy σL + (1 / 2 : ℝ) * vonNeumannEntropy σR := by
    rw [Fintype.sum_bool]
    simp only [hunif_bool, ite_true, Bool.false_eq_true, ite_false]
    ring
  simp only [holevoInformation, hhalf_mat, hhalf_ent, hbool_ent]
  ring

/-- **Holevo + Fano lower bound for distinguishing two states**: if a `Bool`-valued POVM `M`
distinguishes `σL` (`Pr[true | σL] ≤ 1/3`) from `σR` (`Pr[false | σR] ≤ 1/3`), then the Holevo
information of the uniform binary ensemble `{σL, σR}` is at least `gtHolevoConst = 1 - H₂(1/3)`. -/
private theorem holevo_two_state_distinguish_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σL σR : Matrix ι ι ℂ} (hL : IsDensityMatrix σL) (hR : IsDensityMatrix σR)
    (M : POVM Bool ι) (hM_L : M.densityProb σL true ≤ 1 / 3)
    (hM_R : M.densityProb σR false ≤ 1 / 3) :
    gtHolevoConst ≤
      holevoInformation (uniformOfFintype Bool) (fun b : Bool ↦ if b then σR else σL) := by
  let p : PMF Bool := uniformOfFintype Bool
  let ρb : Bool → Matrix ι ι ℂ := fun b ↦ if b then σR else σL
  have hρb : ∀ b, IsDensityMatrix (ρb b) := fun b ↦ by cases b <;> assumption
  let joint : PMF (Bool × Bool) :=
    p.bind fun b ↦ (M.measureDensity (ρb b) (hρb b)).map (b, ·)
  have hholevo : mutualInfo joint ≤ holevoInformation p ρb :=
    Cslib.Quantum.mutualInfo_measureDensity_le_holevoInformation p hρb M
  have hswap : mutualInfo (joint.map Prod.swap) = mutualInfo joint :=
    Cslib.Probability.PMF.mutualInfo_map_swap joint
  have hmi_eq : mutualInfo (joint.map Prod.swap) =
      entropy ((joint.map Prod.swap).map Prod.snd) - conditionalEntropy (joint.map Prod.swap) :=
    Cslib.Probability.PMF.mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy (joint.map Prod.swap)
  have hsnd : (joint.map Prod.swap).map Prod.snd = p := by
    ext b
    simp only [joint, PMF.map_comp, PMF.map_bind]
    have hconst : ∀ a : Bool, ((M.measureDensity (ρb a) (hρb a)).map
        (Prod.snd ∘ Prod.swap ∘ fun x ↦ (a, x))) = PMF.pure a := by
      intro a
      ext c
      rw [PMF.map_apply, PMF.pure_apply]
      by_cases hca : c = a
      · subst hca
        simpa only [Function.comp_apply, Prod.swap_prod_mk, ite_true] using
          (M.measureDensity (ρb c) (hρb c)).tsum_coe
      · simp [hca]
    simp_rw [hconst]
    rw [PMF.bind_pure]
  have hent_p : entropy p = 1 := by
    rw [entropy_bool]
    have hpt : (p true).toReal = 2⁻¹ := by simp [p, uniformOfFintype_apply]
    rw [hpt, Real.binEntropy_two_inv, div_self (Real.log_pos (by norm_num)).ne']
  have hfano := Cslib.Probability.PMF.conditionalEntropy_le_binEntropy_add_mul_logb
    (joint.map Prod.swap) id
  have hcard_bool : Real.logb 2 ((Fintype.card Bool : ℝ) - 1) = 0 := by
    rw [Fintype.card_bool]; norm_num
  rw [hcard_bool, mul_zero, add_zero] at hfano
  set pErr : ℝ := ((joint.map Prod.swap).toOuterMeasure {z | id z.1 ≠ z.2}).toReal
  have hpErr_nonneg : 0 ≤ pErr := ENNReal.toReal_nonneg
  have hpErr_le : pErr ≤ 1 / 3 := by
    have hmap : ((joint.map Prod.swap).toOuterMeasure {z | z.1 ≠ z.2}).toReal =
        (joint.toOuterMeasure {z | z.2 ≠ z.1}).toReal := by
      congr 1; exact PMF.toOuterMeasure_map_apply _ _ _
    have hcalc : (joint.toOuterMeasure {z | z.2 ≠ z.1}).toReal =
        (1 / 2 : ℝ) * M.densityProb σL true + (1 / 2 : ℝ) * M.densityProb σR false := by
      rw [PMF.toOuterMeasure_apply_fintype,
        ENNReal.toReal_sum (fun z _ ↦ by
          by_cases h : z ∈ {z : Bool × Bool | z.2 ≠ z.1} <;>
            simp [Set.indicator, h, PMF.apply_ne_top])]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Set.indicator, Set.mem_ofPred_eq, ne_eq, not_true_eq_false,
        ite_false, ENNReal.toReal_zero, Bool.true_eq_false, not_false_eq_true, ite_true,
        Bool.false_eq_true, zero_add, add_zero]
      have hj (a b : Bool) : (joint (a, b)).toReal = (1 / 2 : ℝ) * M.densityProb (ρb a) b := by
        dsimp only [joint]
        rw [bind_map_pair_apply, ENNReal.toReal_mul, POVM.measureDensity_apply,
          ENNReal.toReal_ofReal (M.densityProb_nonneg (hρb a).posSemidef b)]
        have hp_a : (p a).toReal = 1 / 2 := by simp [p, uniformOfFintype_apply, one_div]
        rw [hp_a]
      rw [hj false true, hj true false]
      simp only [ρb, ite_true, Bool.false_eq_true, ite_false]
      ring
    have heq_pErr : pErr =
        (1 / 2 : ℝ) * M.densityProb σL true + (1 / 2 : ℝ) * M.densityProb σR false := by
      dsimp only [pErr]
      rw [show {z : Bool × Bool | id z.1 ≠ z.2} = {z | z.1 ≠ z.2} from rfl, hmap, hcalc]
    linarith
  have hbin_le : Real.binEntropy pErr ≤ Real.binEntropy (1 / 3 : ℝ) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hpErr_nonneg, by linarith⟩
      ⟨by norm_num, by norm_num⟩ hpErr_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcond_le : conditionalEntropy (joint.map Prod.swap) ≤
      Real.binEntropy (1 / 3 : ℝ) / Real.log 2 :=
    hfano.trans (div_le_div_of_nonneg_right hbin_le hlog2.le)
  rw [hsnd, hent_p, hswap] at hmi_eq
  unfold gtHolevoConst
  linarith

/-- Linearity of `POVM.densityProb` on finite real linear combinations of matrices. -/
private theorem densityProb_sum_smul {Ω ι α : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (M : POVM Ω ι) (s : Finset α) (c : α → ℝ) (ρ : α → Matrix ι ι ℂ) (ω : Ω) :
    M.densityProb (∑ a ∈ s, c a • ρ a) ω = ∑ a ∈ s, c a * M.densityProb (ρ a) ω := by
  simp only [POVM.densityProb, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Post-processed POVM outcome probability equals `P.outputDist x y z`. -/
private theorem densityProb_map_eq_outputDist {X Y Z : Type*} [Fintype Z] [DecidableEq Z]
    (P : OneWayQuantumProtocol X Y Z) (x : X) (y : Y) (z : Z) :
    ((P.measure y).map (P.decode y)).densityProb (P.state x) z =
      (P.outputDist x y z).toReal := by
  have h1 : ((P.measure y).map (P.decode y)).densityProb (P.state x) z =
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ P.decode y ω = z),
        (P.measure y).densityProb (P.state x) ω := by
    simp only [POVM.densityProb, POVM.map_effect, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  rw [h1, OneWayQuantumProtocol.outputDist_eq_map_measureDensity, PMF.map_apply, tsum_fintype]
  trans (∑ ω ∈ Finset.univ.filter (fun ω ↦ P.decode y ω = z),
      ((P.measure y).measureDensity (P.state x) (P.isDensity x)) ω).toReal
  · rw [ENNReal.toReal_sum (fun ω _ ↦ PMF.apply_ne_top _ _)]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [POVM.measureDensity_apply,
      ENNReal.toReal_ofReal ((P.measure y).densityProb_nonneg (P.isDensity x).posSemidef ω)]
  · congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : P.decode y ω = z
    · simp [h]
    · simp [h, Ne.symm h]

/-- **Holevo–Nayak recursive block bound**: on every dyadic block `[lo, lo + 2^k) ⊆ Fin (2^m)`,
any one-way protocol solving `GreaterThanRel m` with error `≤ 1/3` carries at least
`k * gtHolevoConst` bits of Holevo information. -/
private theorem holevo_gt_block_ge {m : ℕ}
    (P : OneWayQuantumProtocol (Fin (2 ^ m)) (Fin (2 ^ m)) Bool)
    (hP : P.Solves (GreaterThanRel m) (1 / 3)) :
    ∀ (k : ℕ) (lo : ℕ) (hlo : lo + 2 ^ k ≤ 2 ^ m),
      (k : ℝ) * gtHolevoConst ≤
        holevoInformation (uniformOfFintype (Fin (2 ^ k)))
          (fun i : Fin (2 ^ k) ↦ P.state ⟨lo + i.val, by omega⟩) := by
  intro k
  induction k with
  | zero =>
    intro lo hlo
    simp only [Nat.cast_zero, zero_mul]
    exact holevoInformation_nonneg _ (fun i ↦ P.isDensity _)
  | succ k ih =>
    intro lo hlo
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ']; ring
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hsplit := holevo_binary_split k (fun i : Fin (2 ^ (k + 1)) ↦
      P.state ⟨lo + i.val, by omega⟩)
    dsimp only at hsplit
    let ρL : Fin (2 ^ k) → Matrix (QubitReg P.qubits) (QubitReg P.qubits) ℂ :=
      fun i ↦ P.state ⟨lo + i.val, by omega⟩
    let ρR : Fin (2 ^ k) → Matrix (QubitReg P.qubits) (QubitReg P.qubits) ℂ :=
      fun i ↦ P.state ⟨lo + 2 ^ k + i.val, by omega⟩
    let σL : Matrix (QubitReg P.qubits) (QubitReg P.qubits) ℂ :=
      ∑ i : Fin (2 ^ k), (uniformOfFintype (Fin (2 ^ k)) i).toReal • ρL i
    let σR : Matrix (QubitReg P.qubits) (QubitReg P.qubits) ℂ :=
      ∑ i : Fin (2 ^ k), (uniformOfFintype (Fin (2 ^ k)) i).toReal • ρR i
    have hρR_eq : (fun i : Fin (2 ^ k) ↦ P.state ⟨lo + (i.val + 2 ^ k), by omega⟩) = ρR := by
      funext i; congr 1; apply Fin.ext; dsimp only; omega
    have hσR_eq : (∑ i : Fin (2 ^ k), (uniformOfFintype (Fin (2 ^ k)) i).toReal •
        P.state ⟨lo + (i.val + 2 ^ k), by omega⟩) = σR := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2; apply Fin.ext; dsimp only; omega
    have hσL_dm : IsDensityMatrix σL :=
      isDensityMatrix_pmf_sum (uniformOfFintype (Fin (2 ^ k))) ρL (fun i ↦ P.isDensity _)
    have hσR_dm : IsDensityMatrix σR :=
      isDensityMatrix_pmf_sum (uniformOfFintype (Fin (2 ^ k))) ρR (fun i ↦ P.isDensity _)
    let y : Fin (2 ^ m) := ⟨lo + 2 ^ k, by omega⟩
    let My : POVM Bool (QubitReg P.qubits) := (P.measure y).map (P.decode y)
    have hunif_sum : (∑ i : Fin (2 ^ k), (uniformOfFintype (Fin (2 ^ k)) i).toReal) = 1 := by
      simp [uniformOfFintype_apply, ENNReal.toReal_inv]
    have hMy_L : My.densityProb σL true ≤ 1 / 3 := by
      rw [densityProb_sum_smul]
      have hterm : ∀ i : Fin (2 ^ k), My.densityProb (ρL i) true ≤ 1 / 3 := by
        intro i
        rw [densityProb_map_eq_outputDist]
        have hfail := (OneWayQuantumProtocol.solves_iff _ _ _).mp hP ⟨lo + i.val, by omega⟩ y
        rw [OneWayQuantumProtocol.failProb_eq] at hfail
        have hlt : ¬ (y.val ≤ (⟨lo + i.val, by omega⟩ : Fin (2 ^ m)).val) := by
          dsimp only [y]; omega
        have hset : {z : Bool | ¬ GreaterThanRel m ⟨lo + i.val, by omega⟩ y z} = {true} := by
          ext b; simp only [Set.mem_ofPred_eq, greaterThanRel_iff, hlt, decide_false,
            Set.mem_singleton_iff]; cases b <;> simp
        rw [hset, PMF.toOuterMeasure_apply_singleton] at hfail
        exact hfail
      calc ∑ i : Fin (2 ^ k), (uniformOfFintype (Fin (2 ^ k)) i).toReal *
              My.densityProb (ρL i) true
          ≤ ∑ i : Fin (2 ^ k), (uniformOfFintype (Fin (2 ^ k)) i).toReal * (1 / 3 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hterm i) ENNReal.toReal_nonneg
        _ = (∑ i : Fin (2 ^ k), (uniformOfFintype (Fin (2 ^ k)) i).toReal) * (1 / 3 : ℝ) := by
            rw [← Finset.sum_mul]
        _ = 1 / 3 := by rw [hunif_sum, one_mul]
    have hMy_R : My.densityProb σR false ≤ 1 / 3 := by
      rw [densityProb_sum_smul]
      have hterm : ∀ i : Fin (2 ^ k), My.densityProb (ρR i) false ≤ 1 / 3 := by
        intro i
        rw [densityProb_map_eq_outputDist]
        have hfail :=
          (OneWayQuantumProtocol.solves_iff _ _ _).mp hP ⟨lo + 2 ^ k + i.val, by omega⟩ y
        rw [OneWayQuantumProtocol.failProb_eq] at hfail
        have hle : y.val ≤ (⟨lo + 2 ^ k + i.val, by omega⟩ : Fin (2 ^ m)).val := by
          dsimp only [y]; omega
        have hset :
            {z : Bool | ¬ GreaterThanRel m ⟨lo + 2 ^ k + i.val, by omega⟩ y z} = {false} := by
          ext b; simp only [Set.mem_ofPred_eq, greaterThanRel_iff, hle, decide_true,
            Set.mem_singleton_iff]; cases b <;> simp
        rw [hset, PMF.toOuterMeasure_apply_singleton] at hfail
        exact hfail
      calc ∑ i : Fin (2 ^ k), (uniformOfFintype (Fin (2 ^ k)) i).toReal *
              My.densityProb (ρR i) false
          ≤ ∑ i : Fin (2 ^ k), (uniformOfFintype (Fin (2 ^ k)) i).toReal * (1 / 3 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hterm i) ENNReal.toReal_nonneg
        _ = (∑ i : Fin (2 ^ k), (uniformOfFintype (Fin (2 ^ k)) i).toReal) * (1 / 3 : ℝ) := by
            rw [← Finset.sum_mul]
        _ = 1 / 3 := by rw [hunif_sum, one_mul]
    have htop := holevo_two_state_distinguish_ge hσL_dm hσR_dm My hMy_L hMy_R
    have hL := ih lo (by omega)
    have hR := ih (lo + 2 ^ k) (by omega)
    rw [hρR_eq, hσR_eq] at hsplit
    change (k + 1 : ℕ) * gtHolevoConst ≤ _
    rw [hsplit]; push_cast; linarith

/-- **Zhang / Nayak one-way lower bound for `GreaterThanRel` (`main.tex:442`)**: every one-way
quantum protocol solving `GT_m` with failure probability `≤ 1 / 3` communicates at least
`gtHolevoConst * m = (1 - H₂(1 / 3)) * m` qubits. -/
theorem greaterThan_oneWay_qubits_ge (m : ℕ)
    (P : OneWayQuantumProtocol (Fin (2 ^ m)) (Fin (2 ^ m)) Bool)
    (hP : P.Solves (GreaterThanRel m) (1 / 3)) :
    (m : ℝ) * gtHolevoConst ≤ (P.qubits : ℝ) := by
  have h1 := holevo_gt_block_ge P hP m 0 (by simp)
  have hst : (fun i : Fin (2 ^ m) ↦ P.state ⟨0 + i.val, by omega⟩) = P.state := by
    funext i; congr 1; apply Fin.ext; simp
  rw [hst] at h1
  have h2 := holevoInformation_le_logb_card (uniformOfFintype (Fin (2 ^ m))) P.isDensity
  have hcard : Real.logb 2 (Fintype.card (QubitReg P.qubits)) = (P.qubits : ℝ) := by
    simp only [card_qubitReg, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  linarith

/-- Existence of a trivial `m`-qubit zero-error protocol solving `GreaterThanRel m`. -/
private theorem exists_classical_greaterThan (m : ℕ) :
    ∃ P : OneWayQuantumProtocol (Fin (2 ^ m)) (Fin (2 ^ m)) Bool,
      P.qubits = m ∧ P.Solves (GreaterThanRel m) (1 / 3) := by
  refine ⟨classicalOneWayProtocol m (fun x y ↦ decide (y.val ≤ x.val)), rfl, ?_⟩
  rw [OneWayQuantumProtocol.solves_iff]
  intro x y
  rw [OneWayQuantumProtocol.failProb_eq, outputDist_classicalOneWayProtocol,
    PMF.toOuterMeasure_pure_apply]
  simp [greaterThanRel_iff]

/-- Upper bound `Q¹(GT_m) ≤ m`. -/
theorem oneWayQuantumCC_greaterThan_le (m : ℕ) :
    oneWayQuantumCC (GreaterThanRel m) (1 / 3) ≤ m := by
  obtain ⟨P, hq, hP⟩ := exists_classical_greaterThan m
  exact (oneWayQuantumCC_le P hP).trans_eq hq

/-- Lower bound `(m : ℝ) * gtHolevoConst ≤ Q¹(GT_m)` (`main.tex:442`). -/
theorem oneWayQuantumCC_greaterThan_ge (m : ℕ) :
    (m : ℝ) * gtHolevoConst ≤ (oneWayQuantumCC (GreaterThanRel m) (1 / 3) : ℝ) := by
  obtain ⟨P₀, _, hP₀⟩ := exists_classical_greaterThan m
  let k : ℕ := Nat.ceil ((m : ℝ) * gtHolevoConst)
  have hle : k ≤ oneWayQuantumCC (GreaterThanRel m) (1 / 3) :=
    le_oneWayQuantumCC ⟨P₀, hP₀⟩ fun P hP ↦ Nat.ceil_le.mpr (greaterThan_oneWay_qubits_ge m P hP)
  exact (Nat.le_ceil _).trans (by exact_mod_cast hle)

/-! ### Part B: Order-statistic median boosting (`1/3 → 1/6`) and Lemma 5 -/

/-- Exact median of `2 * r + 1` real numbers via `sup_{|S| = r + 1} inf_{i ∈ S} v i`. -/
noncomputable def medianOdd (r : ℕ) (v : Fin (2 * r + 1) → ℝ) : ℝ :=
  let sets : Finset (Finset (Fin (2 * r + 1))) :=
    Finset.univ.filter fun s ↦ s.card = r + 1
  have hne : sets.Nonempty := by
    obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
      (show r + 1 ≤ (Finset.univ : Finset (Fin (2 * r + 1))).card by simp; omega)
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  sets.sup' hne fun s ↦
    if hs : s.Nonempty then s.inf' hs v else 0

/-- If at least `r + 1` of the `2 * r + 1` entries of `v` lie in `[L, U]`, then
`medianOdd r v ∈ [L, U]`. -/
theorem medianOdd_mem_Icc {r : ℕ} {v : Fin (2 * r + 1) → ℝ} {L U : ℝ}
    (hgood : r + 1 ≤ (Finset.univ.filter fun i : Fin (2 * r + 1) ↦ L ≤ v i ∧ v i ≤ U).card) :
    L ≤ medianOdd r v ∧ medianOdd r v ≤ U := by
  let T : Finset (Fin (2 * r + 1)) := Finset.univ.filter fun i ↦ L ≤ v i ∧ v i ≤ U
  let sets : Finset (Finset (Fin (2 * r + 1))) := Finset.univ.filter fun s ↦ s.card = r + 1
  constructor
  · obtain ⟨s₀, hs₀_sub, hs₀_card⟩ := Finset.exists_subset_card_eq hgood
    have hs₀_ne : s₀.Nonempty := Finset.card_pos.mp (by omega)
    have hL_le_inf : L ≤ s₀.inf' hs₀_ne v := by
      rw [Finset.le_inf'_iff]
      intro i hi
      exact (Finset.mem_filter.mp (hs₀_sub hi)).2.1
    have hs₀_mem : s₀ ∈ sets := Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, hs₀_card⟩
    unfold medianOdd
    dsimp only
    calc L ≤ s₀.inf' hs₀_ne v := hL_le_inf
      _ = (if hs : s₀.Nonempty then s₀.inf' hs v else 0) := by simp [hs₀_ne]
      _ ≤ _ := Finset.le_sup' (fun s : Finset (Fin (2 * r + 1)) ↦
            if hs : s.Nonempty then s.inf' hs v else 0) hs₀_mem
  · unfold medianOdd
    dsimp only
    rw [Finset.sup'_le_iff]
    intro s hs
    have hs_card : s.card = r + 1 := (Finset.mem_filter.mp hs).2
    have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
    simp only [hs_ne, dite_true]
    have hinter_ne : (s ∩ T).Nonempty := by
      apply Finset.card_pos.mp
      have h1 := Finset.card_union_add_card_inter s T
      have h2 : (s ∪ T).card ≤ 2 * r + 1 :=
        (Finset.card_le_univ (s ∪ T)).trans_eq (Fintype.card_fin _)
      have hT : r + 1 ≤ T.card := hgood
      omega
    obtain ⟨i, hi⟩ := hinter_ne
    have his : i ∈ s := (Finset.mem_inter.mp hi).1
    have hiT : i ∈ T := (Finset.mem_inter.mp hi).2
    exact (Finset.inf'_le v his).trans (Finset.mem_filter.mp hiT).2.2

/-- **35-copy median boosting for one-way relative-error protocols**: taking the median of 35
independent copies boosts failure probability from `1 / 3` to at most `1 / 6` (by Hoeffding's
inequality, `exp(-2) < 1 / 6`) using `35 * P.qubits` qubits. -/
theorem oneWay_boost_to_one_sixth {X Y : Type*} {d : X → Y → ℝ} {ε : ℝ}
    (P : OneWayQuantumProtocol X Y ℝ) (hP : P.Solves (RelApprox d ε) (1 / 3)) :
    ∃ Q : OneWayQuantumProtocol X Y ℝ,
      Q.qubits = 35 * P.qubits ∧ Q.Solves (RelApprox d ε) (1 / 6) := by
  -- Repeat the raw measurement protocol (whose outcome space `P.Outcome` is `Fintype`), then decode
  -- each coordinate with `P.decode y` and take `medianOdd 17`.
  let P_raw : OneWayQuantumProtocol X Y P.Outcome :=
    { qubits := P.qubits
      Outcome := P.Outcome
      state := P.state
      isDensity := P.isDensity
      measure := P.measure
      decode _ ω := ω }
  let P35 : OneWayQuantumProtocol X Y (Fin 35 → P.Outcome) :=
    OneWayQuantumProtocol.finPi (fun _ : Fin 35 ↦ P_raw)
  let Q : OneWayQuantumProtocol X Y ℝ :=
    P35.mapWithY (fun y ωs ↦ medianOdd 17 (fun i ↦ P.decode y (ωs i)))
  refine ⟨Q, ?_, ?_⟩
  · change P35.qubits = 35 * P.qubits
    simp only [P35, OneWayQuantumProtocol.qubits_finPi, P_raw, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · rw [OneWayQuantumProtocol.solves_iff]
    intro x y
    rw [OneWayQuantumProtocol.failProb_eq,
      P35.outputDist_mapWithY (fun y ωs ↦ medianOdd 17 (fun i ↦ P.decode y (ωs i))) x y,
      OneWayQuantumProtocol.outputDist_finPi (fun _ : Fin 35 ↦ P_raw) x y]
    let μ0 : PMF P.Outcome := P_raw.outputDist x y
    let μ : PMF (Fin 35 → P.Outcome) := Cslib.Probability.PMF.pi (fun _ : Fin 35 ↦ μ0)
    have hmap : ((μ.map (fun ωs ↦ medianOdd 17 (fun i ↦ P.decode y (ωs i)))).toOuterMeasure
        {z | ¬ RelApprox d ε x y z}).toReal =
        (μ.toOuterMeasure
          {ωs | ¬ RelApprox d ε x y (medianOdd 17 (fun i ↦ P.decode y (ωs i)))}).toReal := by
      congr 1; exact PMF.toOuterMeasure_map_apply _ _ _
    rw [hmap]
    classical
    let badBool (ω : P.Outcome) : Bool := !decide (RelApprox d ε x y (P.decode y ω))
    have hsub : {ωs : Fin 35 → P.Outcome |
          ¬ RelApprox d ε x y (medianOdd 17 (fun i ↦ P.decode y (ωs i)))} ⊆
        {ωs : Fin 35 → P.Outcome |
          (18 : ℝ) ≤ ∑ i : Fin 35, if badBool (ωs i) then (1 : ℝ) else 0} := by
      intro ωs hωs
      simp only [Set.mem_ofPred_eq] at hωs ⊢
      by_contra hlt
      push Not at hlt
      have hbad_le : (Finset.univ.filter fun i : Fin 35 ↦ badBool (ωs i) = true).card ≤ 17 := by
        have hsum_card : (∑ i : Fin 35, if badBool (ωs i) then (1 : ℝ) else 0) =
            ((Finset.univ.filter fun i : Fin 35 ↦ badBool (ωs i) = true).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          cases badBool (ωs i) <;> simp
        rw [hsum_card] at hlt
        have hnat : (Finset.univ.filter fun i : Fin 35 ↦ badBool (ωs i) = true).card < 18 := by
          exact_mod_cast hlt
        omega
      have hgood_ge : 18 ≤ (Finset.univ.filter fun i : Fin 35 ↦
          (1 - ε) * d x y ≤ P.decode y (ωs i) ∧ P.decode y (ωs i) ≤ (1 + ε) * d x y).card := by
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 35)))
          (p := fun i ↦ badBool (ωs i) = true)
        rw [Finset.card_univ, Fintype.card_fin] at hpart
        have hfilt : (Finset.univ.filter fun i : Fin 35 ↦ ¬ badBool (ωs i) = true) =
            (Finset.univ.filter fun i : Fin 35 ↦
              (1 - ε) * d x y ≤ P.decode y (ωs i) ∧ P.decode y (ωs i) ≤ (1 + ε) * d x y) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, badBool, Bool.not_eq_true',
            decide_eq_false_iff_not, not_not, relApprox_iff]
        rw [hfilt] at hpart
        omega
      exact hωs (relApprox_iff.mpr (medianOdd_mem_Icc hgood_ge))
    have hmean_one :
        (∑ ω : P.Outcome, (μ0 ω).toReal * (if badBool ω then (1 : ℝ) else 0)) ≤ 1 / 3 := by
      have hraw : μ0.map (P.decode y) = P.outputDist x y := by
        rw [OneWayQuantumProtocol.outputDist_eq_map_measureDensity]
        dsimp only [μ0]
        rw [OneWayQuantumProtocol.outputDist_eq_map_measureDensity]
        dsimp only [P_raw]
        rw [show (fun ω : P.Outcome ↦ ω) = id from rfl, PMF.map_id]
      have hfail := (OneWayQuantumProtocol.solves_iff _ _ _).mp hP x y
      rw [OneWayQuantumProtocol.failProb_eq, ← hraw, PMF.toOuterMeasure_map_apply,
        PMF.toOuterMeasure_apply_fintype,
        ENNReal.toReal_sum (fun ω _ ↦ by
          by_cases h : RelApprox d ε x y (P.decode y ω)
          · simp [Set.indicator, h]
          · simp [Set.indicator, h, PMF.apply_ne_top])] at hfail
      refine le_trans ?_ hfail
      refine le_of_eq (Finset.sum_congr rfl fun ω _ ↦ ?_)
      by_cases h : RelApprox d ε x y (P.decode y ω) <;> simp [badBool, Set.indicator, h]
    have hmean_sum : (∑ _i : Fin 35, ∑ ω : P.Outcome,
        (μ0 ω).toReal * (if badBool ω then (1 : ℝ) else 0)) ≤ 35 / 3 := by
      calc ∑ _i : Fin 35, ∑ ω : P.Outcome, (μ0 ω).toReal * (if badBool ω then (1 : ℝ) else 0)
          ≤ ∑ _i : Fin 35, (1 / 3 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hmean_one
        _ = 35 / 3 := by simp; ring
    have hhoeff := pi_sum_ge_mean_add_card_mul (fun _ : Fin 35 ↦ μ0)
      (fun _ ω ↦ if badBool ω then (1 : ℝ) else 0)
      (fun _ ω _ ↦ by cases badBool ω <;> norm_num) (γ := 19 / 105) (by norm_num)
    rw [Fintype.card_fin] at hhoeff
    have hsub2 : {ωs : Fin 35 → P.Outcome |
          (18 : ℝ) ≤ ∑ i : Fin 35, if badBool (ωs i) then (1 : ℝ) else 0} ⊆
        {ωs : Fin 35 → P.Outcome |
          (∑ i : Fin 35, ∑ ω : P.Outcome, (μ0 ω).toReal *
            (if badBool ω then (1 : ℝ) else 0)) + (35 : ℝ) * (19 / 105 : ℝ) ≤
            ∑ i : Fin 35, if badBool (ωs i) then (1 : ℝ) else 0} := by
      intro ωs hωs
      simp only [Set.mem_ofPred_eq] at hωs ⊢
      linarith
    have hle := (ENNReal.toReal_mono (toOuterMeasure_ne_top μ _)
      (μ.toOuterMeasure.mono (hsub.trans hsub2))).trans hhoeff
    refine hle.trans ?_
    have hexp_le : Real.exp (-2 * (35 : ℝ) * (19 / 105 : ℝ) ^ 2) ≤ Real.exp (-2) :=
      Real.exp_le_exp.mpr (by norm_num)
    have hexp2 : Real.exp (-2 : ℝ) ≤ 1 / 6 := by
      have he : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have he2 : (6 : ℝ) ≤ Real.exp 2 := by
        have hsq : (5 / 2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he.le 2
        have h2 : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [sq, ← Real.exp_add]; norm_num
        linarith
      rw [Real.exp_neg, inv_eq_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) he2
    exact hexp_le.trans hexp2

/-- **Deterministic two-query reduction (`main.tex:421-430`)**: for `0 ≤ ε < 1/4`, any integers
`x, y : ℕ`, and estimates `z₀ ≈ |x - y|`, `z₁ ≈ |x - (y + ⌊z₀ + 1/2⌋)|` within relative error `ε`,
`z₀ < z₁` holds if and only if `x < y`. -/
theorem gt_iff_two_mod_queries {x y : ℕ} {ε z₀ z₁ : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 4)
    (hz₀ : (1 - ε) * |(x : ℝ) - (y : ℝ)| ≤ z₀ ∧ z₀ ≤ (1 + ε) * |(x : ℝ) - (y : ℝ)|)
    (hz₁ : (1 - ε) * |(x : ℝ) - ((y + Nat.floor (z₀ + 1 / 2) : ℕ) : ℝ)| ≤ z₁ ∧
      z₁ ≤ (1 + ε) * |(x : ℝ) - ((y + Nat.floor (z₀ + 1 / 2) : ℕ) : ℝ)|) :
    decide (¬ (z₀ < z₁)) = decide (y ≤ x) := by
  set r₀ : ℕ := Nat.floor (z₀ + 1 / 2)
  have hz₀_nn : 0 ≤ z₀ := le_trans (mul_nonneg (by linarith) (abs_nonneg _)) hz₀.1
  have hr₀_lo : z₀ - 1 / 2 < (r₀ : ℝ) := by
    have := Nat.lt_floor_add_one (z₀ + 1 / 2)
    linarith
  have hr₀_hi : (r₀ : ℝ) ≤ z₀ + 1 / 2 := Nat.floor_le (by linarith)
  have hcast : ((y + r₀ : ℕ) : ℝ) = (y : ℝ) + (r₀ : ℝ) := Nat.cast_add y r₀
  rw [hcast] at hz₁
  by_cases hxy : y ≤ x
  · suffices hle : z₁ ≤ z₀ by simp [hxy, not_lt.mpr hle]
    set d : ℕ := x - y
    have hdR : (x : ℝ) - (y : ℝ) = (d : ℝ) := by
      have : (y : ℝ) + (d : ℝ) = (x : ℝ) := by exact_mod_cast Nat.add_sub_cancel' hxy
      linarith
    have habs : |(x : ℝ) - (y : ℝ)| = (d : ℝ) := by rw [hdR, abs_of_nonneg (Nat.cast_nonneg d)]
    rw [habs] at hz₀
    have hdiff_eq : (x : ℝ) - ((y : ℝ) + (r₀ : ℝ)) = (d : ℝ) - (r₀ : ℝ) := by linarith
    rw [hdiff_eq] at hz₁
    rcases lt_or_ge d 3 with hd_lt3 | hd_ge3
    · interval_cases d
      · have hz0 : z₀ = 0 := by simp at hz₀; linarith
        have hr0 : r₀ = 0 := by
          dsimp only [r₀]; rw [hz0, zero_add]; exact Nat.floor_eq_zero.mpr (by norm_num)
        simp only [Nat.cast_zero, hr0, sub_zero, abs_zero, mul_zero] at hz₁; linarith
      · have hr1 : r₀ = 1 := (Nat.floor_eq_iff (by linarith)).mpr
          (by simp only [Nat.cast_one] at hz₀ ⊢; constructor <;> linarith)
        simp only [Nat.cast_one, hr1, sub_self, abs_zero, mul_zero] at hz₁; linarith
      · have hr2 : r₀ = 2 := (Nat.floor_eq_iff (by linarith)).mpr
          (by simp only [Nat.cast_ofNat] at hz₀ ⊢; constructor <;> linarith)
        simp only [Nat.cast_ofNat, hr2, sub_self, abs_zero, mul_zero] at hz₁; linarith
    · have hdR3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge3
      have hdist_r : |(d : ℝ) - (r₀ : ℝ)| ≤ ε * (d : ℝ) + 1 / 2 := by
        rw [abs_le]; constructor <;> linarith
      have hz1_ub : z₁ ≤ (1 + ε) * (ε * (d : ℝ) + 1 / 2) :=
        hz₁.2.trans (mul_le_mul_of_nonneg_left hdist_r (by linarith))
      nlinarith
  · have hlt_nat : x < y := Nat.lt_of_not_ge hxy
    suffices hlt : z₀ < z₁ by simp [hxy, hlt]
    set d : ℕ := y - x
    have hd_pos : 1 ≤ d := by omega
    have hdR : (y : ℝ) - (x : ℝ) = (d : ℝ) := by
      have : (x : ℝ) + (d : ℝ) = (y : ℝ) := by exact_mod_cast Nat.add_sub_cancel' hlt_nat.le
      linarith
    have habs : |(x : ℝ) - (y : ℝ)| = (d : ℝ) := by
      rw [abs_sub_comm, hdR, abs_of_nonneg (Nat.cast_nonneg d)]
    rw [habs] at hz₀
    have hdiff_eq : |(x : ℝ) - ((y : ℝ) + (r₀ : ℝ))| = (d : ℝ) + (r₀ : ℝ) := by
      have hneg : (x : ℝ) - ((y : ℝ) + (r₀ : ℝ)) = -((d : ℝ) + (r₀ : ℝ)) := by linarith
      rw [hneg, abs_neg, abs_of_nonneg (by positivity)]
    rw [hdiff_eq] at hz₁
    rcases lt_or_ge d 2 with hd_lt2 | hd_ge2
    · have hd1 : d = 1 := by omega
      rw [hd1] at hz₀ hz₁
      have hr1 : r₀ = 1 := by
        dsimp only [r₀]
        apply (Nat.floor_eq_iff (by linarith)).mpr
        simp only [Nat.cast_one] at hz₀ ⊢
        constructor <;> linarith
      simp only [Nat.cast_one, hr1] at hz₀ hz₁
      nlinarith
    · have hdR2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge2
      have hstep : (1 - ε) * ((d : ℝ) + (z₀ - 1 / 2)) < z₁ := by
        have h1 : (1 - ε) * ((d : ℝ) + (z₀ - 1 / 2)) < (1 - ε) * ((d : ℝ) + (r₀ : ℝ)) :=
          mul_lt_mul_of_pos_left (by linarith) (by linarith)
        linarith
      nlinarith

/-- **Lemma 5 (explicit reduction, `main.tex:413-432`)**: for every `m : ℕ`
and `0 ≤ ε < 1 / 4`, any one-way quantum protocol for `MOD_{ε, m + 2}` with failure probability
`≤ 1 / 3` induces a one-way quantum protocol for `GT_m` with failure probability `≤ 1 / 3` using
at most `70` times as many qubits (`2` adaptive queries of a `35`-copy median-boosted protocol). -/
theorem lemma5_gt_le_mod (m : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 4)
    (P : OneWayQuantumProtocol (Fin (2 ^ (m + 2))) (Fin (2 ^ (m + 2))) ℝ)
    (hP : P.Solves (ModApprox (m + 2) ε) (1 / 3)) :
    ∃ Q : OneWayQuantumProtocol (Fin (2 ^ m)) (Fin (2 ^ m)) Bool,
      Q.qubits = 70 * P.qubits ∧ Q.Solves (GreaterThanRel m) (1 / 3) := by
  have hP_rel : P.Solves (RelApprox (fun x y : Fin (2 ^ (m + 2)) ↦
      |(x.val : ℝ) - (y.val : ℝ)|) ε) (1 / 3) := by
    have heq : RelApprox (fun x y : Fin (2 ^ (m + 2)) ↦ |(x.val : ℝ) - (y.val : ℝ)|) ε =
        ModApprox (m + 2) ε := by
      funext x y z; exact propext (relApprox_iff.trans modApprox_iff.symm)
    rwa [heq]
  obtain ⟨P6, hP6_q, hP6_sol⟩ := oneWay_boost_to_one_sixth P hP_rel
  let embed (x : Fin (2 ^ m)) : Fin (2 ^ (m + 2)) :=
    ⟨x.val, by have := x.isLt; rw [pow_add]; omega⟩
  let P6_in : OneWayQuantumProtocol (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ := P6.comap embed embed
  let P6_sec : OneWayQuantumProtocol (Fin (2 ^ m)) (Fin (2 ^ (m + 2))) ℝ := P6.comap embed id
  let nextY (y : Fin (2 ^ m)) (z₀ : ℝ) : Fin (2 ^ (m + 2)) :=
    let t := y.val + Nat.floor (z₀ + 1 / 2)
    if h : t < 2 ^ (m + 2) then ⟨t, h⟩ else ⟨0, by positivity⟩
  let Q : OneWayQuantumProtocol (Fin (2 ^ m)) (Fin (2 ^ m)) Bool :=
    (P6_in.adaptiveSeq P6_sec nextY).map (fun p ↦ decide (¬ (p.1 < p.2)))
  refine ⟨Q, ?_, ?_⟩
  · simp only [Q, OneWayQuantumProtocol.qubits_map, OneWayQuantumProtocol.qubits_adaptiveSeq,
      P6_in, P6_sec, OneWayQuantumProtocol.qubits_comap, hP6_q]
    omega
  · rw [OneWayQuantumProtocol.solves_iff]
    intro x y
    rw [OneWayQuantumProtocol.failProb_eq]
    simp only [Q, OneWayQuantumProtocol.outputDist_map,
      OneWayQuantumProtocol.outputDist_adaptiveSeq]
    let μ₁ := P6_in.outputDist x y
    let μ₂ (z₀ : ℝ) := P6_sec.outputDist x (nextY y z₀)
    let joint := μ₁.bind fun z₀ ↦ (μ₂ z₀).map fun z₁ ↦ (z₀, z₁)
    have hmap : ((joint.map (fun p ↦ decide (¬ (p.1 < p.2)))).toOuterMeasure
        {b | ¬ GreaterThanRel m x y b}).toReal =
        (joint.toOuterMeasure
          {p | ¬ GreaterThanRel m x y (decide (¬ (p.1 < p.2)))}).toReal := by
      congr 1; exact PMF.toOuterMeasure_map_apply _ _ _
    rw [hmap]
    let bad1 : Set (ℝ × ℝ) := {p | ¬ ModApprox (m + 2) ε (embed x) (embed y) p.1}
    let bad2 : Set (ℝ × ℝ) :=
      {p | ModApprox (m + 2) ε (embed x) (embed y) p.1 ∧
        ¬ ModApprox (m + 2) ε (embed x) (nextY y p.1) p.2}
    have hsub : {p : ℝ × ℝ | ¬ GreaterThanRel m x y (decide (¬ (p.1 < p.2)))} ⊆ bad1 ∪ bad2 := by
      intro ⟨z₀, z₁⟩ hp
      simp only [Set.mem_ofPred_eq, Set.mem_union, bad1, bad2] at hp ⊢
      by_cases h1 : ModApprox (m + 2) ε (embed x) (embed y) z₀
      · right
        refine ⟨h1, fun h2 ↦ hp ?_⟩
        have hz₀ := modApprox_iff.mp h1
        have hz₁ := modApprox_iff.mp h2
        have hlt_bound : y.val + Nat.floor (z₀ + 1 / 2) < 2 ^ (m + 2) := by
          have hxlt : (x.val : ℝ) < (2 ^ m : ℕ) := by exact_mod_cast x.isLt
          have hylt : (y.val : ℝ) < (2 ^ m : ℕ) := by exact_mod_cast y.isLt
          have habs_lt : |(x.val : ℝ) - (y.val : ℝ)| < (2 ^ m : ℕ) := by
            rw [abs_lt]
            constructor <;>
              linarith [Nat.cast_nonneg (α := ℝ) x.val, Nat.cast_nonneg (α := ℝ) y.val]
          have hz₀_ub : z₀ < (5 / 4 : ℝ) * (2 ^ m : ℕ) := by
            have : (1 + ε) * |(x.val : ℝ) - (y.val : ℝ)| ≤
                (5 / 4 : ℝ) * |(x.val : ℝ) - (y.val : ℝ)| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
            nlinarith
          have hr_lt : (Nat.floor (z₀ + 1 / 2) : ℝ) ≤ z₀ + 1 / 2 :=
            Nat.floor_le (by
              have : 0 ≤ z₀ := le_trans (mul_nonneg (by linarith) (abs_nonneg _)) hz₀.1
              linarith)
          have hpow4 : ((2 ^ (m + 2) : ℕ) : ℝ) = 4 * ((2 ^ m : ℕ) : ℝ) := by
            rw [pow_add]; push_cast; ring
          have h2m_ge1 : (1 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
          have hsumR : ((y.val + Nat.floor (z₀ + 1 / 2) : ℕ) : ℝ) < ((2 ^ (m + 2) : ℕ) : ℝ) := by
            rw [Nat.cast_add, hpow4]; linarith
          exact_mod_cast hsumR
        have hnext_val : (nextY y z₀).val = y.val + Nat.floor (z₀ + 1 / 2) := by
          simp only [nextY, hlt_bound, dite_true]
        rw [hnext_val] at hz₁
        rw [greaterThanRel_iff]
        exact gt_iff_two_mod_queries hε0 hε hz₀ hz₁
      · exact Or.inl h1
    have hunion : joint.toOuterMeasure {p | ¬ GreaterThanRel m x y (decide (¬ (p.1 < p.2)))} ≤
        joint.toOuterMeasure bad1 + joint.toOuterMeasure bad2 := by
      have h1 : joint.toOuterMeasure {p | ¬ GreaterThanRel m x y (decide (¬ (p.1 < p.2)))} ≤
          joint.toOuterMeasure (bad1 ∪ bad2) := joint.toOuterMeasure.mono hsub
      exact h1.trans (MeasureTheory.measure_union_le bad1 bad2)
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _, toOuterMeasure_ne_top _ _⟩) hunion
    rw [ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)] at hreal
    refine hreal.trans ?_
    have hbound1 : (joint.toOuterMeasure bad1).toReal ≤ 1 / 6 := by
      have hfst : joint.map Prod.fst = μ₁ := by
        ext z₀
        simp only [joint, PMF.map_bind, PMF.map_comp]
        have hc (a : ℝ) : ((μ₂ a).map (Prod.fst ∘ fun z₁ ↦ (a, z₁))) = PMF.pure a := by
          ext c
          rw [PMF.map_apply, PMF.pure_apply]
          by_cases hca : c = a
          · subst hca; simp
          · simp [hca]
        simp_rw [hc, PMF.bind_pure]
      have hm1 : joint.toOuterMeasure bad1 =
          μ₁.toOuterMeasure {z₀ | ¬ ModApprox (m + 2) ε (embed x) (embed y) z₀} := by
        rw [← hfst, PMF.toOuterMeasure_map_apply]; rfl
      rw [hm1]
      have h1 := (OneWayQuantumProtocol.solves_iff _ _ _).mp hP6_sol (embed x) (embed y)
      rw [OneWayQuantumProtocol.failProb_eq] at h1
      have heq_set : {z₀ | ¬ ModApprox (m + 2) ε (embed x) (embed y) z₀} =
          {z₀ | ¬ RelApprox (fun a b : Fin (2 ^ (m + 2)) ↦ |(a.val : ℝ) - (b.val : ℝ)|) ε
            (embed x) (embed y) z₀} := by
        ext z₀; simp only [Set.mem_ofPred_eq, modApprox_iff, relApprox_iff]
      rw [heq_set]
      simpa only [μ₁, P6_in, OneWayQuantumProtocol.outputDist_comap] using h1
    have hbound2 : (joint.toOuterMeasure bad2).toReal ≤ 1 / 6 := by
      have hle_enn : joint.toOuterMeasure bad2 ≤ ENNReal.ofReal (1 / 6) := by
        rw [PMF.toOuterMeasure_apply]
        have hstep : (∑' p : ℝ × ℝ, bad2.indicator joint p) ≤
            ∑' z₀ : ℝ, μ₁ z₀ *
              (μ₂ z₀).toOuterMeasure {z₁ | ¬ ModApprox (m + 2) ε (embed x) (nextY y z₀) z₁} := by
          rw [tsum_prod']
          refine tsum_le_tsum fun z₀ ↦ ?_
          rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
          refine tsum_le_tsum fun z₁ ↦ ?_
          by_cases hp : (z₀, z₁) ∈ bad2
          · have h2 : z₁ ∈ {z₁ | ¬ ModApprox (m + 2) ε (embed x) (nextY y z₀) z₁} := hp.2
            simp only [Set.indicator, hp, h2, ite_true, joint, bind_map_pair_apply, le_refl]
          · simp only [Set.indicator, hp, ite_false, zero_le]
        refine hstep.trans ?_
        have hpoint : ∀ z₀ : ℝ,
            (μ₂ z₀).toOuterMeasure {z₁ | ¬ ModApprox (m + 2) ε (embed x) (nextY y z₀) z₁} ≤
              ENNReal.ofReal (1 / 6) := by
          intro z₀
          have h2 := (OneWayQuantumProtocol.solves_iff _ _ _).mp hP6_sol (embed x) (nextY y z₀)
          rw [OneWayQuantumProtocol.failProb_eq] at h2
          have heq_set : {z₁ | ¬ ModApprox (m + 2) ε (embed x) (nextY y z₀) z₁} =
              {z₁ | ¬ RelApprox (fun a b : Fin (2 ^ (m + 2)) ↦ |(a.val : ℝ) - (b.val : ℝ)|) ε
                (embed x) (nextY y z₀) z₁} := by
            ext z₁; simp only [Set.mem_ofPred_eq, modApprox_iff, relApprox_iff]
          rw [heq_set]
          have h2' : ((μ₂ z₀).toOuterMeasure
              {z₁ | ¬ RelApprox (fun a b : Fin (2 ^ (m + 2)) ↦ |(a.val : ℝ) - (b.val : ℝ)|) ε
                (embed x) (nextY y z₀) z₁}).toReal ≤ 1 / 6 := by
            simpa only [μ₂, P6_sec, OneWayQuantumProtocol.outputDist_comap, id_eq] using h2
          rw [← ENNReal.ofReal_toReal (toOuterMeasure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal h2'
        calc ∑' z₀ : ℝ, μ₁ z₀ *
              (μ₂ z₀).toOuterMeasure {z₁ | ¬ ModApprox (m + 2) ε (embed x) (nextY y z₀) z₁}
            ≤ ∑' z₀ : ℝ, μ₁ z₀ * ENNReal.ofReal (1 / 6) :=
              tsum_le_tsum fun z₀ ↦ mul_le_mul_right (hpoint z₀) (μ₁ z₀)
          _ = (∑' z₀ : ℝ, μ₁ z₀) * ENNReal.ofReal (1 / 6) := ENNReal.tsum_mul_right
          _ = ENNReal.ofReal (1 / 6) := by rw [μ₁.tsum_coe, one_mul]
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
      simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 6)] using this
    linarith

/-- Helper: reindex a `ModApprox a ε` protocol along an arithmetic equality `b + 2 = a`. -/
private theorem modApprox_qubits_ge_of_eq {a b : ℕ} (hab : b + 2 = a) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 4)
    (P : OneWayQuantumProtocol (Fin (2 ^ a)) (Fin (2 ^ a)) ℝ)
    (hP : P.Solves (ModApprox a ε) (1 / 3)) :
    (b : ℝ) * gtHolevoConst ≤ 70 * (P.qubits : ℝ) := by
  let castFin : Fin (2 ^ (b + 2)) → Fin (2 ^ a) := Fin.cast (congrArg (2 ^ ·) hab)
  let P' : OneWayQuantumProtocol (Fin (2 ^ (b + 2))) (Fin (2 ^ (b + 2))) ℝ :=
    P.comap castFin castFin
  have hP'_sol : P'.Solves (ModApprox (b + 2) ε) (1 / 3) := by
    rw [OneWayQuantumProtocol.solves_iff]
    intro x y
    rw [OneWayQuantumProtocol.failProb_eq, OneWayQuantumProtocol.outputDist_comap]
    have hset : {z : ℝ | ¬ ModApprox (b + 2) ε x y z} =
        {z : ℝ | ¬ ModApprox a ε (castFin x) (castFin y) z} := by
      ext z; simp only [Set.mem_ofPred_eq, modApprox_iff, castFin, Fin.val_cast]
    rw [hset, ← OneWayQuantumProtocol.failProb_eq]
    exact (OneWayQuantumProtocol.solves_iff _ _ _).mp hP (castFin x) (castFin y)
  obtain ⟨Q, hQq, hQsol⟩ := lemma5_gt_le_mod b hε0 hε P' hP'_sol
  have hlb := greaterThan_oneWay_qubits_ge b Q hQsol
  have hq : (Q.qubits : ℝ) = 70 * (P.qubits : ℝ) := by
    rw [hQq]; simp only [P', OneWayQuantumProtocol.qubits_comap]; push_cast; ring
  linarith

/-- **Lemma 5 (same-size complexity inequality, `main.tex:413-417`)**:
There exists a universal constant `C > 0` such that for all `m ≥ 3` and all `0 ≤ ε < 1 / 4`,
`Q¹(GT_m) ≤ C * Q¹(MOD_{ε, m})`. -/
theorem lemma5_gt_le_mod_same_size :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ), 3 ≤ m → ∀ {ε : ℝ}, 0 ≤ ε → ε < 1 / 4 →
        (oneWayQuantumCC (GreaterThanRel m) (1 / 3) : ℝ) ≤
          C * (oneWayQuantumCC (ModApprox m ε) (1 / 3) : ℝ) := by
  refine ⟨210 / gtHolevoConst, div_pos (by norm_num) gtHolevoConst_pos, fun m hm ε hε0 hε ↦ ?_⟩
  have hEx : ∃ P : OneWayQuantumProtocol (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ,
      P.Solves (ModApprox m ε) (1 / 3) := by
    refine ⟨classicalOneWayProtocol m (fun x y ↦ |(x.val : ℝ) - (y.val : ℝ)|), ?_⟩
    rw [OneWayQuantumProtocol.solves_iff]
    intro x y
    rw [OneWayQuantumProtocol.failProb_eq, outputDist_classicalOneWayProtocol,
      PMF.toOuterMeasure_pure_apply]
    have hgood : ModApprox m ε x y |(x.val : ℝ) - (y.val : ℝ)| := by
      rw [modApprox_iff]
      have hnn : 0 ≤ |(x.val : ℝ) - (y.val : ℝ)| := abs_nonneg _
      constructor <;> nlinarith
    simp [hgood]
  let k : ℕ := Nat.ceil ((m : ℝ) * gtHolevoConst / 210)
  have hle_cc : k ≤ oneWayQuantumCC (ModApprox m ε) (1 / 3) := by
    refine le_oneWayQuantumCC hEx fun P hP ↦ Nat.ceil_le.mpr ?_
    have hlb := modApprox_qubits_ge_of_eq (by omega : m - 2 + 2 = m) hε0 hε P hP
    have hm3 : (m : ℝ) ≤ 3 * ((m - 2 : ℕ) : ℝ) := by
      have : m ≤ 3 * (m - 2) := by omega
      exact_mod_cast this
    have hpos := gtHolevoConst_pos
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 210)]
    nlinarith
  have hgt_ub : (oneWayQuantumCC (GreaterThanRel m) (1 / 3) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast oneWayQuantumCC_greaterThan_le m
  have hk_le : (m : ℝ) * gtHolevoConst / 210 ≤ (oneWayQuantumCC (ModApprox m ε) (1 / 3) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hle_cc)
  have hpos := gtHolevoConst_pos
  have hmul : (m : ℝ) * gtHolevoConst ≤ 210 * (oneWayQuantumCC (ModApprox m ε) (1 / 3) : ℝ) := by
    linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 210)).mp hk_le]
  have hdiv : (m : ℝ) ≤ 210 / gtHolevoConst * (oneWayQuantumCC (ModApprox m ε) (1 / 3) : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    exact hmul
  exact hgt_ub.trans hdiv

/-! ### Part C: Isometric path embedding and Theorems 3 & 6 -/

/-- Upper bound on graph distance between two vertices visited by any walk `p`. -/
private theorem dist_getVert_le_sub {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (a b : ℕ), a ≤ b → b ≤ p.length →
      G.dist (p.getVert a) (p.getVert b) ≤ b - a := by
  intro u v p
  induction p with
  | nil =>
    intro a b hab hb
    simp only [SimpleGraph.Walk.length_nil] at hb
    have ha : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha hb0
    simp
  | @cons x y z hxy p ih =>
    intro a b hab hb
    simp only [SimpleGraph.Walk.length_cons] at hb
    cases a with
    | zero =>
      cases b with
      | zero => simp
      | succ b =>
        simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ]
        have hstep := ih 0 b (Nat.zero_le b) (by omega)
        simp only [SimpleGraph.Walk.getVert_zero, Nat.sub_zero] at hstep
        have hreach : G.Reachable x y := hxy.reachable
        have htri := hreach.dist_triangle_left (p.getVert b)
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hxy] at htri
        omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        simp only [SimpleGraph.Walk.getVert_cons_succ, Nat.add_sub_add_right]
        exact ih a b (by omega) (by omega)

/-- **Isometric shortest-path embedding (`main.tex:433-435`)**: every connected graph `G`
contains an isometric path of length `G.diam`, i.e., `φ : Fin (G.diam + 1) → V` with
`G.dist (φ i) (φ j) = |i - j|` for all `i, j`. -/
theorem exists_isometric_path_of_diam {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) :
    ∃ φ : Fin (G.diam + 1) → V,
      ∀ i j : Fin (G.diam + 1), G.dist (φ i) (φ j) = Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hlen⟩ := hconn.exists_walk_length_eq_dist u v
  refine ⟨fun i ↦ p.getVert i.val, fun i j ↦ ?_⟩
  wlog hij : i.val ≤ j.val generalizing i j
  · rw [SimpleGraph.dist_comm, this j i (by omega)]
    omega
  have hp_len : p.length = G.diam := hlen.trans huv
  have h_ub : G.dist (p.getVert i.val) (p.getVert j.val) ≤ j.val - i.val :=
    dist_getVert_le_sub p i.val j.val hij (by omega)
  have h_left : G.dist u (p.getVert i.val) ≤ i.val := by
    have := dist_getVert_le_sub p 0 i.val (Nat.zero_le _) (by omega)
    simpa only [SimpleGraph.Walk.getVert_zero, Nat.sub_zero] using this
  have h_right : G.dist (p.getVert j.val) v ≤ G.diam - j.val := by
    have h1 := dist_getVert_le_sub p j.val p.length (by omega) le_rfl
    rw [SimpleGraph.Walk.getVert_length, hp_len] at h1
    exact h1
  have htri1 := hconn.dist_triangle (u := u) (v := p.getVert i.val) (w := v)
  have htri2 := hconn.dist_triangle (u := p.getVert i.val) (v := p.getVert j.val) (w := v)
  have h_lb : j.val - i.val ≤ G.dist (p.getVert i.val) (p.getVert j.val) := by omega
  have heq : G.dist (p.getVert i.val) (p.getVert j.val) = j.val - i.val := le_antisymm h_ub h_lb
  rw [heq]
  omega

/-- **Theorems 3 & 6 (`\label{thm:lb}`, `main.tex:110-113, 438-443`)**:
There exists a universal constant `c > 0` such that for every connected graph `G` with
`7 ≤ G.diam` and every `0 ≤ ε < 1 / 4`, every one-way quantum communication protocol solving
`GraphDistApprox G ε` (`DIS_ε[G]`) with failure probability at most `1 / 3` must transmit at least
`c * Real.log (G.diam : ℝ)` qubits. -/
theorem thm_lb :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type*} (G : SimpleGraph V),
        G.Connected → 7 ≤ G.diam →
        ∀ {ε : ℝ}, 0 ≤ ε → ε < 1 / 4 →
          ∀ P : OneWayQuantumProtocol V V ℝ,
            P.Solves (GraphDistApprox G ε) (1 / 3) →
            c * Real.log (G.diam : ℝ) ≤ (P.qubits : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨gtHolevoConst / (280 * Real.log 2),
    div_pos gtHolevoConst_pos (by positivity),
    fun {V} G hconn hdiam ε hε0 hε P hP ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := exists_isometric_path_of_diam hconn
  let m : ℕ := Nat.log 2 (G.diam + 1)
  have hm_ge3 : 3 ≤ m := by
    have h8 : 2 ^ 3 ≤ G.diam + 1 := by omega
    exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h8
  have h2m_le : 2 ^ m ≤ G.diam + 1 := Nat.pow_log_le_self 2 (by omega)
  have hdiam_lt : G.diam + 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (G.diam + 1)
  let emb (x : Fin (2 ^ m)) : V := φ ⟨x.val, by omega⟩
  have hdist_emb (x y : Fin (2 ^ m)) :
      (G.dist (emb x) (emb y) : ℝ) = |(x.val : ℝ) - (y.val : ℝ)| := by
    dsimp only [emb]
    rw [hφ]
    rcases le_total x.val y.val with h | h
    · have hnat : Int.natAbs ((x.val : ℤ) - (y.val : ℤ)) = y.val - x.val := by omega
      rw [hnat, Nat.cast_sub h, abs_of_nonpos (by
        have : (x.val : ℝ) ≤ (y.val : ℝ) := by exact_mod_cast h
        linarith)]
      ring
    · have hnat : Int.natAbs ((x.val : ℤ) - (y.val : ℤ)) = x.val - y.val := by omega
      rw [hnat, Nat.cast_sub h, abs_of_nonneg (by
        have : (y.val : ℝ) ≤ (x.val : ℝ) := by exact_mod_cast h
        linarith)]
  let P_mod : OneWayQuantumProtocol (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ := P.comap emb emb
  have hP_mod_sol : P_mod.Solves (ModApprox m ε) (1 / 3) := by
    rw [OneWayQuantumProtocol.solves_iff]
    intro x y
    rw [OneWayQuantumProtocol.failProb_eq, OneWayQuantumProtocol.outputDist_comap]
    have hset : {z : ℝ | ¬ ModApprox m ε x y z} =
        {z : ℝ | ¬ GraphDistApprox G ε (emb x) (emb y) z} := by
      ext z
      simp only [Set.mem_ofPred_eq, modApprox_iff, graphDistApprox_iff, hdist_emb]
    rw [hset, ← OneWayQuantumProtocol.failProb_eq]
    exact (OneWayQuantumProtocol.solves_iff _ _ _).mp hP (emb x) (emb y)
  have hgt_lb := modApprox_qubits_ge_of_eq (by omega : m - 2 + 2 = m) hε0 hε P_mod hP_mod_sol
  simp only [P_mod, OneWayQuantumProtocol.qubits_comap] at hgt_lb
  have hlog_lt : Real.log (G.diam : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * Real.log 2 := by
    have hltR : (G.diam : ℝ) < (2 : ℝ) ^ (m + 1) := by
      exact_mod_cast (by omega : G.diam < 2 ^ (m + 1))
    calc Real.log (G.diam : ℝ)
        ≤ Real.log ((2 : ℝ) ^ (m + 1)) := Real.log_le_log (by positivity) hltR.le
      _ = ((m + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
  have hm4 : ((m + 1 : ℕ) : ℝ) ≤ 4 * ((m - 2 : ℕ) : ℝ) := by
    have : m + 1 ≤ 4 * (m - 2) := by omega
    exact_mod_cast this
  have hlog_le : Real.log (G.diam : ℝ) ≤ 4 * ((m - 2 : ℕ) : ℝ) * Real.log 2 := by
    calc Real.log (G.diam : ℝ)
        ≤ ((m + 1 : ℕ) : ℝ) * Real.log 2 := hlog_lt
      _ ≤ (4 * ((m - 2 : ℕ) : ℝ)) * Real.log 2 := mul_le_mul_of_nonneg_right hm4 hlog2.le
      _ = 4 * ((m - 2 : ℕ) : ℝ) * Real.log 2 := by ring
  have hmul_div : gtHolevoConst / (280 * Real.log 2) * Real.log (G.diam : ℝ) ≤
      ((m - 2 : ℕ) : ℝ) * gtHolevoConst / 70 := by
    have h1 := mul_le_mul_of_nonneg_left hlog_le
      (div_nonneg gtHolevoConst_pos.le (by positivity : (0 : ℝ) ≤ 280 * Real.log 2))
    have h2 : gtHolevoConst / (280 * Real.log 2) * (4 * ((m - 2 : ℕ) : ℝ) * Real.log 2) =
        ((m - 2 : ℕ) : ℝ) * gtHolevoConst / 70 := by
      field_simp [hlog2.ne']; ring
    linarith
  have h70 : ((m - 2 : ℕ) : ℝ) * gtHolevoConst / 70 ≤ (P.qubits : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 70)]
    linarith
  exact hmul_div.trans h70

/-- **SMP corollary of Theorem 3 (`main.tex:115, 444`)**: every quantum SMP protocol solving
`GraphDistApprox G ε` (`0 ≤ ε < 1 / 4`, error `≤ 1 / 3`) transmits `Ω(log diam(G))` qubits. -/
theorem thm_lb_smp :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type*} (G : SimpleGraph V),
        G.Connected → 7 ≤ G.diam →
        ∀ {ε : ℝ}, 0 ≤ ε → ε < 1 / 4 →
          ∀ P : QuantumSMPProtocol V V ℝ,
            P.Solves (GraphDistApprox G ε) (1 / 3) →
            c * Real.log (G.diam : ℝ) ≤ (P.totalQubits : ℝ) := by
  obtain ⟨c, hc, hlb⟩ := thm_lb
  refine ⟨c, hc, fun G hconn hdiam ε hε0 hε P hP ↦ ?_⟩
  have h1 := hlb G hconn hdiam hε0 hε P.toOneWay hP.toOneWay
  have h2 : (P.toOneWay.qubits : ℝ) ≤ (P.totalQubits : ℝ) := by
    simp only [QuantumSMPProtocol.qubits_toOneWay, QuantumSMPProtocol.totalQubits_eq]
    exact_mod_cast Nat.le_add_right P.qubitsA P.qubitsB
  exact h1.trans h2

/-! ### Section 4 `Ω(k)` lower bound in dimension `1` (`main.tex:457`) -/

/-- Binary encoding of an unsigned `(k - 1)`-bit integer `x < 2 ^ (k - 1)` into a nonnegative
`k`-bit signed binary fraction `Fin k → Bool` (`sign = false`, MSB at index `1`). -/
private def natToSignedFrac (k : ℕ) (x : Fin (2 ^ (k - 1))) : Fin k → Bool :=
  fun i ↦
    if i.val = 0 then false
    else Nat.testBit x.val (k - 1 - i.val)

/-- Exact decoded value `decodeSignedFrac k (natToSignedFrac k x) = x / 2 ^ (k - 1)`. -/
private theorem decodeSignedFrac_natToSignedFrac {k : ℕ} (hk : 1 ≤ k) (x : Fin (2 ^ (k - 1))) :
    decodeSignedFrac k (natToSignedFrac k x) = (x.val : ℝ) / (2 : ℝ) ^ (k - 1) := by
  have hk0 : 0 < k := by omega
  rw [decodeSignedFrac_of_pos hk0]
  simp only [natToSignedFrac, ite_true, Bool.false_eq_true, ite_false]
  have hstep : ∀ (n m : ℕ), m < 2 ^ n →
      (∑ j : Fin n, if Nat.testBit m (n - 1 - j.val) then 2 ^ (n - 1 - j.val) else 0) = m := by
    intro n
    induction n with
    | zero => intro m hm; simp at hm ⊢; omega
    | succ n ih =>
      intro m hm
      rw [Fin.sum_univ_castSucc]
      have hlast : n + 1 - 1 - n = 0 := by omega
      simp only [Fin.val_last, hlast, pow_zero, Fin.val_castSucc]
      have hhead : (∑ i : Fin n, if Nat.testBit m (n + 1 - 1 - i.val) then
          2 ^ (n + 1 - 1 - i.val) else 0) =
          2 * ∑ i : Fin n, if Nat.testBit (m / 2) (n - 1 - i.val) then
            2 ^ (n - 1 - i.val) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hidx : n + 1 - 1 - i.val = (n - 1 - i.val) + 1 := by omega
        rw [hidx, Nat.testBit_succ, pow_succ']
        split_ifs <;> simp
      rw [hhead, ih (m / 2) (by rw [pow_succ'] at hm; omega)]
      have hbit0 : (if Nat.testBit m 0 then 1 else 0) = m % 2 := by
        rw [Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
      rw [hbit0]
      omega
  have hnat := hstep (k - 1) x.val x.isLt
  have hsum_eq : (∑ j : Fin (k - 1),
      (if (if j.val + 1 = 0 then false else Nat.testBit x.val (k - 1 - (j.val + 1))) = true
        then (1 : ℝ) else 0) * (2 : ℝ) ^ (-((j.val + 1 : ℕ) : ℤ))) =
      ((∑ j : Fin (k - 1),
        if Nat.testBit x.val ((k - 1) - 1 - j.val) then 2 ^ ((k - 1) - 1 - j.val) else 0 : ℕ) : ℝ) /
        (2 : ℝ) ^ (k - 1) := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hidx : k - 1 - (j.val + 1) = (k - 1) - 1 - j.val := by omega
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, hidx]
    split_ifs
    · rw [one_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_natCast,
        ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    · simp
  rw [hsum_eq, hnat]

/-- **Section 4 `Ω(k)` lower bound (`main.tex:457`)**: even for 1-dimensional vectors (`n = 1`),
approximating `‖x - y‖₁` on `k`-bit signed binary fractions (`k ≥ 4`) up to relative error
`0 ≤ ε < 1 / 4` with failure probability `≤ 1 / 3` requires `Ω(k)` qubits in the one-way (hence
also SMP) quantum communication model. -/
theorem l1Vec_dim_one_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ (k : ℕ), 4 ≤ k → ∀ {ε : ℝ}, 0 ≤ ε → ε < 1 / 4 →
        ∀ P : OneWayQuantumProtocol (Fin 1 → Fin k → Bool) (Fin 1 → Fin k → Bool) ℝ,
          P.Solves (L1VecApprox 1 k ε) (1 / 3) →
          c * (k : ℝ) ≤ (P.qubits : ℝ) := by
  refine ⟨gtHolevoConst / 280, div_pos gtHolevoConst_pos (by norm_num),
    fun k hk ε hε0 hε P hP ↦ ?_⟩
  have hk1 : 1 ≤ k := by omega
  let enc (x : Fin (2 ^ (k - 1))) : Fin 1 → Fin k → Bool := fun _ ↦ natToSignedFrac k x
  let scale : ℝ := (2 : ℝ) ^ (k - 1)
  have hscale_pos : 0 < scale := by positivity
  have hdist (x y : Fin (2 ^ (k - 1))) :
      l1VecDist 1 k (enc x) (enc y) = |(x.val : ℝ) - (y.val : ℝ)| / scale := by
    rw [l1VecDist_eq, Fin.sum_univ_one]
    have hx : decodeSignedFrac k (enc x 0) = (x.val : ℝ) / scale :=
      decodeSignedFrac_natToSignedFrac hk1 x
    have hy : decodeSignedFrac k (enc y 0) = (y.val : ℝ) / scale :=
      decodeSignedFrac_natToSignedFrac hk1 y
    rw [hx, hy, ← sub_div, abs_div, abs_of_pos hscale_pos]
  let P_mod : OneWayQuantumProtocol (Fin (2 ^ (k - 1))) (Fin (2 ^ (k - 1))) ℝ :=
    (P.comap enc enc).map (scale * ·)
  have hP_mod_sol : P_mod.Solves (ModApprox (k - 1) ε) (1 / 3) := by
    rw [OneWayQuantumProtocol.solves_iff]
    intro x y
    rw [OneWayQuantumProtocol.failProb_eq, OneWayQuantumProtocol.outputDist_map,
      OneWayQuantumProtocol.outputDist_comap]
    have hmap : (((P.outputDist (enc x) (enc y)).map (scale * ·)).toOuterMeasure
        {z | ¬ ModApprox (k - 1) ε x y z}).toReal =
        ((P.outputDist (enc x) (enc y)).toOuterMeasure
          {dHat | ¬ ModApprox (k - 1) ε x y (scale * dHat)}).toReal := by
      congr 1; exact PMF.toOuterMeasure_map_apply _ _ _
    rw [hmap]
    have heq_set : {dHat : ℝ | ¬ ModApprox (k - 1) ε x y (scale * dHat)} =
        {dHat : ℝ | ¬ L1VecApprox 1 k ε (enc x) (enc y) dHat} := by
      ext dHat
      simp only [Set.mem_ofPred_eq, modApprox_iff, l1VecApprox_iff, hdist]
      have hiff : ((1 - ε) * |(x.val : ℝ) - (y.val : ℝ)| ≤ scale * dHat ∧
          scale * dHat ≤ (1 + ε) * |(x.val : ℝ) - (y.val : ℝ)|) ↔
          ((1 - ε) * (|(x.val : ℝ) - (y.val : ℝ)| / scale) ≤ dHat ∧
            dHat ≤ (1 + ε) * (|(x.val : ℝ) - (y.val : ℝ)| / scale)) := by
        rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hscale_pos, le_div_iff₀ hscale_pos,
          mul_comm dHat scale]
      exact not_congr hiff
    rw [heq_set, ← OneWayQuantumProtocol.failProb_eq]
    exact (OneWayQuantumProtocol.solves_iff _ _ _).mp hP (enc x) (enc y)
  have hgt_lb := modApprox_qubits_ge_of_eq (by omega : (k - 3) + 2 = k - 1) hε0 hε P_mod hP_mod_sol
  simp only [P_mod, OneWayQuantumProtocol.qubits_map, OneWayQuantumProtocol.qubits_comap] at hgt_lb
  have hk4 : (k : ℝ) ≤ 4 * ((k - 3 : ℕ) : ℝ) := by
    have : k ≤ 4 * (k - 3) := by omega
    exact_mod_cast this
  have hpos := gtHolevoConst_pos
  nlinarith

end Papers.arxiv_1810_12808

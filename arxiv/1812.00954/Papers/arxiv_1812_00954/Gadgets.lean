module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Hao Low, Vadym Kliuchnikov, Luke
   Schaeffer, "Trading T gates for dirty qubits in state preparation and unitary synthesis",
   arXiv:1812.00954, https://arxiv.org/abs/1812.00954, DOI:
   https://doi.org/10.22331/q-2024-06-17-1375. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_00954.CliffordT
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Elementary Clifford+T Gadgets and Measurement-Assisted Logical-AND

This module constructs and verifies the elementary multi-qubit Clifford+T circuit gadgets
used throughout Low, Kliuchnikov, and Schaeffer (`arXiv:1812.00954`), together with the
measurement-assisted (adaptive) Clifford+T circuit model for Gidney's temporary logical-AND.

## Main definitions

* `swapCircuit`, `czCircuit`: exact 2-qubit SWAP (3 CNOTs) and CZ (1 CNOT) gadgets.
* `gateGCircuit`, `gateGInvCircuit`: `G = S† H T H S` (`main.tex:581`) and `G†`.
* `controlledHCircuit`: exact 2-T controlled-Hadamard gadget.
* `margolusToffoliCircuit`: Barenco–Margolus 4-T relative-phase Toffoli (`main.tex:581`).
* `toffoliCircuit`, `fredkinCircuit`, `phaseIncorrectFredkinCircuit`: exact 7-T Toffoli and
  Fredkin circuits (`main.tex:546,575`) and 4-T phase-incorrect Fredkin (`main.tex:585`).
* `AdaptiveStep`, `AdaptiveCircuit`, `gidneyAndUncompute`: measurement-assisted Clifford+T
  circuits and 0-T deterministic logical-AND uncomputation.

## Main results

* `margolusToffoliCircuit_eval_ket`, `margolusToffoliCircuit_eval_ket_clean`: exact basis-state
  action of the 4-T relative-phase Toffoli (zero phase error on clean `|0⟩` target).
* `toffoliCircuit_eval_ket`, `fredkinCircuit_eval_ket`, `phaseIncorrectFredkinCircuit_eval_ket`.
* `controlledHCircuit_eval_ket`: exact 2-T controlled-Hadamard action.
* `gidneyAndUncompute_eval_ket`: 0-T deterministic uncomputation of `|a, b, a ∧ b⟩ ↦ |a, b, 0⟩`.
-/

public section

namespace Papers.arxiv_1812_00954

open Cslib.Quantum Matrix Finset Real

/-! ### Elementary 2-qubit and 3-qubit Clifford+T gadgets -/

/-- Exact 2-qubit SWAP circuit built from 3 CNOT gates (depth 3, 0 T-gates; `main.tex:542`). -/
def swapCircuit : LayeredCircuit 2 :=
  LayeredCircuit.ofList
    [CliffordTGate.cnot 0 1 (by decide),
     CliffordTGate.cnot 1 0 (by decide),
     CliffordTGate.cnot 0 1 (by decide)]

theorem swapCircuit_tCount : swapCircuit.tCount = 0 := by
  simp only [swapCircuit, LayeredCircuit.tCount_ofList]; rfl
theorem swapCircuit_depth : swapCircuit.depth = 3 := by simp [swapCircuit]
theorem swapCircuit_cliffordDepth : swapCircuit.cliffordDepth = 3 := by
  simp only [swapCircuit, LayeredCircuit.cliffordDepth_ofList]; rfl

theorem swapCircuit_eval_ket (x : Fin 2 → Bool) :
    swapCircuit.eval (ket x) = ket (fun i : Fin 2 ↦ if i = 0 then x 1 else x 0) := by
  simp only [swapCircuit, LayeredCircuit.eval_ofList, List.map_cons, List.map_nil,
    Circuit.eval_cons, Circuit.eval_nil, CliffordTGate.eval_cnot_ket]
  congr 1; funext i; fin_cases i <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp [Function.update, hx0]

/-- Exact 2-qubit controlled-`Z` circuit `H₁ · CNOT(0, 1) · H₁` (depth 3, Clifford depth 1, 0 T). -/
def czCircuit : LayeredCircuit 2 :=
  LayeredCircuit.ofList
    [CliffordTGate.h 1,
     CliffordTGate.cnot 0 1 (by decide),
     CliffordTGate.h 1]

theorem czCircuit_tCount : czCircuit.tCount = 0 := by
  simp only [czCircuit, LayeredCircuit.tCount_ofList]; rfl
theorem czCircuit_depth : czCircuit.depth = 3 := by simp [czCircuit]
theorem czCircuit_cliffordDepth : czCircuit.cliffordDepth = 1 := by
  simp only [czCircuit, LayeredCircuit.cliffordDepth_ofList]; rfl

theorem czCircuit_eval_ket (x : Fin 2 → Bool) :
    czCircuit.eval (ket x) = (if x 0 && x 1 then (-1 : ℂ) else 1) • ket x := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * 2 = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [czCircuit, LayeredCircuit.eval_ofList, List.map_cons, List.map_nil,
    Circuit.eval_cons, Circuit.eval_nil, CliffordTGate.eval_h_ket, map_smul, map_add,
    CliffordTGate.eval_cnot_ket]
  ext y
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, ket_apply,
    smul_eq_mul]
  have h2 : ∀ a b c : Bool,
      (y = Function.update (Function.update (Function.update x 1 a) 1 b) 1 c) ↔
      (y 0 = x 0 ∧ y 1 = c) := fun a b c ↦ by
    constructor
    · rintro rfl; simp [Function.update]
    · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [Function.update, h0, h1]
  have hyx : (y = x) ↔ (y 0 = x 0 ∧ y 1 = x 1) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [h0, h1]
  rw [if_congr hyx rfl rfl]
  simp only [Function.update_self, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), h2,
    Complex.ofReal_inv]
  cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.and_false, Bool.and_true,
      Bool.false_bne, Bool.true_bne, Bool.not_false, Bool.not_true, and_self, and_false, false_and,
      ↓reduceIte, mul_zero, mul_one, one_mul, add_zero, zero_add, neg_mul,
      add_neg_cancel] <;>
    first | linear_combination hsq | linear_combination -hsq | ring

/-- Single-qubit gate `G = S† · H · T · H · S` (`main.tex:581`) as a 1-T Clifford+T circuit. -/
def gateGCircuit : LayeredCircuit 1 :=
  LayeredCircuit.ofList
    [CliffordTGate.s 0, CliffordTGate.h 0, CliffordTGate.t 0,
     CliffordTGate.h 0, CliffordTGate.sdg 0]

/-- Inverse gate `G† = S† · H · T† · H · S`. -/
def gateGInvCircuit : LayeredCircuit 1 :=
  gateGCircuit.dagger

theorem gateGCircuit_tCount : gateGCircuit.tCount = 1 := by
  simp only [gateGCircuit, LayeredCircuit.tCount_ofList]; rfl
theorem gateGCircuit_tDepth : gateGCircuit.tDepth = 1 := by
  simp only [gateGCircuit, LayeredCircuit.tDepth_ofList]; rfl
theorem gateGCircuit_depth : gateGCircuit.depth = 5 := by
  simp only [gateGCircuit, LayeredCircuit.depth_ofList]; rfl
theorem gateGCircuit_cliffordDepth : gateGCircuit.cliffordDepth = 1 := by
  simp only [gateGCircuit, LayeredCircuit.cliffordDepth_ofList]; rfl
theorem gateGInvCircuit_tCount : gateGInvCircuit.tCount = 1 := by
  simp [gateGInvCircuit, gateGCircuit_tCount]
theorem gateGInvCircuit_tDepth : gateGInvCircuit.tDepth = 1 := by
  simp [gateGInvCircuit, gateGCircuit_tDepth]
theorem gateGInvCircuit_depth : gateGInvCircuit.depth = 5 := by
  simp [gateGInvCircuit, gateGCircuit_depth]
theorem gateGInvCircuit_cliffordDepth : gateGInvCircuit.cliffordDepth = 1 := by
  simp [gateGInvCircuit, gateGCircuit_cliffordDepth]

private theorem gateG_matrix_entries :
    let e8 : ℂ := Complex.exp (Complex.I * (π / 8))
    let c8 : ℂ := (Real.cos (π / 8) : ℂ)
    let s8 : ℂ := (Real.sin (π / 8) : ℂ)
    gateGCircuit.matrix.1 (fun _ ↦ false) (fun _ ↦ false) = e8 * c8 ∧
    gateGCircuit.matrix.1 (fun _ ↦ false) (fun _ ↦ true) = e8 * s8 ∧
    gateGCircuit.matrix.1 (fun _ ↦ true) (fun _ ↦ false) = -(e8 * s8) ∧
    gateGCircuit.matrix.1 (fun _ ↦ true) (fun _ ↦ true) = e8 * c8 := by
  have hT := Gate.phaseT_eq_comb_pauliZ
  have h1 : Complex.exp (Complex.I * (π / 4)) =
      Complex.exp (Complex.I * (π / 8)) *
        ((Real.cos (π / 8) : ℂ) + Complex.I * (Real.sin (π / 8) : ℂ)) := by
    have h := congrFun (congrFun hT (fun _ ↦ true)) (fun _ ↦ true)
    simp only [Gate.phaseT_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Gate.pauliZ_apply, smul_eq_mul, ↓reduceIte, mul_one] at h
    linear_combination h
  have h0 : (1 : ℂ) =
      Complex.exp (Complex.I * (π / 8)) *
        ((Real.cos (π / 8) : ℂ) - Complex.I * (Real.sin (π / 8) : ℂ)) := by
    have h := congrFun (congrFun hT (fun _ ↦ false)) (fun _ ↦ false)
    simp only [Gate.phaseT_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Gate.pauliZ_apply, smul_eq_mul, ↓reduceIte, Bool.false_eq_true, mul_one] at h
    linear_combination h
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hupd : ∀ (x : Fin 1 → Bool) (b : Bool), Function.update x 0 b = fun _ ↦ b := fun x b ↦ by
    funext i; rw [Fin.eq_zero i, Function.update_self]
  have heval (b y : Bool) :
      gateGCircuit.matrix.1 (fun _ ↦ y) (fun _ ↦ b) =
        (gateGCircuit.eval (ket (fun _ ↦ b))).ofLp (fun _ ↦ y) :=
    (LayeredCircuit.eval_ket_apply gateGCircuit _ _).symm
  have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
    have := congrFun h 0; exact Bool.false_ne_true this
  rw [heval, heval, heval, heval]
  simp only [gateGCircuit, LayeredCircuit.eval_ofList, List.map_cons, List.map_nil,
    Circuit.eval_cons, Circuit.eval_nil, CliffordTGate.eval_s_ket, CliffordTGate.eval_h_ket,
    CliffordTGate.eval_t_ket, CliffordTGate.eval_sdg_ket, map_smul, map_add, hupd,
    WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, ket_apply, smul_eq_mul,
    ↓reduceIte, Bool.false_eq_true, hne, hne.symm, mul_zero, add_zero, zero_add,
    mul_one, one_mul, Complex.ofReal_inv]
  have hi2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]
    linear_combination (Complex.exp (Complex.I * ((π : ℂ) / 8)) *
      ((Real.cos (π / 8) : ℂ) + Complex.I * (Real.sin (π / 8) : ℂ)) + 1) * hsq + (1 / 2 : ℂ) * h0
  · rw [h1]
    linear_combination Complex.I * (1 - Complex.exp (Complex.I * ((π : ℂ) / 8)) *
      ((Real.cos (π / 8) : ℂ) + Complex.I * (Real.sin (π / 8) : ℂ))) * hsq +
      (1 / 2 : ℂ) * Complex.I * h0 -
      Complex.exp (Complex.I * ((π : ℂ) / 8)) * (Real.sin (π / 8) : ℂ) * hi2
  · rw [h1]
    linear_combination Complex.I * (Complex.exp (Complex.I * ((π : ℂ) / 8)) *
      ((Real.cos (π / 8) : ℂ) + Complex.I * (Real.sin (π / 8) : ℂ)) - 1) * hsq -
      (1 / 2 : ℂ) * Complex.I * h0 +
      Complex.exp (Complex.I * ((π : ℂ) / 8)) * (Real.sin (π / 8) : ℂ) * hi2
  · rw [h1]
    linear_combination -(Complex.I * Complex.I) * (Complex.exp (Complex.I * ((π : ℂ) / 8)) *
      ((Real.cos (π / 8) : ℂ) + Complex.I * (Real.sin (π / 8) : ℂ)) + 1) * hsq -
      (1 / 2 : ℂ) * (Complex.exp (Complex.I * ((π : ℂ) / 8)) *
        ((Real.cos (π / 8) : ℂ) + Complex.I * (Real.sin (π / 8) : ℂ)) + 1) * hi2 +
      (1 / 2 : ℂ) * h0

theorem eval_mapWires_emb1_ket {n : ℕ} (C : LayeredCircuit 1) (q : Fin n) (x : Fin n → Bool) :
    (C.mapWires (emb1 q)).eval (ket x) =
      (C.matrix.1 (fun _ ↦ false) (fun _ ↦ x q)) • ket (Function.update x q false) +
      (C.matrix.1 (fun _ ↦ true) (fun _ ↦ x q)) • ket (Function.update x q true) := by
  ext y
  rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, ket_apply, smul_eq_mul]
  by_cases hoff : AgreeOff (emb1 q) y x
  · simp only [hoff, ↓reduceIte]
    have hcomp_y : y ∘ emb1 q = fun _ ↦ y q := by funext i; simp
    have hcomp_x : x ∘ emb1 q = fun _ ↦ x q := by funext i; simp
    have hupd : ∀ b : Bool, (y = Function.update x q b) ↔ y q = b := fun b ↦ by
      constructor
      · rintro rfl; simp
      · intro hyq; funext j
        by_cases hj : j = q
        · subst hj; simpa using hyq
        · rw [Function.update_of_ne hj]
          exact hoff j (fun i hi ↦ hj (by rw [emb1_apply] at hi; exact hi.symm))
    rw [hcomp_y, hcomp_x, if_congr (hupd false) rfl rfl, if_congr (hupd true) rfl rfl]
    cases y q <;> simp
  · simp only [hoff, ↓reduceIte]
    have hne : ∀ b : Bool, y ≠ Function.update x q b := fun b heq ↦ hoff fun j hj ↦ by
      have hjq : j ≠ q := fun h ↦ hj 0 (by simpa using h.symm)
      rw [heq, Function.update_of_ne hjq]
    simp [hne false, hne true]

/-- Exact 2-qubit controlled-Hadamard circuit (`Z · G† · CZ · G · Z` on target, 2 T-gates). -/
def controlledHCircuit : LayeredCircuit 2 :=
  LayeredCircuit.appendList
    [LayeredCircuit.single (CliffordTGate.z 1),
     gateGInvCircuit.mapWires (emb1 1),
     czCircuit,
     gateGCircuit.mapWires (emb1 1),
     LayeredCircuit.single (CliffordTGate.z 1)]

theorem controlledHCircuit_tCount : controlledHCircuit.tCount = 2 := by
  simp only [controlledHCircuit, LayeredCircuit.tCount_appendList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, LayeredCircuit.tCount_single, LayeredCircuit.tCount_mapWires,
    gateGCircuit_tCount, gateGInvCircuit_tCount, czCircuit_tCount]; rfl
theorem controlledHCircuit_tDepth : controlledHCircuit.tDepth = 2 := by
  simp only [controlledHCircuit, LayeredCircuit.tDepth_appendList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, LayeredCircuit.tDepth_single, LayeredCircuit.tDepth_mapWires,
    gateGCircuit_tDepth, gateGInvCircuit_tDepth, czCircuit, LayeredCircuit.tDepth_ofList]; rfl

theorem controlledHCircuit_eval_ket (x : Fin 2 → Bool) :
    controlledHCircuit.eval (ket x) =
      if x 0 then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (Function.update x 1 false) +
          (if x 1 then (-1 : ℂ) else 1) • ket (Function.update x 1 true))
      else ket x := by
  obtain ⟨h00, h01, h10, h11⟩ := gateG_matrix_entries
  have hinv_mat : gateGInvCircuit.matrix.1 = star gateGCircuit.matrix.1 := by
    rw [gateGInvCircuit, LayeredCircuit.matrix_dagger]; rfl
  have hconj : star (Complex.exp (Complex.I * ((π : ℂ) / 8))) =
      Complex.exp (-(Complex.I * ((π : ℂ) / 8))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1; simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  have he8 : Complex.exp (Complex.I * ((π : ℂ) / 8)) *
      Complex.exp (-(Complex.I * ((π : ℂ) / 8))) = 1 := by
    rw [← Complex.exp_add]; simp
  have hcos2 : (Real.cos (π / 8) : ℂ) ^ 2 - (Real.sin (π / 8) : ℂ) ^ 2 =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have h1 : Real.cos (2 * (π / 8)) = Real.cos (π / 8) ^ 2 - Real.sin (π / 8) ^ 2 := by
      linarith [Real.cos_two_mul (π / 8), Real.cos_sq_add_sin_sq (π / 8)]
    have h2 : 2 * (π / 8) = π / 4 := by ring
    have h3 : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
      rw [div_eq_iff (by norm_num), inv_mul_eq_div, eq_div_iff (by positivity)]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have h4 : Real.cos (π / 8) ^ 2 - Real.sin (π / 8) ^ 2 = (Real.sqrt 2)⁻¹ := by
      rw [← h1, h2, Real.cos_pi_div_four, h3]
    exact_mod_cast h4
  have hsin2 : 2 * (Real.sin (π / 8) : ℂ) * (Real.cos (π / 8) : ℂ) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have h1 : Real.sin (2 * (π / 8)) = 2 * Real.sin (π / 8) * Real.cos (π / 8) :=
      Real.sin_two_mul (π / 8)
    have h2 : 2 * (π / 8) = π / 4 := by ring
    have h3 : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
      rw [div_eq_iff (by norm_num), inv_mul_eq_div, eq_div_iff (by positivity)]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have h4 : 2 * Real.sin (π / 8) * Real.cos (π / 8) = (Real.sqrt 2)⁻¹ := by
      rw [← h1, h2, Real.sin_pi_div_four, h3]
    exact_mod_cast h4
  have hsingleZ : ∀ z : Fin 2 → Bool,
      (LayeredCircuit.single (CliffordTGate.z 1)).eval (ket z) =
        (if z 1 then (-1 : ℂ) else 1) • ket z := fun z ↦ by
    simp [CliffordTGate.eval_z_ket]
  simp only [controlledHCircuit, LayeredCircuit.eval_appendList, List.foldl_cons, List.foldl_nil]
  cases hx0 : x 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hcz_id : ∀ b : Bool, czCircuit.eval (ket (Function.update x 1 b)) =
        ket (Function.update x 1 b) := fun b ↦ by
      rw [czCircuit_eval_ket]
      simp [hx0]
    have hcz_g : czCircuit.eval ((gateGInvCircuit.mapWires (emb1 1)).eval (ket x)) =
        (gateGInvCircuit.mapWires (emb1 1)).eval (ket x) := by
      rw [eval_mapWires_emb1_ket, map_add, map_smul, map_smul, hcz_id, hcz_id]
    have hgg : (gateGCircuit.mapWires (emb1 1)).eval
        ((gateGInvCircuit.mapWires (emb1 1)).eval (ket x)) = ket x := by
      have hdag : gateGInvCircuit.mapWires (emb1 (1 : Fin 2)) =
          (gateGCircuit.mapWires (emb1 1)).dagger := by
        rw [gateGInvCircuit, LayeredCircuit.dagger_mapWires]
      rw [hdag, LayeredCircuit.eval_eval_dagger]
    rw [hsingleZ, map_smul, map_smul, map_smul, map_smul, hcz_g, hgg, hsingleZ, smul_smul]
    cases x 1 <;> simp
  · simp only [↓reduceIte]
    simp only [hsingleZ, map_smul, map_add, eval_mapWires_emb1_ket, czCircuit_eval_ket,
      hinv_mat, Matrix.star_apply, Function.update_self,
      Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), Function.update_idem, hx0,
      Bool.true_and, smul_add, smul_smul]
    set k0 := ket (Function.update x 1 false)
    set k1 := ket (Function.update x 1 true)
    have hlin : ∀ a b c d : ℂ,
        (a • k0 + b • k1) + (c • k0 + d • k1) = (a + c) • k0 + (b + d) • k1 := fun a b c d ↦ by
      module
    rw [hlin]
    cases x 1 <;>
      simp only [h00, h01, h10, h11, Bool.false_eq_true, ↓reduceIte, star_mul', star_neg, hconj,
        Complex.star_def, Complex.conj_ofReal, one_mul, mul_one, neg_mul, mul_neg, neg_neg] <;>
      congr 1 <;> congr 1
    · linear_combination (Real.cos (π / 8) ^ 2 - Real.sin (π / 8) ^ 2 : ℂ) * he8 + hcos2
    · linear_combination (2 * Real.sin (π / 8) * Real.cos (π / 8) : ℂ) * he8 + hsin2
    · linear_combination (2 * Real.sin (π / 8) * Real.cos (π / 8) : ℂ) * he8 + hsin2
    · linear_combination -(Real.cos (π / 8) ^ 2 - Real.sin (π / 8) ^ 2 : ℂ) * he8 - hcos2

/-- Barenco–Margolus 4-T relative-phase Toffoli (`main.tex:581`) on `(c₁, c₂, t)` = `(0, 1, 2)`:
`G†(2) · CNOT(1, 2) · G†(2) · CNOT(0, 2) · G(2) · CNOT(1, 2) · G(2)`. -/
def margolusToffoliCircuit : LayeredCircuit 3 :=
  LayeredCircuit.appendList
    [gateGInvCircuit.mapWires (emb1 2),
     LayeredCircuit.single (CliffordTGate.cnot 1 2 (by decide)),
     gateGInvCircuit.mapWires (emb1 2),
     LayeredCircuit.single (CliffordTGate.cnot 0 2 (by decide)),
     gateGCircuit.mapWires (emb1 2),
     LayeredCircuit.single (CliffordTGate.cnot 1 2 (by decide)),
     gateGCircuit.mapWires (emb1 2)]

theorem margolusToffoliCircuit_tCount : margolusToffoliCircuit.tCount = 4 := by
  simp only [margolusToffoliCircuit, LayeredCircuit.tCount_appendList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, LayeredCircuit.tCount_single, LayeredCircuit.tCount_mapWires,
    gateGCircuit_tCount, gateGInvCircuit_tCount]; rfl
theorem margolusToffoliCircuit_tDepth : margolusToffoliCircuit.tDepth = 4 := by
  simp only [margolusToffoliCircuit, LayeredCircuit.tDepth_appendList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, LayeredCircuit.tDepth_single, LayeredCircuit.tDepth_mapWires,
    gateGCircuit_tDepth, gateGInvCircuit_tDepth]; rfl
theorem margolusToffoliCircuit_cliffordDepth : margolusToffoliCircuit.cliffordDepth = 7 := by
  simp only [margolusToffoliCircuit, LayeredCircuit.cliffordDepth_appendList, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, LayeredCircuit.cliffordDepth_single,
    LayeredCircuit.cliffordDepth_mapWires, gateGCircuit_cliffordDepth,
    gateGInvCircuit_cliffordDepth]; rfl

/-- Exact basis-state action of the 4-T Margolus Toffoli (`main.tex:581`): agrees with the exact
Toffoli gate on all 8 computational basis states except for a `-1` phase on `|1, 0, 1⟩`. -/
theorem margolusToffoliCircuit_eval_ket (x : Fin 3 → Bool) :
    margolusToffoliCircuit.eval (ket x) =
      (if x 0 && !x 1 && x 2 then (-1 : ℂ) else 1) •
        ket (Function.update x 2 (x 2 ^^ (x 0 && x 1))) := by
  obtain ⟨h00, h01, h10, h11⟩ := gateG_matrix_entries
  have hinv_mat : gateGInvCircuit.matrix.1 = star gateGCircuit.matrix.1 := by
    rw [gateGInvCircuit, LayeredCircuit.matrix_dagger]; rfl
  have hconj : star (Complex.exp (Complex.I * ((π : ℂ) / 8))) =
      Complex.exp (-(Complex.I * ((π : ℂ) / 8))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1; simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  have he8 : Complex.exp (Complex.I * ((π : ℂ) / 8)) *
      Complex.exp (-(Complex.I * ((π : ℂ) / 8))) = 1 := by
    rw [← Complex.exp_add]; simp
  have hcos2 : (Real.cos (π / 8) : ℂ) ^ 2 - (Real.sin (π / 8) : ℂ) ^ 2 =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have h1 : Real.cos (2 * (π / 8)) = Real.cos (π / 8) ^ 2 - Real.sin (π / 8) ^ 2 := by
      linarith [Real.cos_two_mul (π / 8), Real.cos_sq_add_sin_sq (π / 8)]
    have h2 : 2 * (π / 8) = π / 4 := by ring
    have h3 : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
      rw [div_eq_iff (by norm_num), inv_mul_eq_div, eq_div_iff (by positivity)]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have h4 : Real.cos (π / 8) ^ 2 - Real.sin (π / 8) ^ 2 = (Real.sqrt 2)⁻¹ := by
      rw [← h1, h2, Real.cos_pi_div_four, h3]
    exact_mod_cast h4
  have hsin2 : 2 * (Real.sin (π / 8) : ℂ) * (Real.cos (π / 8) : ℂ) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have h1 : Real.sin (2 * (π / 8)) = 2 * Real.sin (π / 8) * Real.cos (π / 8) :=
      Real.sin_two_mul (π / 8)
    have h2 : 2 * (π / 8) = π / 4 := by ring
    have h3 : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
      rw [div_eq_iff (by norm_num), inv_mul_eq_div, eq_div_iff (by positivity)]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have h4 : 2 * Real.sin (π / 8) * Real.cos (π / 8) = (Real.sqrt 2)⁻¹ := by
      rw [← h1, h2, Real.sin_pi_div_four, h3]
    exact_mod_cast h4
  let G2 : Qubits 3 ≃ₗᵢ[ℂ] Qubits 3 := (gateGCircuit.mapWires (emb1 2)).eval
  let G2i : Qubits 3 ≃ₗᵢ[ℂ] Qubits 3 := (gateGInvCircuit.mapWires (emb1 2)).eval
  let X2 : Qubits 3 ≃ₗᵢ[ℂ] Qubits 3 := (LayeredCircuit.single (CliffordTGate.x 2)).eval
  have hG2_G2i : ∀ ψ, G2 (G2i ψ) = ψ := fun ψ ↦ by
    have hdag : gateGInvCircuit.mapWires (emb1 (2 : Fin 3)) =
        (gateGCircuit.mapWires (emb1 2)).dagger := by
      rw [gateGInvCircuit, LayeredCircuit.dagger_mapWires]
    change (gateGCircuit.mapWires (emb1 2)).eval ((gateGInvCircuit.mapWires (emb1 2)).eval ψ) = ψ
    rw [hdag, LayeredCircuit.eval_eval_dagger]
  have hX2_ket : ∀ z : Fin 3 → Bool, X2 (ket z) = ket (Function.update z 2 (!z 2)) := fun z ↦ by
    simp [X2, CliffordTGate.eval_x_ket]
  have hX2_X2 : ∀ ψ, X2 (X2 ψ) = ψ := fun ψ ↦ by
    have hbasis : ψ = ∑ z : Fin 3 → Bool, ψ.ofLp z • ket z := by
      ext y; simp [ket_apply]
    conv_lhs => rw [hbasis]
    rw [map_sum, map_sum]
    conv_rhs => rw [hbasis]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp [hX2_ket]
  have hmul1 : Complex.exp (-(Complex.I * ((π : ℂ) / 8))) ^ 2 *
      Complex.exp (Complex.I * ((π : ℂ) / 8)) =
      Complex.exp (-(Complex.I * ((π : ℂ) / 8))) := by
    linear_combination Complex.exp (-(Complex.I * ((π : ℂ) / 8))) * he8
  have hmul2 : Complex.exp (Complex.I * ((π : ℂ) / 8)) ^ 2 *
      Complex.exp (-(Complex.I * ((π : ℂ) / 8))) =
      Complex.exp (Complex.I * ((π : ℂ) / 8)) := by
    linear_combination Complex.exp (Complex.I * ((π : ℂ) / 8)) * he8
  have hX_G2i_X : ∀ z : Fin 3 → Bool,
      X2 (G2i (X2 (ket z))) =
        (Complex.exp (-(Complex.I * ((π : ℂ) / 8))) ^ 2) • G2 (ket z) := fun z ↦ by
    simp only [G2, G2i, hX2_ket, eval_mapWires_emb1_ket, map_add, map_smul, hinv_mat,
      Matrix.star_apply, Function.update_self, Function.update_idem, smul_add, smul_smul]
    cases z 2 <;>
      simp only [Bool.not_false, Bool.not_true, h00, h01, h10, h11, star_mul', star_neg, hconj,
        Complex.star_def, Complex.conj_ofReal] <;>
      rw [add_comm] <;>
      congr 1 <;> congr 1 <;>
      first
      | linear_combination -(Real.cos (π / 8) : ℂ) * hmul1
      | linear_combination (Real.sin (π / 8) : ℂ) * hmul1
      | linear_combination -(Real.sin (π / 8) : ℂ) * hmul1
  have hX_G2_X : ∀ z : Fin 3 → Bool,
      X2 (G2 (X2 (ket z))) =
        (Complex.exp (Complex.I * ((π : ℂ) / 8)) ^ 2) • G2i (ket z) := fun z ↦ by
    simp only [G2, G2i, hX2_ket, eval_mapWires_emb1_ket, map_add, map_smul, hinv_mat,
      Matrix.star_apply, Function.update_self, Function.update_idem, smul_add, smul_smul]
    cases z 2 <;>
      simp only [Bool.not_false, Bool.not_true, h00, h01, h10, h11, star_mul', star_neg, hconj,
        Complex.star_def, Complex.conj_ofReal] <;>
      rw [add_comm] <;>
      congr 1 <;> congr 1 <;>
      first
      | linear_combination -(Real.cos (π / 8) : ℂ) * hmul2
      | linear_combination (Real.sin (π / 8) : ℂ) * hmul2
      | linear_combination -(Real.sin (π / 8) : ℂ) * hmul2
  have hG2i_sq : ∀ z : Fin 3 → Bool,
      G2i (G2i (ket z)) =
        (Complex.exp (-(Complex.I * ((π : ℂ) / 8))) ^ 2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
          ((if z 2 then (-1 : ℂ) else 1) • ket (Function.update z 2 false) +
            ket (Function.update z 2 true)) := fun z ↦ by
    simp only [G2i, eval_mapWires_emb1_ket, map_add, map_smul, hinv_mat, Matrix.star_apply,
      Function.update_self, Function.update_idem, smul_add, smul_smul]
    set k0 := ket (Function.update z 2 false)
    set k1 := ket (Function.update z 2 true)
    have hlin : ∀ a b c d : ℂ,
        (a • k0 + b • k1) + (c • k0 + d • k1) = (a + c) • k0 + (b + d) • k1 := fun a b c d ↦ by
      module
    rw [hlin]
    cases z 2 <;>
      simp only [h00, h01, h10, h11, Bool.false_eq_true, ↓reduceIte, star_mul', star_neg, hconj,
        Complex.star_def, Complex.conj_ofReal] <;>
      congr 1 <;> congr 1
    · linear_combination Complex.exp (-(Complex.I * ((π : ℂ) / 8))) ^ 2 * hcos2
    · linear_combination Complex.exp (-(Complex.I * ((π : ℂ) / 8))) ^ 2 * hsin2
    · linear_combination -Complex.exp (-(Complex.I * ((π : ℂ) / 8))) ^ 2 * hsin2
    · linear_combination Complex.exp (-(Complex.I * ((π : ℂ) / 8))) ^ 2 * hcos2
  have hcn_on_span : ∀ (c : Fin 3) (hct : c ≠ 2) (a b : ℂ),
      (LayeredCircuit.single (CliffordTGate.cnot c 2 hct)).eval
        (a • ket (Function.update x 2 false) + b • ket (Function.update x 2 true)) =
        if x c then X2 (a • ket (Function.update x 2 false) + b • ket (Function.update x 2 true))
        else a • ket (Function.update x 2 false) + b • ket (Function.update x 2 true) := by
    intro c hct a b
    simp only [map_add, map_smul, LayeredCircuit.eval_single, CliffordTGate.eval_cnot_ket,
      hX2_ket, Function.update_self, Function.update_of_ne hct, Function.update_idem]
    cases x c <;> simp
  have hcn_of_ket : ∀ (c : Fin 3) (hct : c ≠ 2) (ψ : Qubits 3),
      (∃ a b : ℂ, ψ = a • ket (Function.update x 2 false) + b • ket (Function.update x 2 true)) →
      (LayeredCircuit.single (CliffordTGate.cnot c 2 hct)).eval ψ =
        if x c then X2 ψ else ψ := by
    rintro c hct ψ ⟨a, b, rfl⟩; exact hcn_on_span c hct a b
  have hspan_ket : ∀ b : Bool, ∃ p q : ℂ,
      ket (Function.update x 2 b) =
        p • ket (Function.update x 2 false) + q • ket (Function.update x 2 true) := fun b ↦ by
    cases b
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  have hspan_G2 : ∀ ψ,
      (∃ a b : ℂ, ψ = a • ket (Function.update x 2 false) + b • ket (Function.update x 2 true)) →
      ∃ a b : ℂ,
        G2 ψ = a • ket (Function.update x 2 false) + b • ket (Function.update x 2 true) := by
    rintro _ ⟨a, b, rfl⟩
    simp only [G2, map_add, map_smul, eval_mapWires_emb1_ket, Function.update_self,
      Function.update_idem, smul_add, smul_smul]
    exact ⟨a * gateGCircuit.matrix.1 (fun _ ↦ false) (fun _ ↦ false) +
        b * gateGCircuit.matrix.1 (fun _ ↦ false) (fun _ ↦ true),
      a * gateGCircuit.matrix.1 (fun _ ↦ true) (fun _ ↦ false) +
        b * gateGCircuit.matrix.1 (fun _ ↦ true) (fun _ ↦ true), by module⟩
  have hspan_G2i : ∀ ψ,
      (∃ a b : ℂ, ψ = a • ket (Function.update x 2 false) + b • ket (Function.update x 2 true)) →
      ∃ a b : ℂ,
        G2i ψ = a • ket (Function.update x 2 false) + b • ket (Function.update x 2 true) := by
    rintro _ ⟨a, b, rfl⟩
    simp only [G2i, map_add, map_smul, eval_mapWires_emb1_ket, Function.update_self,
      Function.update_idem, smul_add, smul_smul]
    exact ⟨a * gateGInvCircuit.matrix.1 (fun _ ↦ false) (fun _ ↦ false) +
        b * gateGInvCircuit.matrix.1 (fun _ ↦ false) (fun _ ↦ true),
      a * gateGInvCircuit.matrix.1 (fun _ ↦ true) (fun _ ↦ false) +
        b * gateGInvCircuit.matrix.1 (fun _ ↦ true) (fun _ ↦ true), by module⟩
  have hspan_X2 : ∀ ψ,
      (∃ a b : ℂ, ψ = a • ket (Function.update x 2 false) + b • ket (Function.update x 2 true)) →
      ∃ a b : ℂ,
        X2 ψ = a • ket (Function.update x 2 false) + b • ket (Function.update x 2 true) := by
    rintro _ ⟨a, b, rfl⟩
    simp only [map_add, map_smul, hX2_ket, Function.update_self, Function.update_idem,
      Bool.not_false, Bool.not_true]
    exact ⟨b, a, add_comm _ _⟩
  have hspan_x : ∃ a b : ℂ,
      ket x = a • ket (Function.update x 2 false) + b • ket (Function.update x 2 true) := by
    have hx_eq : x = Function.update x 2 (x 2) := (Function.update_eq_self 2 x).symm
    have ⟨p, q, hpq⟩ := hspan_ket (x 2)
    exact ⟨p, q, by rwa [← hx_eq] at hpq⟩
  have hcn_step : ∀ (c : Fin 3) (hct : c ≠ 2) (ψ : Qubits 3),
      (∃ a b : ℂ, ψ = a • ket (Function.update x 2 false) + b • ket (Function.update x 2 true)) →
      (∃ a b : ℂ, (LayeredCircuit.single (CliffordTGate.cnot c 2 hct)).eval ψ =
        a • ket (Function.update x 2 false) + b • ket (Function.update x 2 true)) := by
    intro c hct ψ hψ; rw [hcn_of_ket c hct ψ hψ]; split_ifs
    · exact hspan_X2 ψ hψ
    · exact hψ
  simp only [margolusToffoliCircuit, LayeredCircuit.eval_appendList, List.foldl_cons,
    List.foldl_nil]
  change G2 ((LayeredCircuit.single (CliffordTGate.cnot 1 2 (by decide))).eval
    (G2 ((LayeredCircuit.single (CliffordTGate.cnot 0 2 (by decide))).eval
      (G2i ((LayeredCircuit.single (CliffordTGate.cnot 1 2 (by decide))).eval (G2i (ket x))))))) = _
  have hs1 := hspan_G2i _ hspan_x
  have hs2 := hcn_step 1 (by decide) _ hs1
  have hs3 := hspan_G2i _ hs2
  have hs4 := hcn_step 0 (by decide) _ hs3
  have hs5 := hspan_G2 _ hs4
  rw [hcn_of_ket 1 (by decide) _ hs5, hcn_of_ket 0 (by decide) _ hs3,
    hcn_of_ket 1 (by decide) _ hs1]
  cases hx0 : x 0 <;> cases hx1 : x 1
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and, Bool.bne_false,
      Function.update_eq_self, one_smul]
    rw [hG2_G2i, hG2_G2i]
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.bne_false,
      Function.update_eq_self, one_smul]
    rw [hG2_G2i, hX2_X2, hG2_G2i]
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true, Bool.true_and,
      Bool.and_false, Bool.bne_false, Function.update_eq_self]
    have hX_flip : X2 (G2i (G2i (ket x))) = (if x 2 then (-1 : ℂ) else 1) • G2i (G2i (ket x)) := by
      rw [hG2i_sq, map_smul, map_add, map_smul, hX2_ket, hX2_ket, Function.update_self,
        Function.update_self, Function.update_idem, Function.update_idem,
        Bool.not_false, Bool.not_true]
      cases x 2 <;> simp [add_comm]
    rw [hX_flip, map_smul, map_smul, hG2_G2i, hG2_G2i]
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false, Bool.and_true,
      Bool.false_and, Bool.bne_true, one_smul]
    have hstep1 : G2i (X2 (G2i (ket x))) =
        (Complex.exp (-(Complex.I * ((π : ℂ) / 8))) ^ 2) • X2 (ket x) := by
      have hlin_all : ∀ ψ, X2 (G2i (X2 ψ)) =
          (Complex.exp (-(Complex.I * ((π : ℂ) / 8))) ^ 2) • G2 ψ := fun ψ ↦ by
        have : ψ = ∑ z : Fin 3 → Bool, ψ.ofLp z • ket z := by
          ext y; simp [ket_apply]
        rw [this, map_sum, map_sum, map_sum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [map_smul, map_smul, map_smul, map_smul, hX_G2i_X z, smul_comm]
      have h'' := congrArg X2 (hlin_all (G2i (ket x)))
      rw [hX2_X2, map_smul, hG2_G2i] at h''
      exact h''
    rw [hstep1, map_smul, hX2_X2, map_smul, map_smul, map_smul]
    have hstep2 : G2 (X2 (G2 (ket x))) =
        (Complex.exp (Complex.I * ((π : ℂ) / 8)) ^ 2) • X2 (ket x) := by
      have hlin_all : ∀ ψ, X2 (G2 (X2 ψ)) =
          (Complex.exp (Complex.I * ((π : ℂ) / 8)) ^ 2) • G2i ψ := fun ψ ↦ by
        have : ψ = ∑ z : Fin 3 → Bool, ψ.ofLp z • ket z := by
          ext y; simp [ket_apply]
        rw [this, map_sum, map_sum, map_sum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [map_smul, map_smul, map_smul, map_smul, hX_G2_X z, smul_comm]
      have h := congrArg G2 (hlin_all (X2 (ket x)))
      rw [hX2_X2, map_smul, hG2_G2i] at h
      exact h
    rw [hstep2, smul_smul, hX2_ket]
    have h1 : Complex.exp (-(Complex.I * ((π : ℂ) / 8))) ^ 2 *
        Complex.exp (Complex.I * ((π : ℂ) / 8)) ^ 2 = 1 := by
      linear_combination (Complex.exp (Complex.I * ((π : ℂ) / 8)) *
        Complex.exp (-(Complex.I * ((π : ℂ) / 8))) + 1) * he8
    rw [h1, one_smul]

/-- On a clean target qubit `|0⟩`, the 4-T Margolus Toffoli computes `AND` with zero phase error. -/
theorem margolusToffoliCircuit_eval_ket_clean (x : Fin 3 → Bool) (hx2 : x 2 = false) :
    margolusToffoliCircuit.eval (ket x) = ket (Function.update x 2 (x 0 && x 1)) := by
  rw [margolusToffoliCircuit_eval_ket, hx2]
  simp

/-- Exact 7-T Toffoli gate decomposition in Clifford+T (`main.tex:575`, T-count 7, T-depth 4). -/
def toffoliCircuit : LayeredCircuit 3 :=
  { layers :=
      [[CliffordTGate.h 2],
       [CliffordTGate.t 0, CliffordTGate.t 1, CliffordTGate.t 2],
       [CliffordTGate.cnot 1 2 (by decide)],
       [CliffordTGate.tdg 2],
       [CliffordTGate.cnot 0 2 (by decide)],
       [CliffordTGate.t 2],
       [CliffordTGate.cnot 1 2 (by decide)],
       [CliffordTGate.cnot 0 1 (by decide)],
       [CliffordTGate.tdg 1, CliffordTGate.tdg 2],
       [CliffordTGate.cnot 0 2 (by decide)],
       [CliffordTGate.cnot 0 1 (by decide), CliffordTGate.h 2]]
    disjoint := by
      intro L hL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide }

theorem toffoliCircuit_tCount : toffoliCircuit.tCount = 7 := by
  rw [toffoliCircuit, LayeredCircuit.tCount_mk]; rfl
theorem toffoliCircuit_tDepth : toffoliCircuit.tDepth = 4 := by
  rw [toffoliCircuit, LayeredCircuit.tDepth_mk]; rfl
theorem toffoliCircuit_depth : toffoliCircuit.depth = 11 := by
  rw [toffoliCircuit, LayeredCircuit.depth_mk]; rfl

/-- Exact 7-T Toffoli circuit implements `Cslib.Quantum.Gate.toffoli` with zero phase error. -/
theorem toffoliCircuit_eval_ket (x : Fin 3 → Bool) :
    toffoliCircuit.eval (ket x) = ket (Function.update x 2 (x 2 ^^ (x 0 && x 1))) := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * 2 = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hpi4 : Complex.exp (Complex.I * ((π : ℂ) / 4)) * Complex.exp (Complex.I * ((π : ℂ) / 4)) *
      Complex.exp (Complex.I * ((π : ℂ) / 4)) * Complex.exp (Complex.I * ((π : ℂ) / 4)) = -1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    have h : Complex.I * ((π : ℂ) / 4) + Complex.I * ((π : ℂ) / 4) +
        Complex.I * ((π : ℂ) / 4) + Complex.I * ((π : ℂ) / 4) = (π : ℂ) * Complex.I := by ring
    rw [h, Complex.exp_pi_mul_I]
  have hinv : Complex.exp (Complex.I * ((π : ℂ) / 4)) *
      Complex.exp (-(Complex.I * ((π : ℂ) / 4))) = 1 := by
    rw [← Complex.exp_add]; simp
  have hccz (z : Fin 3 → Bool) :
      Circuit.eval
        ([CliffordTGate.t 0, CliffordTGate.t 1, CliffordTGate.t 2,
          CliffordTGate.cnot 1 2 (by decide), CliffordTGate.tdg 2,
          CliffordTGate.cnot 0 2 (by decide), CliffordTGate.t 2,
          CliffordTGate.cnot 1 2 (by decide), CliffordTGate.cnot 0 1 (by decide),
          CliffordTGate.tdg 1, CliffordTGate.tdg 2,
          CliffordTGate.cnot 0 2 (by decide), CliffordTGate.cnot 0 1 (by decide)].map
            CliffordTGate.toPlacedGate) (ket z) =
        (if z 0 && z 1 && z 2 then (-1 : ℂ) else 1) • ket z := by
    simp only [List.map_cons, List.map_nil, Circuit.eval_cons, Circuit.eval_nil,
      CliffordTGate.eval_t_ket, CliffordTGate.eval_tdg_ket, CliffordTGate.eval_cnot_ket,
      map_smul, smul_smul, Function.update_self,
      Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
      Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide),
      Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide),
      Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide), Function.update_idem]
    rw [show Function.update (Function.update (Function.update (Function.update z 2
        (((z 2 ^^ z 1) ^^ z 0) ^^ z 1)) 1 (z 1 ^^ z 0)) 2
        ((((z 2 ^^ z 1) ^^ z 0) ^^ z 1) ^^ z 0)) 1 ((z 1 ^^ z 0) ^^ z 0) = z by
      funext i; fin_cases i <;> cases hz0 : z 0 <;> cases hz1 : z 1 <;> cases hz2 : z 2 <;>
        simp [Function.update, hz0, hz1, hz2]]
    congr 1
    cases z 0 <;> cases z 1 <;> cases z 2 <;>
      simp only [Bool.false_eq_true, Bool.and_false, Bool.and_true,
        Bool.false_bne, Bool.true_bne, Bool.not_false, Bool.not_true, ↓reduceIte,
        mul_one, one_mul] <;>
      first
      | linear_combination hinv
      | linear_combination (Complex.exp (Complex.I * ((π : ℂ) / 4)) *
          Complex.exp (-(Complex.I * ((π : ℂ) / 4))) + 1) * hinv
      | linear_combination hpi4
  rw [toffoliCircuit, LayeredCircuit.eval_mk]
  rw [show ([[CliffordTGate.h 2],
      [CliffordTGate.t 0, CliffordTGate.t 1, CliffordTGate.t 2],
      [CliffordTGate.cnot 1 2 (by decide)],
      [CliffordTGate.tdg 2],
      [CliffordTGate.cnot 0 2 (by decide)],
      [CliffordTGate.t 2],
      [CliffordTGate.cnot 1 2 (by decide)],
      [CliffordTGate.cnot 0 1 (by decide)],
      [CliffordTGate.tdg 1, CliffordTGate.tdg 2],
      [CliffordTGate.cnot 0 2 (by decide)],
      [CliffordTGate.cnot 0 1 (by decide), CliffordTGate.h 2]].flatten.map
        CliffordTGate.toPlacedGate) =
      [(CliffordTGate.h 2).toPlacedGate] ++
      ([CliffordTGate.t 0, CliffordTGate.t 1, CliffordTGate.t 2,
        CliffordTGate.cnot 1 2 (by decide), CliffordTGate.tdg 2,
        CliffordTGate.cnot 0 2 (by decide), CliffordTGate.t 2,
        CliffordTGate.cnot 1 2 (by decide), CliffordTGate.cnot 0 1 (by decide),
        CliffordTGate.tdg 1, CliffordTGate.tdg 2,
        CliffordTGate.cnot 0 2 (by decide), CliffordTGate.cnot 0 1 (by decide)].map
          CliffordTGate.toPlacedGate) ++
      [(CliffordTGate.h 2).toPlacedGate] by rfl]
  rw [Circuit.eval_append, Circuit.eval_append]
  simp only [Circuit.eval_cons, Circuit.eval_nil, CliffordTGate.eval_h_ket, map_smul, map_add,
    hccz, Function.update_self,
    Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide),
    Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide), Function.update_idem]
  ext y
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, ket_apply,
    smul_eq_mul]
  have hyupd : ∀ b : Bool, (y = Function.update x 2 b) ↔ (y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = b) := by
    intro b; constructor
    · rintro rfl; simp [Function.update]
    · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> simp [Function.update, h0, h1, h2]
  simp only [hyupd, Complex.ofReal_inv]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases y 0 <;> cases y 1 <;> cases y 2 <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.and_false, Bool.and_true,
      Bool.false_bne, Bool.true_bne, Bool.not_false, Bool.not_true, and_self, and_false, false_and,
      ↓reduceIte, mul_zero, mul_one, one_mul, add_zero, zero_add, neg_mul, neg_neg,
      add_neg_cancel] <;>
    first | linear_combination hsq | linear_combination -hsq | ring

/-- Exact 7-T controlled-swap (Fredkin) circuit (`main.tex:546`) on `(z, a, b)` = `(0, 1, 2)`:
`CNOT(2, 1) · Toffoli(0, 1, 2) · CNOT(2, 1)`. -/
def fredkinCircuit : LayeredCircuit 3 :=
  LayeredCircuit.appendList
    [LayeredCircuit.single (CliffordTGate.cnot 2 1 (by decide)),
     toffoliCircuit,
     LayeredCircuit.single (CliffordTGate.cnot 2 1 (by decide))]

theorem fredkinCircuit_tCount : fredkinCircuit.tCount = 7 := by
  simp only [fredkinCircuit, LayeredCircuit.tCount_appendList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, LayeredCircuit.tCount_single, toffoliCircuit_tCount]; rfl
theorem fredkinCircuit_tDepth : fredkinCircuit.tDepth = 4 := by
  simp only [fredkinCircuit, LayeredCircuit.tDepth_appendList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, LayeredCircuit.tDepth_single, toffoliCircuit_tDepth]; rfl

theorem fredkinCircuit_eval_ket (x : Fin 3 → Bool) :
    fredkinCircuit.eval (ket x) =
      ket (if x 0 then Function.update (Function.update x 1 (x 2)) 2 (x 1) else x) := by
  have hcn : ∀ z : Fin 3 → Bool,
      (LayeredCircuit.single (CliffordTGate.cnot 2 1 (by decide))).eval (ket z) =
        ket (Function.update z 1 (z 1 ^^ z 2)) := fun z ↦ by
    simp [CliffordTGate.eval_cnot_ket]
  simp only [fredkinCircuit, LayeredCircuit.eval_appendList, List.foldl_cons, List.foldl_nil,
    hcn, toffoliCircuit_eval_ket]
  congr 1; funext i
  fin_cases i <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
    simp [Function.update, hx0, hx1, hx2]

/-- Phase-incorrect 4-T controlled-swap circuit (`main.tex:585-589`) on `(z, a, b)` = `(0, 1, 2)`:
`CNOT(2, 1) · MargolusToffoli(0, 1, 2) · CNOT(2, 1)`. -/
def phaseIncorrectFredkinCircuit : LayeredCircuit 3 :=
  LayeredCircuit.appendList
    [LayeredCircuit.single (CliffordTGate.cnot 2 1 (by decide)),
     margolusToffoliCircuit,
     LayeredCircuit.single (CliffordTGate.cnot 2 1 (by decide))]

theorem phaseIncorrectFredkinCircuit_tCount : phaseIncorrectFredkinCircuit.tCount = 4 := by
  simp only [phaseIncorrectFredkinCircuit, LayeredCircuit.tCount_appendList, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, LayeredCircuit.tCount_single,
    margolusToffoliCircuit_tCount]; rfl
theorem phaseIncorrectFredkinCircuit_tDepth : phaseIncorrectFredkinCircuit.tDepth = 4 := by
  simp only [phaseIncorrectFredkinCircuit, LayeredCircuit.tDepth_appendList, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, LayeredCircuit.tDepth_single,
    margolusToffoliCircuit_tDepth]; rfl

theorem phaseIncorrectFredkinCircuit_layers_flatten :
    phaseIncorrectFredkinCircuit.layers.flatten =
      [CliffordTGate.cnot 2 1 (by decide)] ++
      (gateGInvCircuit.mapWires (emb1 2)).layers.flatten ++
      [CliffordTGate.cnot 1 2 (by decide)] ++
      (gateGInvCircuit.mapWires (emb1 2)).layers.flatten ++
      [CliffordTGate.cnot 0 2 (by decide)] ++
      (gateGCircuit.mapWires (emb1 2)).layers.flatten ++
      [CliffordTGate.cnot 1 2 (by decide)] ++
      (gateGCircuit.mapWires (emb1 2)).layers.flatten ++
      [CliffordTGate.cnot 2 1 (by decide)] := by
  simp only [phaseIncorrectFredkinCircuit, margolusToffoliCircuit, LayeredCircuit.appendList_nil,
    LayeredCircuit.appendList_cons, LayeredCircuit.layers_append, LayeredCircuit.layers_empty,
    LayeredCircuit.layers_single, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

theorem phaseIncorrectFredkinCircuit_eval_ket (x : Fin 3 → Bool) :
    phaseIncorrectFredkinCircuit.eval (ket x) =
      (if x 0 && x 1 && x 2 then (-1 : ℂ) else 1) •
        ket (if x 0 then Function.update (Function.update x 1 (x 2)) 2 (x 1) else x) := by
  have hcn : ∀ z : Fin 3 → Bool,
      (LayeredCircuit.single (CliffordTGate.cnot 2 1 (by decide))).eval (ket z) =
        ket (Function.update z 1 (z 1 ^^ z 2)) := fun z ↦ by
    simp [CliffordTGate.eval_cnot_ket]
  simp only [phaseIncorrectFredkinCircuit, LayeredCircuit.eval_appendList, List.foldl_cons,
    List.foldl_nil, hcn, margolusToffoliCircuit_eval_ket, map_smul]
  have hcond : (Function.update x 1 (x 1 ^^ x 2) 0 && !Function.update x 1 (x 1 ^^ x 2) 1 &&
      Function.update x 1 (x 1 ^^ x 2) 2) = (x 0 && x 1 && x 2) := by
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;> simp [Function.update, hx0, hx2]
  rw [hcond]
  congr 2; funext i
  fin_cases i <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
    simp [Function.update, hx0, hx1, hx2]

/-! ### Measurement-assisted Clifford+T circuits & Gidney's 0-T logical-AND uncomputation -/

/-- Projection onto computational basis states whose qubit `q` equals `b`. -/
noncomputable def projQubit {n : ℕ} (q : Fin n) (b : Bool) (ψ : Qubits n) : Qubits n :=
  WithLp.toLp 2 fun x ↦ if x q = b then ψ.ofLp x else 0

theorem projQubit_ket {n : ℕ} (q : Fin n) (b : Bool) (x : Fin n → Bool) :
    projQubit q b (ket x) = if x q = b then ket x else 0 := by
  ext y
  by_cases hx : x q = b <;> by_cases hy : y = x
  · subst hy; simp [projQubit, ket_apply, hx]
  · simp [projQubit, ket_apply, hx, hy]
  · subst hy; simp [projQubit, ket_apply, hx]
  · simp [projQubit, ket_apply, hx, hy]

theorem projQubit_add {n : ℕ} (q : Fin n) (b : Bool) (ψ φ : Qubits n) :
    projQubit q b (ψ + φ) = projQubit q b ψ + projQubit q b φ := by
  ext y; simp only [projQubit, WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp

theorem projQubit_smul {n : ℕ} (q : Fin n) (b : Bool) (c : ℂ) (ψ : Qubits n) :
    projQubit q b (c • ψ) = c • projQubit q b ψ := by
  ext y; simp only [projQubit, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- One step of a measurement-assisted Clifford+T circuit on `n` qubits: either a layered
Clifford+T subcircuit, or a computational-basis measurement on qubit `q` followed by a
classically controlled Clifford correction (`0` T-gates). -/
inductive AdaptiveStep (n : ℕ) where
  /-- Unitary layered Clifford+T circuit step. -/
  | unitary (C : LayeredCircuit n)
  /-- Measure qubit `q` in the Z-basis and apply a 0-T Clifford correction based on outcome. -/
  | measureCorrect (q : Fin n) (corr : Bool → LayeredCircuit n)
      (hcorr : ∀ b, (corr b).tCount = 0)

namespace AdaptiveStep

/-- T-gate count of an adaptive step (`0` for measurement + Clifford correction). -/
@[expose] def tCount {n : ℕ} : AdaptiveStep n → ℕ
  | unitary C => C.tCount
  | measureCorrect _ _ _ => 0

/-- T-depth of an adaptive step (`0` for measurement + Clifford correction). -/
@[expose] def tDepth {n : ℕ} : AdaptiveStep n → ℕ
  | unitary C => C.tDepth
  | measureCorrect _ _ _ => 0

/-- Reindex an adaptive step along a wire embedding `e : Fin m ↪ Fin n`. -/
@[expose] def mapWires {m n : ℕ} (e : Fin m ↪ Fin n) : AdaptiveStep m → AdaptiveStep n
  | unitary C => unitary (C.mapWires e)
  | measureCorrect q corr hcorr =>
    measureCorrect (e q) (fun b ↦ (corr b).mapWires e) (fun b ↦ by simp [hcorr b])

@[simp] theorem tCount_unitary {n : ℕ} (C : LayeredCircuit n) :
    (AdaptiveStep.unitary C).tCount = C.tCount := rfl
@[simp] theorem tCount_measureCorrect {n : ℕ} (q : Fin n) (corr : Bool → LayeredCircuit n)
    (hcorr : ∀ b, (corr b).tCount = 0) :
    (AdaptiveStep.measureCorrect q corr hcorr).tCount = 0 := rfl
@[simp] theorem mapWires_unitary {m n : ℕ} (e : Fin m ↪ Fin n) (C : LayeredCircuit m) :
    (AdaptiveStep.unitary C).mapWires e = AdaptiveStep.unitary (C.mapWires e) := rfl
@[simp] theorem mapWires_measureCorrect {m n : ℕ} (e : Fin m ↪ Fin n) (q : Fin m)
    (corr : Bool → LayeredCircuit m) (hcorr : ∀ b, (corr b).tCount = 0) :
    (AdaptiveStep.measureCorrect q corr hcorr).mapWires e =
      AdaptiveStep.measureCorrect (e q) (fun b ↦ (corr b).mapWires e)
        (fun b ↦ by simp [hcorr b]) := rfl

end AdaptiveStep

/-- A measurement-assisted (adaptive) Clifford+T circuit as a sequence of `AdaptiveStep`s. -/
abbrev AdaptiveCircuit (n : ℕ) := List (AdaptiveStep n)

namespace AdaptiveCircuit

/-- Total T-gate count of an adaptive Clifford+T circuit. -/
@[expose] def tCount {n : ℕ} (A : AdaptiveCircuit n) : ℕ :=
  (A.map AdaptiveStep.tCount).sum

/-- Total T-depth of an adaptive Clifford+T circuit. -/
@[expose] def tDepth {n : ℕ} (A : AdaptiveCircuit n) : ℕ :=
  (A.map AdaptiveStep.tDepth).sum

/-- Reindex an adaptive circuit along a wire embedding `e : Fin m ↪ Fin n`. -/
@[expose] def mapWires {m n : ℕ} (e : Fin m ↪ Fin n) (A : AdaptiveCircuit m) : AdaptiveCircuit n :=
  A.map (AdaptiveStep.mapWires e)

@[simp] theorem tCount_nil {n : ℕ} : tCount ([] : AdaptiveCircuit n) = 0 := by rfl
@[simp] theorem tCount_cons {n : ℕ} (s : AdaptiveStep n) (A : AdaptiveCircuit n) :
    tCount (s :: A) = s.tCount + tCount A := rfl
@[simp] theorem mapWires_nil {m n : ℕ} (e : Fin m ↪ Fin n) :
    mapWires e ([] : AdaptiveCircuit m) = [] := rfl
@[simp] theorem mapWires_cons {m n : ℕ} (e : Fin m ↪ Fin n) (s : AdaptiveStep m)
    (A : AdaptiveCircuit m) :
    mapWires e (s :: A) = s.mapWires e :: mapWires e A := rfl
@[simp] theorem tCount_append {n : ℕ} (A B : AdaptiveCircuit n) :
    tCount (A ++ B) = tCount A + tCount B := by simp [tCount]

@[simp] theorem tDepth_append {n : ℕ} (A B : AdaptiveCircuit n) :
    tDepth (A ++ B) = tDepth A + tDepth B := by simp [tDepth]

@[simp] theorem tCount_mapWires {m n : ℕ} (e : Fin m ↪ Fin n) (A : AdaptiveCircuit m) :
    tCount (mapWires e A) = tCount A := by
  unfold tCount mapWires
  rw [List.map_map]
  congr 1; apply List.map_congr_left
  intro s _; cases s <;> simp [AdaptiveStep.mapWires, AdaptiveStep.tCount]

end AdaptiveCircuit

/-- Gidney's 0-T measurement-based uncomputation of `|a, b, a ∧ b⟩ ↦ |a, b, 0⟩`
(`Gidney2017halving`, `Babbush2018encoding`). -/
@[expose] def gidneyAndUncompute : AdaptiveCircuit 3 :=
  [AdaptiveStep.unitary (LayeredCircuit.single (CliffordTGate.h 2)),
   AdaptiveStep.measureCorrect 2
     (fun b ↦ if b then
        (LayeredCircuit.single (CliffordTGate.x 2)).append
          (czCircuit.mapWires (emb2 0 1 (by decide)))
      else LayeredCircuit.empty 3)
     (fun b ↦ by
       cases b
       · simp
       · simp only [↓reduceIte, LayeredCircuit.tCount_append, LayeredCircuit.tCount_single,
           LayeredCircuit.tCount_mapWires, czCircuit_tCount]; rfl)]

theorem gidneyAndUncompute_tCount : AdaptiveCircuit.tCount gidneyAndUncompute = 0 := by
  simp only [gidneyAndUncompute, AdaptiveCircuit.tCount, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, AdaptiveStep.tCount, LayeredCircuit.tCount_single]; rfl
theorem gidneyAndUncompute_tDepth : AdaptiveCircuit.tDepth gidneyAndUncompute = 0 := by
  simp only [gidneyAndUncompute, AdaptiveCircuit.tDepth, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, AdaptiveStep.tDepth, LayeredCircuit.tDepth_single]; rfl

theorem gidneyAndUncompute_mapWires {m : ℕ} (e : Fin 3 ↪ Fin m) :
    AdaptiveCircuit.mapWires e gidneyAndUncompute =
      [AdaptiveStep.unitary ((LayeredCircuit.single (CliffordTGate.h 2)).mapWires e),
       AdaptiveStep.measureCorrect (e 2)
         (fun b ↦ (if b then
            (LayeredCircuit.single (CliffordTGate.x 2)).append
              (czCircuit.mapWires (emb2 0 1 (by decide)))
          else LayeredCircuit.empty 3).mapWires e)
         (fun b ↦ by
           cases b
           · simp
           · simp only [↓reduceIte, LayeredCircuit.tCount_mapWires, LayeredCircuit.tCount_append,
               LayeredCircuit.tCount_single, czCircuit_tCount]; rfl)] := rfl

/-- On every basis state `|a, b, a ∧ b⟩`, both measurement branches of `gidneyAndUncompute`
deterministically produce `(1/√2) |a, b, 0⟩` with `0` T-gates. -/
theorem gidneyAndUncompute_eval_ket (a b : Bool) (outcome : Bool) :
    let x : Fin 3 → Bool := fun i ↦ if i = 0 then a else if i = 1 then b else a && b
    let x0 : Fin 3 → Bool := fun i ↦ if i = 0 then a else if i = 1 then b else false
    let ψ₁ := (LayeredCircuit.single (CliffordTGate.h 2)).eval (ket x)
    let corr : Bool → LayeredCircuit 3 := fun m ↦
      if m then
        (LayeredCircuit.single (CliffordTGate.x 2)).append
          (czCircuit.mapWires (emb2 0 1 (by decide)))
      else LayeredCircuit.empty 3
    (corr outcome).eval (projQubit 2 outcome ψ₁) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket x0 := by
  intro x x0 ψ₁ corr
  have hψ₁ : ψ₁ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (ket (Function.update x 2 false) +
        (if x 2 then (-1 : ℂ) else 1) • ket (Function.update x 2 true)) := by
    simp [ψ₁, CliffordTGate.eval_h_ket]
  have hx0 : Function.update x 2 false = x0 := by
    funext i; fin_cases i <;> simp [x, x0, Function.update]
  have hcz : ∀ z : Fin 3 → Bool,
      (czCircuit.mapWires (emb2 0 1 (by decide))).eval (ket z) =
        (if z 0 && z 1 then (-1 : ℂ) else 1) • ket z := fun z ↦ by
    have h := LayeredCircuit.eval_mapWires_ket_of_phased
      (e := emb2 (0 : Fin 3) 1 (by decide)) czCircuit_eval_ket z
    rw [h, glue_comp_of_agreeOff (AgreeOff.refl _ _)]
    simp only [Function.comp_apply, emb2_zero, emb2_one]
  rw [hψ₁, projQubit_smul, projQubit_add, projQubit_smul, projQubit_ket, projQubit_ket]
  simp only [Function.update_self]
  cases outcome
  · simp only [corr, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, smul_zero, add_zero,
      LayeredCircuit.eval_empty, hx0]
  · simp only [corr, ↓reduceIte, Bool.false_eq_true, zero_add, LayeredCircuit.eval_append,
      map_smul]
    have hx_single : (LayeredCircuit.single (CliffordTGate.x 2)).eval
        (ket (Function.update x 2 true)) = ket x0 := by
      simp [CliffordTGate.eval_x_ket, hx0]
    rw [hx_single, hcz x0, smul_smul, smul_smul]
    congr 1
    cases a <;> cases b <;> simp [x, x0]

end Papers.arxiv_1812_00954

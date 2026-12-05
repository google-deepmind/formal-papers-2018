module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jop Briët, Harry Buhrman, Debbie Leung,
   Teresa Piovesan, Florian Speelman, "Round elimination in exact communication complexity",
   arXiv:1812.09290, https://arxiv.org/abs/1812.09290, DOI:
   https://doi.org/10.4230/LIPIcs.TQC.2015.206. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_09290.KrawtchoukAndEntropy
public import Papers.arxiv_1812_09290.QuantumProtocols

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Classical Promise Equality and Two-Round Distributed Exact Grover Protocols

This module formalizes Section 3.1, Section 3.2.2, and the two-round part of Appendix C of Briët,
Buhrman, Leung, Piovesan, and Speelman, *Round elimination in exact communication complexity*
(`arXiv:1812.09290`):

## Main results

* `Papers.arxiv_1812_09290.oneRoundClassicalCC_promiseEq` (de Wolf, Theorem 8.5.1):
  `oneRoundClassicalCC (promiseEqDomain G) promiseEqFun = ⌈log₂ χ(G)⌉`.
* `Papers.arxiv_1812_09290.classicalCC_promiseEq_eq_oneRound` (`lem:CCeq`): for every promise
  equality problem, the multi-round exact classical communication complexity is attained in a
  single round.
* `Papers.arxiv_1812_09290.twoRoundQuantumCC_hammingDistGraph_quarter`
  (`thm:exact-grover-n/4`): two-round exact quantum protocol for `PEQ-(n, n / 4)` using at most
  `2 ⌈log₂ n⌉ + 1` qubits.
* `Papers.arxiv_1812_09290.twoRoundQuantumCC_hammingDistGraph_gt_quarter`
  (`thm:exact-grover>n/4`): two-round exact quantum protocol for `PEQ-(n, d)` with
  `n / 4 < d < n / 2` using at most `2 ⌈log₂ n⌉ + 2 ⌈log₂ (4 d / n)⌉ + 1` qubits.
-/

public section

namespace Papers.arxiv_1812_09290

open Finset Matrix Cslib.Quantum Real
open scoped ComplexOrder

/-! ### 1. Classical Communication Complexity of Promise Equality (`lem:CCeq`) -/

section ClassicalPromiseEquality

private def checkBobBit {X : Type*} (send : X → Bool) (expected : Bool) :
    ClassicalProtocol X X Bool → ClassicalProtocol X X Bool
  | .output out => .output fun y ↦ decide (send y = expected) && out y
  | .alice s p₀ p₁ => .alice s (checkBobBit send expected p₀) (checkBobBit send expected p₁)
  | .bob s p₀ p₁ => .bob s (checkBobBit send expected p₀) (checkBobBit send expected p₁)

private theorem checkBobBit_run {X : Type*} (send : X → Bool) (expected : Bool)
    (p : ClassicalProtocol X X Bool) (x y : X) :
    (checkBobBit send expected p).run x y = (decide (send y = expected) && p.run x y) := by
  induction p with
  | output _ => rfl
  | alice s p₀ p₁ ih₀ ih₁ =>
    cases h : s x <;> simp [checkBobBit, ClassicalProtocol.run_alice, h, ih₀, ih₁]
  | bob s p₀ p₁ ih₀ ih₁ =>
    cases h : s y <;> simp [checkBobBit, ClassicalProtocol.run_bob, h, ih₀, ih₁]

private theorem checkBobBit_depth {X : Type*} (send : X → Bool) (expected : Bool)
    (p : ClassicalProtocol X X Bool) : (checkBobBit send expected p).depth = p.depth := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ =>
    simp [checkBobBit, ClassicalProtocol.depth_alice, ClassicalProtocol.depth_bob, ih₀, ih₁]

private theorem checkBobBit_onlyAlice {X : Type*} (send : X → Bool) (expected : Bool)
    {p : ClassicalProtocol X X Bool} (hp : p.OnlyAlice) :
    (checkBobBit send expected p).OnlyAlice := by
  induction p with
  | output _ => trivial
  | alice _ _ _ ih₀ ih₁ => exact ⟨ih₀ hp.1, ih₁ hp.2⟩
  | bob _ _ _ => exact False.elim hp

private def collapseToOneRound {X : Type*} : ClassicalProtocol X X Bool → ClassicalProtocol X X Bool
  | .output out => .output out
  | .alice s p₀ p₁ => .alice s (collapseToOneRound p₀) (collapseToOneRound p₁)
  | .bob s p₀ p₁ =>
    .alice s (checkBobBit s false (collapseToOneRound p₀))
      (checkBobBit s true (collapseToOneRound p₁))

private theorem collapseToOneRound_onlyAlice {X : Type*} (p : ClassicalProtocol X X Bool) :
    (collapseToOneRound p).OnlyAlice := by
  induction p with
  | output _ => trivial
  | alice _ _ _ ih₀ ih₁ => exact ⟨ih₀, ih₁⟩
  | bob s _ _ ih₀ ih₁ => exact ⟨checkBobBit_onlyAlice s false ih₀, checkBobBit_onlyAlice s true ih₁⟩

private theorem collapseToOneRound_depth {X : Type*} (p : ClassicalProtocol X X Bool) :
    (collapseToOneRound p).depth = p.depth := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ => simp [collapseToOneRound, ClassicalProtocol.depth_alice, ih₀, ih₁]
  | bob s _ _ ih₀ ih₁ =>
    simp [collapseToOneRound, ClassicalProtocol.depth_alice, ClassicalProtocol.depth_bob,
      checkBobBit_depth, ih₀, ih₁]

private theorem collapseToOneRound_run_diag {X : Type*} (p : ClassicalProtocol X X Bool) (x : X) :
    (collapseToOneRound p).run x x = p.run x x := by
  induction p with
  | output _ => rfl
  | alice s p₀ p₁ ih₀ ih₁ =>
    cases h : s x <;> simp [collapseToOneRound, ClassicalProtocol.run_alice, h, ih₀, ih₁]
  | bob s p₀ p₁ ih₀ ih₁ =>
    cases h : s x <;> simp [collapseToOneRound, ClassicalProtocol.run_alice,
      ClassicalProtocol.run_bob, checkBobBit_run, h, ih₀, ih₁]

private theorem collapseToOneRound_run_eq_false {X : Type*} (p : ClassicalProtocol X X Bool)
    (x y : X) (hfalse : p.run x y = false) : (collapseToOneRound p).run x y = false := by
  induction p with
  | output _ => exact hfalse
  | alice s p₀ p₁ ih₀ ih₁ =>
    cases hx : s x
    · simp only [collapseToOneRound, ClassicalProtocol.run_alice, hx, Bool.cond_false] at hfalse ⊢
      exact ih₀ hfalse
    · simp only [collapseToOneRound, ClassicalProtocol.run_alice, hx, Bool.cond_true] at hfalse ⊢
      exact ih₁ hfalse
  | bob s p₀ p₁ ih₀ ih₁ =>
    cases hx : s x <;> cases hy : s y
    · simp only [collapseToOneRound, ClassicalProtocol.run_alice, ClassicalProtocol.run_bob,
        checkBobBit_run, hx, hy, Bool.cond_false, decide_true, Bool.true_and] at hfalse ⊢
      exact ih₀ hfalse
    · simp [collapseToOneRound, ClassicalProtocol.run_alice, checkBobBit_run, hx, hy]
    · simp [collapseToOneRound, ClassicalProtocol.run_alice, checkBobBit_run, hx, hy]
    · simp only [collapseToOneRound, ClassicalProtocol.run_alice, ClassicalProtocol.run_bob,
        checkBobBit_run, hx, hy, Bool.cond_true, decide_true, Bool.true_and] at hfalse ⊢
      exact ih₁ hfalse

/-- **Lemma (`lem:CCeq`)**: for every promise equality problem `G`, the multi-round exact classical
communication complexity equals the one-round exact classical communication complexity. -/
theorem classicalCC_promiseEq_eq_oneRound {X : Type*} [DecidableEq X] (G : SimpleGraph X) :
    classicalCC (promiseEqDomain G) promiseEqFun =
      oneRoundClassicalCC (promiseEqDomain G) promiseEqFun := by
  refine le_antisymm (classicalCC_le_oneRoundClassicalCC _ _) ?_
  refine le_iInf fun ⟨p, hp⟩ ↦ ?_
  have hsol : (collapseToOneRound p).SolvesOn (promiseEqDomain G) promiseEqFun := by
    intro x y hxy
    change x = y ∨ G.Adj x y at hxy
    rcases hxy with rfl | hadj
    · rw [collapseToOneRound_run_diag]
      exact hp x x (Or.inl rfl)
    · have hne : x ≠ y := hadj.ne
      have hpf : p.run x y = false := by
        simpa [promiseEqFun_apply, hne] using hp x y (Or.inr hadj)
      simpa [promiseEqFun_apply, hne] using collapseToOneRound_run_eq_false p x y hpf
  exact (oneRoundClassicalCC_le_of_protocol (collapseToOneRound p)
    (collapseToOneRound_onlyAlice p) hsol).trans_eq (by rw [collapseToOneRound_depth])

private def natToBits (k : ℕ) (n : Fin (2 ^ k)) : Fin k → Bool :=
  fun i ↦ Nat.testBit n.val i.val

private theorem natToBits_injective (k : ℕ) : Function.Injective (natToBits k) := by
  intro a b h
  ext
  have hrec : ∀ m (x y : ℕ), x < 2 ^ m → y < 2 ^ m →
      (∀ i < m, Nat.testBit x i = Nat.testBit y i) → x = y := by
    intro m
    induction m with
    | zero => intro x y hx hy _; simp at hx hy; omega
    | succ m ih =>
      intro x y hx hy hbits
      have h0 : x % 2 = y % 2 := by
        have := hbits 0 (Nat.zero_lt_succ m)
        simp [Nat.testBit_zero] at this
        omega
      have hdiv : x / 2 = y / 2 := ih (x / 2) (y / 2) (by rw [pow_succ'] at hx; omega)
        (by rw [pow_succ'] at hy; omega) fun i hi ↦ by
          simpa [Nat.testBit_succ] using hbits (i + 1) (by omega)
      omega
  exact hrec k a.val b.val a.isLt b.isLt fun i hi ↦ congrFun h ⟨i, hi⟩

/-- **Theorem (de Wolf, Theorem 8.5.1)**: for any finite simple graph `G`, the exact one-round
(and hence overall) classical communication complexity of promise equality on `G` equals
`⌈log₂ χ(G)⌉`. -/
theorem oneRoundClassicalCC_promiseEq {X : Type*} [Finite X] [DecidableEq X] (G : SimpleGraph X) :
    oneRoundClassicalCC (promiseEqDomain G) promiseEqFun =
      (Nat.clog 2 G.chromaticNumber.toNat : ℕ∞) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  refine le_antisymm ?_ ?_
  · set k := Nat.clog 2 G.chromaticNumber.toNat
    have hle : G.chromaticNumber.toNat ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) _
    obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype.mono hle
    let msg : X → Fin k → Bool := fun x ↦ natToBits k (C x)
    let P : ClassicalProtocol X X Bool :=
      ClassicalProtocol.aliceSend k msg fun bits ↦ .output fun y ↦ decide (bits = msg y)
    have hPsol : P.SolvesOn (promiseEqDomain G) promiseEqFun := by
      intro x y hxy
      simp only [P, ClassicalProtocol.run_aliceSend, ClassicalProtocol.run_output,
        promiseEqFun_apply]
      change x = y ∨ G.Adj x y at hxy
      rcases hxy with rfl | hadj
      · simp
      · have hne : msg x ≠ msg y := fun h ↦ C.valid hadj (natToBits_injective k h)
        simp [hne, hadj.ne]
    have hPdepth : P.depth ≤ k := by
      simpa using ClassicalProtocol.depth_aliceSend_le (d := 0) (msg := msg)
        (cont := fun bits ↦ .output fun y ↦ decide (bits = msg y)) (fun _ ↦ le_rfl)
    exact (oneRoundClassicalCC_le_of_protocol P
      (ClassicalProtocol.onlyAlice_aliceSend fun _ ↦ trivial) hPsol).trans
      (by exact_mod_cast hPdepth)
  · refine le_iInf fun ⟨P, hP1, hPsol⟩ ↦ ?_
    rcases isEmpty_or_nonempty X with hX | hX
    · have h0 : G.chromaticNumber = 0 := by
        have hc : G.Colorable 0 := ⟨SimpleGraph.Coloring.mk isEmptyElim (fun {u} ↦ isEmptyElim u)⟩
        exact le_antisymm (hc.chromaticNumber_le.trans (by simp)) bot_le
      rw [h0]; simp
    let x₀ : X := Classical.arbitrary X
    let col : X → Fin P.leafCount := fun x ↦ P.leaf x x₀
    have hcol : ∀ u v, G.Adj u v → col u ≠ col v := by
      intro u v huv hEq
      have hlu : P.leaf u v = P.leaf u x₀ := P.leaf_eq_of_onlyAlice hP1 u v x₀
      have hlv : P.leaf v v = P.leaf v x₀ := P.leaf_eq_of_onlyAlice hP1 v v x₀
      have hsame : P.leaf u v = P.leaf v v := hlu.trans (hEq.trans hlv.symm)
      have huv_f := hPsol u v (Or.inr huv)
      have hvv_t := hPsol v v (Or.inl rfl)
      rw [P.run_eq_leafOut_leaf, hsame] at huv_f
      rw [P.run_eq_leafOut_leaf] at hvv_t
      simp only [promiseEqFun_apply, decide_eq_false huv.ne, decide_true] at huv_f hvv_t
      exact Bool.false_ne_true (huv_f.symm.trans hvv_t)
    have hcolable : G.Colorable P.leafCount :=
      ⟨SimpleGraph.Coloring.mk col fun {u v} h ↦ hcol u v h⟩
    have hle1 : G.chromaticNumber ≤ P.leafCount := hcolable.chromaticNumber_le
    have hne : G.chromaticNumber ≠ ⊤ := ne_of_lt (hle1.trans_lt (WithTop.coe_lt_top _))
    have hnat : G.chromaticNumber.toNat ≤ 2 ^ P.depth := by
      have h1 : G.chromaticNumber.toNat ≤ P.leafCount := by
        exact_mod_cast (ENat.natCast_toNat hne).symm ▸ hle1
      exact h1.trans P.leafCount_le_two_pow_depth
    have hclog : Nat.clog 2 G.chromaticNumber.toNat ≤ P.depth :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr hnat
    exact_mod_cast hclog

end ClassicalPromiseEquality

/-! ### 2. Exact Distributed Grover Protocols (`thm:exact-grover-n/4`, `>n/4`, `-general`) -/

section DistributedGrover

/-- Uniform superposition `|s⟩ = (1 / √n) ∑_{i < n} |i⟩` embedded in `Fin (2 ^ k)` (`n ≤ 2^k`). -/
@[expose] noncomputable def groverUniform (n k : ℕ) : EuclideanSpace ℂ (Fin (2 ^ k)) :=
  WithLp.toLp 2 fun i ↦ if i.val < n then ((Real.sqrt n : ℝ)⁻¹ : ℂ) else 0

theorem norm_groverUniform {n k : ℕ} (hn : 0 < n) (hk : n ≤ 2 ^ k) :
    ‖groverUniform n k‖ = 1 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : ‖groverUniform n k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hfilt : (∑ i : Fin (2 ^ k), ‖(groverUniform n k).ofLp i‖ ^ 2) =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.val < n), (n : ℝ)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [groverUniform, WithLp.ofLp_toLp]
      split_ifs
      · rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          inv_pow, Real.sq_sqrt hnR.le]
      · simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun i : Fin (2 ^ k) ↦ i.val < n).card = n := by
      have hbij : (Finset.univ.filter fun i : Fin (2 ^ k) ↦ i.val < n).card =
          (Finset.range n).card :=
        Finset.card_bij (fun i _ ↦ i.val)
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hk⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    rw [hcard, mul_inv_cancel₀ hnR.ne']
  nlinarith [norm_nonneg (groverUniform n k)]

/-- Generalized Grover diffusion unitary `I + (ζ - 1) |s⟩⟨s|` for any unit complex phase `ζ`.
At `ζ = -1`, `-groverDiff n k (-1) = 2 |s⟩⟨s| - I` is the standard Grover diffusion operator. -/
@[expose] noncomputable def groverDiff (n k : ℕ) (ζ : ℂ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
  1 + (ζ - 1) • pureState (groverUniform n k)

theorem groverDiff_mem_unitary {n k : ℕ} (hn : 0 < n) (hk : n ≤ 2 ^ k) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) : groverDiff n k ζ ∈ Matrix.unitaryGroup (Fin (2 ^ k)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hP : pureState (groverUniform n k) * pureState (groverUniform n k) =
      pureState (groverUniform n k) := by
    ext i j
    simp only [Matrix.mul_apply, pureState_apply]
    have hnorm1 : ∑ m : Fin (2 ^ k), star ((groverUniform n k).ofLp m) *
        (groverUniform n k).ofLp m = 1 := by
      have h := norm_groverUniform hn hk
      have hsq : ((‖groverUniform n k‖ ^ 2 : ℝ) : ℂ) = inner ℂ (groverUniform n k)
          (groverUniform n k) := by
        rw [inner_self_eq_norm_sq_to_K]; exact Complex.ofReal_pow _ 2
      rw [h, one_pow, Complex.ofReal_one, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct] at hsq
      simpa [mul_comm] using hsq.symm
    calc ∑ m, (groverUniform n k).ofLp i * star ((groverUniform n k).ofLp m) *
            ((groverUniform n k).ofLp m * star ((groverUniform n k).ofLp j))
      _ = (groverUniform n k).ofLp i *
            (∑ m, star ((groverUniform n k).ofLp m) * (groverUniform n k).ofLp m) *
            star ((groverUniform n k).ofLp j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
      _ = (groverUniform n k).ofLp i * star ((groverUniform n k).ofLp j) := by rw [hnorm1, mul_one]
  have hPH : (pureState (groverUniform n k))ᴴ = pureState (groverUniform n k) :=
    (posSemidef_pureState _).isHermitian.eq
  have hζc : star ζ * ζ = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
    norm_num
  have hcoeff : (star ζ - 1) + (ζ - 1) + (star ζ - 1) * (ζ - 1) = 0 := by
    linear_combination hζc
  simp only [groverDiff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hPH, star_sub, star_one, Matrix.add_mul,
    Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hP]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  linear_combination hcoeff * pureState (groverUniform n k) i j

/-- Standard Grover diffusion operator `2 |s⟩⟨s| - I = -(groverDiff n k (-1))`. -/
@[expose] noncomputable def stdGroverDiff (n k : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
  -(groverDiff n k (-1))

theorem stdGroverDiff_mem_unitary {n k : ℕ} (hn : 0 < n) (hk : n ≤ 2 ^ k) :
    stdGroverDiff n k ∈ Matrix.unitaryGroup (Fin (2 ^ k)) ℂ := by
  have h := groverDiff_mem_unitary hn hk (ζ := -1) (by simp)
  rw [Matrix.mem_unitaryGroup_iff'] at h ⊢
  simpa [stdGroverDiff] using h

theorem stdGroverDiff_eq_two_smul_sub_one (n k : ℕ) :
    stdGroverDiff n k = (2 : ℂ) • pureState (groverUniform n k) - 1 := by
  ext a b; simp [stdGroverDiff, groverDiff]; ring

theorem groverUniform_ofLp_of_lt {n k : ℕ} {i : Fin (2 ^ k)} (hi : i.val < n) :
    (groverUniform n k).ofLp i = ((Real.sqrt n : ℝ)⁻¹ : ℂ) := by
  simp [groverUniform, hi]

theorem groverUniform_ofLp_of_not_lt {n k : ℕ} {i : Fin (2 ^ k)} (hi : ¬ i.val < n) :
    (groverUniform n k).ofLp i = 0 := by
  simp [groverUniform, hi]

theorem groverUniform_ofLp (n k : ℕ) (i : Fin (2 ^ k)) :
    (groverUniform n k).ofLp i = if i.val < n then ((Real.sqrt n : ℝ)⁻¹ : ℂ) else 0 :=
  rfl

theorem groverDiff_mulVec_apply (n k : ℕ) (ζ : ℂ) (v : Fin (2 ^ k) → ℂ) (i : Fin (2 ^ k)) :
    (groverDiff n k ζ *ᵥ v) i = v i + (ζ - 1) * (pureState (groverUniform n k) *ᵥ v) i := by
  rw [groverDiff, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]

/-- Diagonal phase-oracle unitary `U_z(ζ)` multiplying `|i⟩` (`i < n, z i = true`) by `ζ`. -/
@[expose] noncomputable def phaseOracle (n k : ℕ) (ζ : ℂ) (z : Fin n → Bool) :
    Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
  Matrix.diagonal fun i ↦ if hi : i.val < n then (if z ⟨i.val, hi⟩ then ζ else 1) else 1

theorem phaseOracle_mulVec_apply (n k : ℕ) (ζ : ℂ) (z : Fin n → Bool) (v : Fin (2 ^ k) → ℂ)
    (i : Fin (2 ^ k)) :
    (phaseOracle n k ζ z *ᵥ v) i =
      (if hi : i.val < n then (if z ⟨i.val, hi⟩ then ζ else 1) else 1) * v i := by
  simp [phaseOracle, Matrix.mulVec_diagonal]

theorem phaseOracle_mem_unitary {n k : ℕ} {ζ : ℂ} (hζ : ‖ζ‖ = 1) (z : Fin n → Bool) :
    phaseOracle n k ζ z ∈ Matrix.unitaryGroup (Fin (2 ^ k)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hζc : (starRingEnd ℂ) ζ * ζ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
    norm_num
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [phaseOracle, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.diagonal_apply]
  rw [Finset.sum_eq_single i (fun m _ hm ↦ by simp [hm]) (by simp)]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    by_cases h : i.val < n
    · simp only [h, ↓reduceDIte]
      rcases Bool.eq_false_or_eq_true (z ⟨i.val, h⟩) with hz | hz <;> simp [hz, hζc]
    · simp [h]
  · simp [hij]

theorem phaseOracle_neg_one_mul (n k : ℕ) (x y : Fin n → Bool) :
    phaseOracle n k (-1) x * phaseOracle n k (-1) y =
      phaseOracle n k (-1) (fun i ↦ xor (x i) (y i)) := by
  ext i j
  simp only [phaseOracle, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    by_cases h : i.val < n
    · simp only [h, ↓reduceDIte]
      rcases Bool.eq_false_or_eq_true (x ⟨i.val, h⟩) with hx | hx <;>
        rcases Bool.eq_false_or_eq_true (y ⟨i.val, h⟩) with hy | hy <;>
        simp [hx, hy]
    · simp only [h, ↓reduceDIte, mul_one]
  · simp [hij]

/-- Unitary `U` on `Fin 1 × Fin d` whose `(0, 0)` column is a given unit vector `ψ : ℂ^d`. -/
theorem exists_prep_unitary_vec {d : ℕ} (hd : 0 < d) (ψ : EuclideanSpace ℂ (Fin d))
    (hψ : ‖ψ‖ = 1) :
    ∃ U : Matrix (Fin 1 × Fin d) (Fin 1 × Fin d) ℂ,
      U ∈ Matrix.unitaryGroup (Fin 1 × Fin d) ℂ ∧
      ∀ i : Fin d, U (0, i) (0, ⟨0, hd⟩) = ψ.ofLp i := by
  let i₀ : Fin d := ⟨0, hd⟩
  let v : Fin d → EuclideanSpace ℂ (Fin d) := fun _ ↦ ψ
  have hO : Orthonormal ℂ (({i₀} : Set (Fin d)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    rw [Set.mem_singleton_iff] at ha hb
    subst ha; subst hb
    simp [v, inner_self_eq_norm_sq_to_K, hψ]
  obtain ⟨b', hb'⟩ := hO.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin d))
  have hb'0 : b' i₀ = ψ := hb' i₀ (Set.mem_singleton i₀)
  let U : Matrix (Fin 1 × Fin d) (Fin 1 × Fin d) ℂ := Matrix.of fun p q ↦ (b' q.2).ofLp p.2
  refine ⟨U, ?_, fun i ↦ by
    simp only [U, Matrix.of_apply]
    exact congrArg (fun u : EuclideanSpace ℂ (Fin d) ↦ u.ofLp i) hb'0⟩
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
  have ha : a₁ = a₂ := Subsingleton.elim a₁ a₂
  subst ha
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose, U, Matrix.of_apply,
    Prod.mk.injEq, true_and]
  have hinner : ∑ j : Fin d, star ((b' k₁).ofLp j) * (b' k₂).ofLp j = inner ℂ (b' k₁) (b' k₂) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hinner, orthonormal_iff_ite.mp b'.orthonormal k₁ k₂]

/-- Swap-and-apply unitary on `(Fin (2 ^ l) × R) × Fin (2 ^ l)` that applies `W` to `Fin (2 ^ l)`
and swaps it into the fresh `l`-qubit message register (leaving the old register in `|0⟩`). -/
@[expose] noncomputable def transferUnitary {R : Type} [DecidableEq R] (l : ℕ)
    (W : Matrix (Fin (2 ^ l)) (Fin (2 ^ l)) ℂ) :
    Matrix ((Fin (2 ^ l) × R) × Fin (2 ^ l)) ((Fin (2 ^ l) × R) × Fin (2 ^ l)) ℂ :=
  Matrix.of fun p q ↦
    if p.1.2 = q.1.2 ∧ p.1.1 = q.2 then W p.2 q.1.1 else 0

theorem transferUnitary_mem_unitary {R : Type} [Fintype R] [DecidableEq R] (l : ℕ)
    {W : Matrix (Fin (2 ^ l)) (Fin (2 ^ l)) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin (2 ^ l)) ℂ) :
    transferUnitary (R := R) l W ∈ Matrix.unitaryGroup ((Fin (2 ^ l) × R) × Fin (2 ^ l)) ℂ := by
  have hWW : Wᴴ * W = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨⟨i₁, r₁⟩, m₁⟩ ⟨⟨i₂, r₂⟩, m₂⟩
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, transferUnitary,
    Matrix.of_apply]
  by_cases hrm : r₁ = r₂ ∧ m₁ = m₂
  · rcases hrm with ⟨rfl, rfl⟩
    simp only [Prod.mk.injEq, and_true]
    rw [Finset.sum_eq_single (m₁, r₁)
      (fun ⟨a, b⟩ _ hab ↦ Finset.sum_eq_zero fun j _ ↦ by
        have : ¬ (b = r₁ ∧ a = m₁) := fun ⟨h1, h2⟩ ↦ hab (Prod.ext h2 h1)
        simp [this]) (by simp)]
    simp only [and_self, ↓reduceIte]
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrFun (congrFun hWW i₁) i₂
  · have hne : ((i₁, r₁), m₁) ≠ ((i₂, r₂), m₂) := fun h ↦
      hrm ⟨congrArg (fun p ↦ p.1.2) h, congrArg Prod.snd h⟩
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun ⟨a, b⟩ _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases h1 : b = r₁ ∧ a = m₁
    · simp only [h1.1, h1.2, hrm, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, star_zero, zero_mul]

/-- Indicator state on `((Fin (2 ^ l) × A) × B)` holding `ψ : ℂ^{2^l}` in Alice's active register
and `|a₀⟩, |b₀⟩` in the ancillary registers. -/
@[expose] noncomputable def aliceHold {A B : Type} [DecidableEq A]
    [DecidableEq B] {l : ℕ} (a₀ : A) (b₀ : B) (ψ : Fin (2 ^ l) → ℂ) :
    EuclideanSpace ℂ ((Fin (2 ^ l) × A) × B) :=
  WithLp.toLp 2 fun p ↦ if p.1.2 = a₀ ∧ p.2 = b₀ then ψ p.1.1 else 0

/-- Indicator state on `(A × (Fin (2 ^ l) × B))` holding `ψ : ℂ^{2^l}` in Bob's active register
and `|a₀⟩, |b₀⟩` in the ancillary registers. -/
@[expose] noncomputable def bobHold {A B : Type} [DecidableEq A]
    [DecidableEq B] {l : ℕ} (a₀ : A) (b₀ : B) (ψ : Fin (2 ^ l) → ℂ) :
    EuclideanSpace ℂ (A × (Fin (2 ^ l) × B)) :=
  WithLp.toLp 2 fun p ↦ if p.1 = a₀ ∧ p.2.2 = b₀ then ψ p.2.1 else 0

theorem aliceHold_ofLp {A B : Type} [DecidableEq A] [DecidableEq B] {l : ℕ}
    (a₀ : A) (b₀ : B) (ψ : Fin (2 ^ l) → ℂ) (p : (Fin (2 ^ l) × A) × B) :
    (aliceHold a₀ b₀ ψ).ofLp p = if p.1.2 = a₀ ∧ p.2 = b₀ then ψ p.1.1 else 0 :=
  rfl

theorem bobHold_ofLp {A B : Type} [DecidableEq A] [DecidableEq B] {l : ℕ}
    (a₀ : A) (b₀ : B) (ψ : Fin (2 ^ l) → ℂ) (p : A × (Fin (2 ^ l) × B)) :
    (bobHold a₀ b₀ ψ).ofLp p = if p.1 = a₀ ∧ p.2.2 = b₀ then ψ p.2.1 else 0 :=
  rfl

theorem aliceStep_transferUnitary {A B : Type} [Fintype A] [DecidableEq A]
    [DecidableEq B] (l : ℕ) (W : Matrix (Fin (2 ^ l)) (Fin (2 ^ l)) ℂ) (a₀ : A) (b₀ : B)
    (ψ : Fin (2 ^ l) → ℂ) :
    aliceStep l (transferUnitary (R := A) l W) (aliceHold a₀ b₀ ψ) =
      bobHold (⟨0, Nat.two_pow_pos l⟩, a₀) b₀ (W *ᵥ ψ) := by
  ext ⟨⟨i, a⟩, ⟨m, b⟩⟩
  rw [aliceStep_apply]
  simp only [transferUnitary, Matrix.of_apply, aliceHold, bobHold, WithLp.ofLp_toLp,
    Prod.mk.injEq, Fintype.sum_prod_type]
  by_cases hcond : (i = ⟨0, Nat.two_pow_pos l⟩ ∧ a = a₀) ∧ b = b₀
  · rcases hcond with ⟨⟨rfl, rfl⟩, rfl⟩
    simp only [and_self, ↓reduceIte, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single a (fun a' _ ha' ↦ by simp [ha']) (by simp)]
    simp
  · simp only [hcond, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun a' _ ↦ ?_
    by_cases h1 : a = a' ∧ i = ⟨0, Nat.two_pow_pos l⟩
    · by_cases h2 : a' = a₀ ∧ b = b₀
      · exfalso; exact hcond ⟨⟨h1.2, h1.1.trans h2.1⟩, h2.2⟩
      · simp only [h2, ↓reduceIte, mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul]

theorem bobStep_transferUnitary {A B : Type} [Fintype B] [DecidableEq A]
    [DecidableEq B] (l : ℕ) (W : Matrix (Fin (2 ^ l)) (Fin (2 ^ l)) ℂ) (a₀ : A) (b₀ : B)
    (ψ : Fin (2 ^ l) → ℂ) :
    bobStep l (transferUnitary (R := B) l W) (bobHold a₀ b₀ ψ) =
      aliceHold a₀ (⟨0, Nat.two_pow_pos l⟩, b₀) (W *ᵥ ψ) := by
  ext ⟨⟨m, a⟩, ⟨i, b⟩⟩
  rw [bobStep_apply]
  simp only [transferUnitary, Matrix.of_apply, aliceHold, bobHold, WithLp.ofLp_toLp,
    Prod.mk.injEq, Fintype.sum_prod_type]
  by_cases hcond : a = a₀ ∧ i = ⟨0, Nat.two_pow_pos l⟩ ∧ b = b₀
  · rcases hcond with ⟨rfl, rfl, rfl⟩
    simp only [and_self, ↓reduceIte, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [hb']) (by simp)]
    simp
  · simp only [hcond, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun b' _ ↦ ?_
    by_cases h1 : b = b' ∧ i = ⟨0, Nat.two_pow_pos l⟩
    · by_cases h2 : a = a₀ ∧ b' = b₀
      · exfalso; exact hcond ⟨h2.1, h1.2, h1.1.trans h2.2⟩
      · simp only [h2, ↓reduceIte, mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul]

/-- Permutation bijection copying `(i, x_i)` into `Fin (2 ^ (k + 1)) ≃ Fin (2 ^ k) × Fin 2`. -/
@[expose] def copyBitEquiv (n k : ℕ) (x : Fin n → Bool) :
    Fin (2 ^ k) × Fin (2 ^ (k + 1)) ≃ Fin (2 ^ k) × Fin (2 ^ (k + 1)) :=
  let e : Fin (2 ^ (k + 1)) ≃ Fin (2 ^ k) × Fin 2 :=
    (finCongr (pow_succ 2 k)).trans finProdFinEquiv.symm
  let xorBit (i : Fin (2 ^ k)) (b : Fin 2) : Fin 2 :=
    if hi : i.val < n then (if x ⟨i.val, hi⟩ then ⟨1 - b.val, by omega⟩ else b) else b
  let xorIdx (i j : Fin (2 ^ k)) : Fin (2 ^ k) :=
    ⟨(i.val + j.val) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
  let invIdx (i j : Fin (2 ^ k)) : Fin (2 ^ k) :=
    ⟨(j.val + 2 ^ k - i.val) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
  { toFun := fun ⟨i, m⟩ ↦ let (j, b) := e m; (i, e.symm (xorIdx i j, xorBit i b))
    invFun := fun ⟨i, m⟩ ↦ let (j, b) := e m; (i, e.symm (invIdx i j, xorBit i b))
    left_inv := fun ⟨i, m⟩ ↦ by
      dsimp only
      simp only [Equiv.apply_symm_apply]
      have h1 : invIdx i (xorIdx i (e m).1) = (e m).1 := by
        ext; dsimp [invIdx, xorIdx]
        have hi := i.isLt; have hj := (e m).1.isLt
        by_cases hsum : i.val + (e m).1.val < 2 ^ k
        · rw [Nat.mod_eq_of_lt hsum, show i.val + (e m).1.val + 2 ^ k - i.val =
            (e m).1.val + 2 ^ k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        · have hmod : (i.val + (e m).1.val) % 2 ^ k = i.val + (e m).1.val - 2 ^ k := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod, show i.val + (e m).1.val - 2 ^ k + 2 ^ k - i.val = (e m).1.val by omega,
            Nat.mod_eq_of_lt hj]
      have h2 : xorBit i (xorBit i (e m).2) = (e m).2 := by
        dsimp [xorBit]
        by_cases hi : i.val < n
        · simp only [hi, ↓reduceDIte]
          by_cases hx : x ⟨i.val, hi⟩ = true
          · simp only [hx, ↓reduceIte]; ext; dsimp; omega
          · simp [hx]
        · simp only [hi, ↓reduceDIte]
      rw [h1, h2, Prod.mk.eta, Equiv.symm_apply_apply]
    right_inv := fun ⟨i, m⟩ ↦ by
      dsimp only
      simp only [Equiv.apply_symm_apply]
      have h1 : xorIdx i (invIdx i (e m).1) = (e m).1 := by
        ext; dsimp [invIdx, xorIdx]
        have hi := i.isLt; have hj := (e m).1.isLt
        by_cases hle : i.val ≤ (e m).1.val
        · have hmod : ((e m).1.val + 2 ^ k - i.val) % 2 ^ k = (e m).1.val - i.val := by
            rw [show (e m).1.val + 2 ^ k - i.val = ((e m).1.val - i.val) + 2 ^ k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod, show i.val + ((e m).1.val - i.val) = (e m).1.val by omega,
            Nat.mod_eq_of_lt hj]
        · have hmod : ((e m).1.val + 2 ^ k - i.val) % 2 ^ k = (e m).1.val + 2 ^ k - i.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [hmod, show i.val + ((e m).1.val + 2 ^ k - i.val) = (e m).1.val + 2 ^ k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      have h2 : xorBit i (xorBit i (e m).2) = (e m).2 := by
        dsimp [xorBit]
        by_cases hi : i.val < n
        · simp only [hi, ↓reduceDIte]
          by_cases hx : x ⟨i.val, hi⟩ = true
          · simp only [hx, ↓reduceIte]; ext; dsimp; omega
          · simp [hx]
        · simp only [hi, ↓reduceDIte]
      rw [h1, h2, Prod.mk.eta, Equiv.symm_apply_apply] }

theorem copyBitEquiv_zero (n k : ℕ) (x : Fin n → Bool) (i : Fin (2 ^ k)) :
    copyBitEquiv n k x (i, ⟨0, Nat.two_pow_pos (k + 1)⟩) =
      (i, ((finCongr (pow_succ 2 k)).trans finProdFinEquiv.symm).symm
        (i, if hi : i.val < n then (if x ⟨i.val, hi⟩ then ⟨1, by omega⟩ else 0) else 0)) := by
  simp only [copyBitEquiv, Equiv.coe_fn_mk, Prod.mk.injEq, true_and]
  congr 1; ext
  · simp [Nat.mod_eq_of_lt i.isLt]
  · split_ifs <;> rfl

/-- Final check-and-send Alice step (deferred measurement): Alice applies `W x` to `Fin (2 ^ k)`,
XOR-copies `(i, x_i)` into `Fin (2 ^ (k + 1))` and sends those `k + 1` qubits to Bob, who checks
whether `b = y_i`. -/
@[expose] noncomputable def finalCheckProto {n k : ℕ} {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (W : (Fin n → Bool) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (hW : ∀ x, W x ∈ Matrix.unitaryGroup (Fin (2 ^ k)) ℂ) :
    QuantumProtocol (Fin n → Bool) (Fin n → Bool) Bool (Fin (2 ^ k) × A) B :=
  let e : Fin (2 ^ (k + 1)) ≃ Fin (2 ^ k) × Fin 2 :=
    (finCongr (pow_succ 2 k)).trans finProdFinEquiv.symm
  let copyP (x : Fin n → Bool) : Matrix ((Fin (2 ^ k) × A) × Fin (2 ^ (k + 1)))
      ((Fin (2 ^ k) × A) × Fin (2 ^ (k + 1))) ℂ :=
    Matrix.of fun p q ↦
      if p.1.2 = q.1.2 ∧ (p.1.1, p.2) = copyBitEquiv n k x (q.1.1, q.2) then 1 else 0
  let Wext (x : Fin n → Bool) : Matrix ((Fin (2 ^ k) × A) × Fin (2 ^ (k + 1)))
      ((Fin (2 ^ k) × A) × Fin (2 ^ (k + 1))) ℂ :=
    Matrix.of fun p q ↦ if p.1.2 = q.1.2 ∧ p.2 = q.2 then W x p.1.1 q.1.1 else 0
  let hcopyP (x : Fin n → Bool) :
      copyP x ∈ Matrix.unitaryGroup ((Fin (2 ^ k) × A) × Fin (2 ^ (k + 1))) ℂ := by
    let σ : ((Fin (2 ^ k) × A) × Fin (2 ^ (k + 1))) ≃
        ((Fin (2 ^ k) × A) × Fin (2 ^ (k + 1))) :=
      { toFun := fun ⟨⟨i, a⟩, m⟩ ↦ let r := copyBitEquiv n k x (i, m); ((r.1, a), r.2)
        invFun := fun ⟨⟨i, a⟩, m⟩ ↦ let r := (copyBitEquiv n k x).symm (i, m); ((r.1, a), r.2)
        left_inv := fun ⟨⟨i, a⟩, m⟩ ↦ by simp
        right_inv := fun ⟨⟨i, a⟩, m⟩ ↦ by simp }
    have hEq : copyP x = Matrix.of fun p q ↦ if p = σ q then (1 : ℂ) else 0 := by
      ext ⟨⟨i₁, a₁⟩, m₁⟩ ⟨⟨i₂, a₂⟩, m₂⟩
      simp only [copyP, σ, Matrix.of_apply, Equiv.coe_fn_mk, Prod.mk.injEq]
      by_cases h : a₁ = a₂ ∧ i₁ = (copyBitEquiv n k x (i₂, m₂)).1 ∧
          m₁ = (copyBitEquiv n k x (i₂, m₂)).2
      · rcases h with ⟨rfl, h1, h2⟩; simp [h1, h2]
      · have hne1 : ¬ (a₁ = a₂ ∧ (i₁, m₁) = copyBitEquiv n k x (i₂, m₂)) :=
          fun ⟨ha, hp⟩ ↦ h ⟨ha, congrArg Prod.fst hp, congrArg Prod.snd hp⟩
        have hne2 : ¬ ((i₁ = (copyBitEquiv n k x (i₂, m₂)).1 ∧ a₁ = a₂) ∧
            m₁ = (copyBitEquiv n k x (i₂, m₂)).2) := fun ⟨⟨h1, ha⟩, h2⟩ ↦ h ⟨ha, h1, h2⟩
        simp only [hne1, hne2, ↓reduceIte]
    rw [hEq, Matrix.mem_unitaryGroup_iff']
    ext p q
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ p)
      (fun r _ hr ↦ by simp only [hr, ↓reduceIte, star_zero, zero_mul]) (by simp)]
    simp [σ.injective.eq_iff]
  let hWext (x : Fin n → Bool) :
      Wext x ∈ Matrix.unitaryGroup ((Fin (2 ^ k) × A) × Fin (2 ^ (k + 1))) ℂ := by
    have hWW : (W x)ᴴ * W x = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hW x)
    rw [Matrix.mem_unitaryGroup_iff']
    ext ⟨⟨i₁, a₁⟩, m₁⟩ ⟨⟨i₂, a₂⟩, m₂⟩
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Wext, Matrix.of_apply]
    by_cases ham : a₁ = a₂ ∧ m₁ = m₂
    · rcases ham with ⟨rfl, rfl⟩
      simp only [Prod.mk.injEq, and_true]
      rw [Fintype.sum_prod_type]
      have h1 : ∀ i : Fin (2 ^ k), (∑ a : A, ∑ m : Fin (2 ^ (k + 1)),
          star (if a = a₁ ∧ m = m₁ then W x i i₁ else 0) *
          (if a = a₁ ∧ m = m₁ then W x i i₂ else 0)) = star (W x i i₁) * W x i i₂ := fun i ↦ by
        rw [Finset.sum_eq_single a₁ (fun a _ ha ↦ Finset.sum_eq_zero fun m _ ↦ by simp [ha])
          (by simp)]
        rw [Finset.sum_eq_single m₁ (fun m _ hm ↦ by simp [hm]) (by simp)]
        simp
      simp_rw [h1]
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
        congrFun (congrFun hWW i₁) i₂
    · have hne : ((i₁, a₁), m₁) ≠ ((i₂, a₂), m₂) := fun h ↦
        ham ⟨congrArg (fun p ↦ p.1.2) h, congrArg Prod.snd h⟩
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun ⟨i, a⟩ _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases h1 : a = a₁ ∧ m = m₁
      · simp only [h1.1, h1.2, ham, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, star_zero, zero_mul]
  let isEq (y : Fin n → Bool) (m : Fin (2 ^ (k + 1))) : Bool :=
    let (i, b) := e m
    if hi : i.val < n then decide ((b.val == 1) = y ⟨i.val, hi⟩) else true
  let meas (y : Fin n → Bool) : POVM Bool (Fin (2 ^ (k + 1)) × B) :=
    { effect := fun b ↦ Matrix.diagonal fun p ↦ if isEq y p.1 = b then 1 else 0
      posSemidef := fun b ↦ Matrix.posSemidef_diagonal_iff.mpr fun p ↦ by
        split_ifs <;> norm_num
      sum_effect := by
        rw [Fintype.sum_bool]
        ext p q
        by_cases hpq : p = q
        · subst hpq; cases h : isEq y p.1 <;> simp [h]
        · simp [Matrix.diagonal_apply_ne _ hpq, Matrix.one_apply_ne hpq] }
  QuantumProtocol.alice (k + 1) (fun x ↦ copyP x * Wext x)
    (fun x ↦ Submonoid.mul_mem _ (hcopyP x) (hWext x)) (.finish meas)

theorem finalCheckProto_correct {n k : ℕ} {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (W : (Fin n → Bool) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (hW : ∀ x, W x ∈ Matrix.unitaryGroup (Fin (2 ^ k)) ℂ)
    (x y : Fin n → Bool) (a₀ : A) (b₀ : B) (ψ : Fin (2 ^ k) → ℂ)
    (hnorm : ‖aliceHold a₀ b₀ ψ‖ = 1)
    (hsupp : ∀ i : Fin (2 ^ k), ¬ (i.val < n) → (W x *ᵥ ψ) i = 0)
    (hzero_eq : x ≠ y → ∀ (i : Fin (2 ^ k)) (hi : i.val < n),
      x ⟨i.val, hi⟩ = y ⟨i.val, hi⟩ → (W x *ᵥ ψ) i = 0) :
    (finalCheckProto (A := A) (B := B) W hW).outProb x y (aliceHold a₀ b₀ ψ)
      (promiseEqFun x y) = 1 := by
  let e : Fin (2 ^ (k + 1)) ≃ Fin (2 ^ k) × Fin 2 :=
    (finCongr (pow_succ 2 k)).trans finProdFinEquiv.symm
  let isEq (m : Fin (2 ^ (k + 1))) : Bool :=
    let (i, b) := e m
    if hi : i.val < n then decide ((b.val == 1) = y ⟨i.val, hi⟩) else true
  let msgOf (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
    e.symm (i, if hi : i.val < n then (if x ⟨i.val, hi⟩ then ⟨1, by omega⟩ else 0) else 0)
  have hcopy0 : ∀ i : Fin (2 ^ k),
      copyBitEquiv n k x (i, ⟨0, Nat.two_pow_pos (k + 1)⟩) = (i, msgOf i) := fun i ↦ by
    simp only [copyBitEquiv, Equiv.coe_fn_mk, msgOf, Prod.mk.injEq, true_and]
    congr 1; ext
    · simp [Nat.mod_eq_of_lt i.isLt]
    · split_ifs <;> rfl
  have hsum := (finalCheckProto (A := A) (B := B) W hW).sum_outProb x y (aliceHold a₀ b₀ ψ)
  rw [Fintype.sum_bool, hnorm, one_pow] at hsum
  -- Compute `outProb ... target` explicitly via diagonal POVM formula:
  have hprob_form : ∀ target : Bool,
      (finalCheckProto (A := A) (B := B) W hW).outProb x y (aliceHold a₀ b₀ ψ) target =
      ∑ m : Fin (2 ^ (k + 1)), ∑ b : B,
        if isEq m = target then
          ∑ i : Fin (2 ^ k), ∑ a : A,
            if a = a₀ ∧ b = b₀ ∧ m = msgOf i then ‖(W x *ᵥ ψ) i‖ ^ 2 else 0
        else 0 := fun target ↦ by
    dsimp only [finalCheckProto]
    rw [QuantumProtocol.outProb_alice, QuantumProtocol.outProb_finish]
    dsimp only [POVM.densityProb]
    rw [Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (m, b)
      (fun q _ hq ↦ by simp [Matrix.diagonal_apply_ne _ (Ne.symm hq)]) (by simp)]
    rw [Matrix.diagonal_apply_eq]
    simp only [partialTraceLeft_apply, pureState_apply, Fintype.sum_prod_type]
    change ((if isEq m = target then (1 : ℂ) else 0) * _).re = _
    by_cases hm : isEq m = target
    · simp only [hm, ↓reduceIte, one_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hent : (aliceStep (k + 1)
          ((Matrix.of fun p q : (Fin (2 ^ k) × A) × Fin (2 ^ (k + 1)) ↦
              if p.1.2 = q.1.2 ∧ (p.1.1, p.2) = copyBitEquiv n k x (q.1.1, q.2) then
                (1 : ℂ) else 0) *
            Matrix.of fun p q : (Fin (2 ^ k) × A) × Fin (2 ^ (k + 1)) ↦
              if p.1.2 = q.1.2 ∧ p.2 = q.2 then W x p.1.1 q.1.1 else 0)
          (aliceHold a₀ b₀ ψ)).ofLp ((i, a), (m, b)) =
          if a = a₀ ∧ b = b₀ ∧ m = msgOf i then (W x *ᵥ ψ) i else 0 := by
        rw [aliceStep_apply, Fintype.sum_prod_type]
        have hU0 : ∀ (i' : Fin (2 ^ k)) (a' : A),
            ((Matrix.of fun p q : (Fin (2 ^ k) × A) × Fin (2 ^ (k + 1)) ↦
                if p.1.2 = q.1.2 ∧ (p.1.1, p.2) = copyBitEquiv n k x (q.1.1, q.2) then
                  (1 : ℂ) else 0) *
              Matrix.of fun p q : (Fin (2 ^ k) × A) × Fin (2 ^ (k + 1)) ↦
                if p.1.2 = q.1.2 ∧ p.2 = q.2 then W x p.1.1 q.1.1 else 0)
              ((i, a), m) ((i', a'), ⟨0, Nat.two_pow_pos (k + 1)⟩) =
            if a = a' ∧ m = msgOf i then W x i i' else 0 := fun i' a' ↦ by
          rw [Matrix.mul_apply]
          rw [Finset.sum_eq_single ((i, a'), ⟨0, Nat.two_pow_pos (k + 1)⟩)]
          · simp only [Matrix.of_apply, and_self, ↓reduceIte, hcopy0, Prod.mk.injEq, true_and]
            split_ifs <;> simp
          · rintro ⟨⟨j, a''⟩, r⟩ _ hne
            simp only [Matrix.of_apply]
            by_cases h2 : a'' = a' ∧ r = ⟨0, Nat.two_pow_pos (k + 1)⟩
            · rcases h2 with ⟨rfl, rfl⟩
              have hj : j ≠ i := fun hj ↦ hne (by subst hj; rfl)
              have hne' : ¬ (a = a'' ∧ (i, m) =
                  copyBitEquiv n k x (j, ⟨0, Nat.two_pow_pos (k + 1)⟩)) := fun ⟨_, hp⟩ ↦
                hj (congrArg Prod.fst hp).symm
              simp only [hne', ↓reduceIte, zero_mul]
            · simp only [h2, ↓reduceIte, mul_zero]
          · simp
        dsimp only [aliceHold]
        simp_rw [hU0]
        by_cases hcond : a = a₀ ∧ b = b₀ ∧ m = msgOf i
        · rcases hcond with ⟨rfl, rfl, rfl⟩
          simp only [and_self, ↓reduceIte, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          rw [Finset.sum_eq_single a (fun a' _ ha' ↦ by simp [ha']) (by simp)]
          simp
        · simp only [hcond, ↓reduceIte]
          refine Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun a' _ ↦ ?_
          by_cases h1 : a = a' ∧ m = msgOf i
          · by_cases h2 : a' = a₀ ∧ b = b₀
            · exfalso; exact hcond ⟨h1.1.trans h2.1, h2.2, h1.2⟩
            · simp only [h2, ↓reduceIte, mul_zero]
          · simp only [h1, ↓reduceIte, zero_mul]
      rw [hent]
      split_ifs
      · rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      · simp
    · simp only [hm, ↓reduceIte, zero_mul, Complex.zero_re]
  -- Show the WRONG outcome has probability `0`, so the right outcome has probability `1`!
  by_cases hxy : x = y
  · subst hxy
    simp only [promiseEqFun_apply, decide_true]
    have hfalse0 :
        (finalCheckProto (A := A) (B := B) W hW).outProb x x (aliceHold a₀ b₀ ψ) false = 0 := by
      rw [hprob_form false]
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with hm
      · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
        split_ifs with hcond
        · rcases hcond with ⟨_, _, rfl⟩
          by_cases hi : i.val < n
          · exfalso
            have hisEq : isEq (msgOf i) = true := by
              simp only [isEq, msgOf, Equiv.apply_symm_apply, hi, ↓reduceDIte]
              cases x ⟨i.val, hi⟩ <;> rfl
            rw [hisEq] at hm; exact Bool.false_ne_true hm.symm
          · rw [hsupp i hi, norm_zero, zero_pow two_ne_zero]
        · rfl
      · rfl
    linarith
  · simp only [promiseEqFun_apply, decide_eq_false hxy]
    have htrue0 :
        (finalCheckProto (A := A) (B := B) W hW).outProb x y (aliceHold a₀ b₀ ψ) true = 0 := by
      rw [hprob_form true]
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with hm
      · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
        split_ifs with hcond
        · rcases hcond with ⟨_, _, rfl⟩
          by_cases hi : i.val < n
          · have heq : x ⟨i.val, hi⟩ = y ⟨i.val, hi⟩ := by
              simp only [isEq, msgOf, Equiv.apply_symm_apply, hi, ↓reduceDIte,
                decide_eq_true_eq] at hm
              cases hx : x ⟨i.val, hi⟩ <;> simp [hx] at hm <;> exact hm.symm
            rw [hzero_eq hxy i hi heq, norm_zero, zero_pow two_ne_zero]
          · rw [hsupp i hi, norm_zero, zero_pow two_ne_zero]
        · rfl
      · rfl
    linarith

/-- One Grover iteration `G U_z` rotates `sin α |A⟩ + cos α |B⟩` by `+2 θ`. -/
private theorem grover_rotation_step {n k d : ℕ} (hn : 0 < n) (hk : n ≤ 2 ^ k) (hd1 : 1 ≤ d)
    (hdn : d < n) {z : Fin n → Bool} (hz : (Finset.univ.filter fun i : Fin n ↦ z i = true).card = d)
    (α : ℝ) :
    let θ := Real.arcsin (Real.sqrt ((d : ℝ) / n))
    let ψ (γ : ℝ) : Fin (2 ^ k) → ℂ := fun i ↦
      if hi : i.val < n then
        if z ⟨i.val, hi⟩ then ((Real.sin γ / Real.sqrt d : ℝ) : ℂ)
        else ((Real.cos γ / Real.sqrt ((n - d : ℕ) : ℝ) : ℝ) : ℂ)
      else 0
    stdGroverDiff n k *ᵥ (phaseOracle n k (-1) z *ᵥ ψ α) = ψ (α + 2 * θ) := by
  intro θ ψ
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hndR : (0 : ℝ) < ((n - d : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hdn
  have hsinθ : Real.sin θ = Real.sqrt ((d : ℝ) / n) := by
    refine Real.sin_arcsin ?_ ?_
    · linarith [Real.sqrt_nonneg ((d : ℝ) / n)]
    · rw [Real.sqrt_le_one, div_le_one hnR]; exact_mod_cast hdn.le
  have hcosθ : Real.cos θ = Real.sqrt (((n - d : ℕ) : ℝ) / n) := by
    rw [Real.cos_arcsin, Real.sq_sqrt (by positivity)]
    congr 1
    rw [Nat.cast_sub hdn.le]; field_simp [hnR.ne']
  have hcardT : (Finset.univ.filter fun i : Fin (2 ^ k) ↦
      ∃ hi : i.val < n, z ⟨i.val, hi⟩ = true).card = d := by
    rw [← hz]
    refine Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2.choose⟩)
      (fun i hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.choose_spec⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
      (fun j hj ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt, (Finset.mem_filter.mp hj).2⟩,
        Fin.ext rfl⟩)
  have hcardF : (Finset.univ.filter fun i : Fin (2 ^ k) ↦
      ∃ hi : i.val < n, z ⟨i.val, hi⟩ = false).card = n - d := by
    have hF_fin : (Finset.univ.filter fun i : Fin n ↦ z i = false).card = n - d := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun i ↦ z i = true)
      have heq : Finset.univ.filter (fun i : Fin n ↦ ¬ z i = true) =
          Finset.univ.filter (fun i : Fin n ↦ z i = false) := by ext i; cases z i <;> simp
      rw [heq, hz, Finset.card_univ, Fintype.card_fin] at htot
      omega
    rw [← hF_fin]
    refine Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2.choose⟩)
      (fun i hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.choose_spec⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
      (fun j hj ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt, (Finset.mem_filter.mp hj).2⟩,
        Fin.ext rfl⟩)
  -- Compute `⟨s | U_z | ψ α⟩ = cos(α + θ)`.
  have hdot : ∑ j : Fin (2 ^ k), star ((groverUniform n k).ofLp j) *
      (phaseOracle n k (-1) z *ᵥ ψ α) j = ((Real.cos (α + θ) : ℝ) : ℂ) := by
    have hterm : ∀ j : Fin (2 ^ k),
        star ((groverUniform n k).ofLp j) * (phaseOracle n k (-1) z *ᵥ ψ α) j =
        (if ∃ hi : j.val < n, z ⟨j.val, hi⟩ = true then
          ((-(Real.sin α / Real.sqrt d) / Real.sqrt n : ℝ) : ℂ) else 0) +
        (if ∃ hi : j.val < n, z ⟨j.val, hi⟩ = false then
          (((Real.cos α / Real.sqrt ((n - d : ℕ) : ℝ)) / Real.sqrt n : ℝ) : ℂ) else 0) :=
      fun j ↦ by
        simp only [groverUniform, WithLp.ofLp_toLp, phaseOracle, Matrix.mulVec_diagonal, ψ]
        by_cases hj : j.val < n
        · cases hzj : z ⟨j.val, hj⟩
          · simp [hj, hzj, div_eq_mul_inv, mul_comm]
          · simp [hj, hzj, div_eq_mul_inv]; ring
        · simp [hj]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      hcardT, hcardF]
    norm_cast
    rw [Real.cos_add, hsinθ, hcosθ, Real.sqrt_div hdR.le, Real.sqrt_div hndR.le]
    have hsn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
    have hsd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hdR).ne'
    have hsnd : Real.sqrt ((n - d : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hndR).ne'
    field_simp [hsn, hsd, hsnd]
    ring_nf
    rw [Real.sq_sqrt hdR.le, Real.sq_sqrt hndR.le]; ring
  ext i
  have hGmul : (stdGroverDiff n k *ᵥ (phaseOracle n k (-1) z *ᵥ ψ α)) i =
      2 * (groverUniform n k).ofLp i * ((Real.cos (α + θ) : ℝ) : ℂ) -
        (phaseOracle n k (-1) z *ᵥ ψ α) i := by
    have h1 : stdGroverDiff n k = (2 : ℂ) • pureState (groverUniform n k) - 1 := by
      ext r c; simp [stdGroverDiff, groverDiff, pureState_apply]; ring
    rw [h1, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    congr 1
    rw [Matrix.mulVec, dotProduct, ← hdot, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [pureState_apply]; ring
  rw [hGmul]
  simp only [groverUniform, WithLp.ofLp_toLp, phaseOracle, Matrix.mulVec_diagonal, ψ]
  by_cases hi : i.val < n
  · cases hzi : z ⟨i.val, hi⟩
    · simp only [hi, hzi, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, one_mul]
      norm_cast
      have hsn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
      have hsnd : Real.sqrt ((n - d : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hndR).ne'
      have htrig : Real.cos (α + 2 * θ) = 2 * Real.cos (α + θ) * Real.cos θ - Real.cos α := by
        have h1 := Real.cos_add (α + θ) θ
        have h2 := Real.cos_sub (α + θ) θ
        have h3 : α + 2 * θ = (α + θ) + θ := by ring
        have h4 : (α + θ) - θ = α := by ring
        rw [h3, h1]; rw [h4] at h2; linarith
      rw [htrig, hcosθ, Real.sqrt_div hndR.le]
      field_simp [hsn, hsnd]
    · simp only [hi, hzi, ↓reduceDIte, ↓reduceIte]
      norm_cast
      have hsn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
      have hsd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hdR).ne'
      have htrig : Real.sin (α + 2 * θ) = 2 * Real.cos (α + θ) * Real.sin θ + Real.sin α := by
        have h1 := Real.sin_add (α + θ) θ
        have h2 := Real.sin_sub (α + θ) θ
        have h3 : α + 2 * θ = (α + θ) + θ := by ring
        have h4 : (α + θ) - θ = α := by ring
        rw [h3, h1]; rw [h4] at h2; linarith
      rw [htrig, hsinθ, Real.sqrt_div hdR.le]
      field_simp [hsn, hsd]
      simp only [Int.cast_negSucc, zero_add]; ring
  · simp [hi]

/-- After `m` Grover iterations `(G U_z)^m |s⟩`, the state is
`sin((2m + 1) θ) |A⟩ + cos((2m + 1) θ) |B⟩`. -/
theorem grover_iter_pow {n k d : ℕ} (hn : 0 < n) (hk : n ≤ 2 ^ k) (hd1 : 1 ≤ d)
    (hdn : d < n) {z : Fin n → Bool} (hz : (Finset.univ.filter fun i : Fin n ↦ z i = true).card = d)
    (m : ℕ) :
    let θ := Real.arcsin (Real.sqrt ((d : ℝ) / n))
    let ψ (γ : ℝ) : Fin (2 ^ k) → ℂ := fun i ↦
      if hi : i.val < n then
        if z ⟨i.val, hi⟩ then ((Real.sin γ / Real.sqrt d : ℝ) : ℂ)
        else ((Real.cos γ / Real.sqrt ((n - d : ℕ) : ℝ) : ℝ) : ℂ)
      else 0
    ((stdGroverDiff n k * phaseOracle n k (-1) z) ^ m) *ᵥ (groverUniform n k).ofLp =
      ψ ((2 * (m : ℝ) + 1) * θ) := by
  intro θ ψ
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hndR : (0 : ℝ) < ((n - d : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hdn
  have hsinθ : Real.sin θ = Real.sqrt ((d : ℝ) / n) := by
    refine Real.sin_arcsin (by linarith [Real.sqrt_nonneg ((d : ℝ) / n)]) ?_
    rw [Real.sqrt_le_one, div_le_one hnR]; exact_mod_cast hdn.le
  have hcosθ : Real.cos θ = Real.sqrt (((n - d : ℕ) : ℝ) / n) := by
    rw [Real.cos_arcsin, Real.sq_sqrt (by positivity)]
    congr 1; rw [Nat.cast_sub hdn.le]; field_simp [hnR.ne']
  induction m with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec, Nat.cast_zero, mul_zero, zero_add, one_mul]
    ext i
    simp only [groverUniform, WithLp.ofLp_toLp, ψ]
    by_cases hi : i.val < n
    · cases hzi : z ⟨i.val, hi⟩
      · simp only [hi, hzi, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        norm_cast; rw [hcosθ, Real.sqrt_div hndR.le]
        have hsnd : Real.sqrt ((n - d : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hndR).ne'
        field_simp [hsnd]
      · simp only [hi, hzi, ↓reduceDIte, ↓reduceIte]
        norm_cast; rw [hsinθ, Real.sqrt_div hdR.le]
        have hsd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hdR).ne'
        field_simp [hsd]
    · simp [hi]
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, ← Matrix.mulVec_mulVec]
    have hstep := grover_rotation_step hn hk hd1 hdn hz ((2 * (m : ℝ) + 1) * θ)
    convert hstep using 2
    push_cast; ring

/-- **Theorem (`thm:exact-grover-n/4`)**: for every positive integer `n` divisible by `4`,
the two-round exact quantum communication complexity of `PEQ-(n, n / 4)` is at most
`2 * ⌈log₂ n⌉ + 1` qubits. -/
theorem twoRoundQuantumCC_hammingDistGraph_quarter {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    rRoundQuantumCC 2 (promiseEqDomain (hammingDistGraph n (n / 4))) promiseEqFun ≤
      (2 * Nat.clog 2 n + 1 : ℕ) := by
  classical
  set k := Nat.clog 2 n
  have hk : n ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) n
  have hd1 : 1 ≤ n / 4 := by omega
  have hdn : n / 4 < n := by omega
  have hprep : ∀ y : Fin n → Bool, ∃ U : Matrix (Fin 1 × Fin (2 ^ k)) (Fin 1 × Fin (2 ^ k)) ℂ,
      U ∈ Matrix.unitaryGroup (Fin 1 × Fin (2 ^ k)) ℂ ∧
      ∀ i : Fin (2 ^ k), U (0, i) (0, ⟨0, Nat.two_pow_pos k⟩) =
        (phaseOracle n k (-1) y *ᵥ (groverUniform n k).ofLp) i := fun y ↦ by
    let ψ : EuclideanSpace ℂ (Fin (2 ^ k)) :=
      WithLp.toLp 2 (phaseOracle n k (-1) y *ᵥ (groverUniform n k).ofLp)
    have hψ : ‖ψ‖ = 1 := by
      have hsq : ‖ψ‖ ^ 2 = ‖groverUniform n k‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [ψ, phaseOracle, Matrix.mulVec_diagonal]
        split_ifs <;> simp
      rw [norm_groverUniform hn hk, one_pow] at hsq
      nlinarith [norm_nonneg ψ]
    exact exists_prep_unitary_vec (Nat.two_pow_pos k) ψ hψ
  choose Ubob hUbob hUbob_col using hprep
  let W : (Fin n → Bool) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
    fun x ↦ stdGroverDiff n k * phaseOracle n k (-1) x
  have hW : ∀ x, W x ∈ Matrix.unitaryGroup (Fin (2 ^ k)) ℂ := fun x ↦
    Submonoid.mul_mem _ (stdGroverDiff_mem_unitary hn hk) (phaseOracle_mem_unitary (by simp) x)
  let S : QuantumProtocol.Scheme (Fin n → Bool) (Fin n → Bool) Bool :=
    ⟨1, 1, Nat.zero_lt_one, Nat.zero_lt_one,
      QuantumProtocol.bob k Ubob hUbob (finalCheckProto (A := Fin 1) (B := Fin 1) W hW)⟩
  have hrounds : S.numRounds ≤ 2 := by
    simp [S, QuantumProtocol.Scheme.numRounds_eq, QuantumProtocol.numRounds_bob,
      QuantumProtocol.numRounds_alice, QuantumProtocol.numRounds_finish, finalCheckProto]
  have hqubits : S.numQubits = 2 * k + 1 := by
    simp only [S, QuantumProtocol.Scheme.numQubits_eq, QuantumProtocol.numQubits_bob,
      QuantumProtocol.numQubits_alice, QuantumProtocol.numQubits_finish, finalCheckProto]
    omega
  have hsol : S.SolvesExact (promiseEqDomain (hammingDistGraph n (n / 4))) promiseEqFun := by
    intro x y hxy
    simp only [QuantumProtocol.Scheme.prob_eq_outProb, S, QuantumProtocol.outProb_bob]
    have hbob_eq : bobStep k (Ubob y) S.initState =
        aliceHold (0 : Fin 1) (0 : Fin 1) (phaseOracle n k (-1) y *ᵥ (groverUniform n k).ofLp) := by
      ext ⟨⟨i, a⟩, b⟩
      have ha : a = 0 := Subsingleton.elim a 0
      have hb : b = 0 := Subsingleton.elim b 0
      subst ha; subst hb
      simp only [bobStep_apply, QuantumProtocol.Scheme.initState_eq_ket, ket_apply, aliceHold,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Prod.mk.injEq, and_self,
        ↓reduceIte]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Subsingleton.elim _ _) h), mul_one]
      exact hUbob_col y i
    rw [hbob_eq]
    have hnorm_hold : ‖aliceHold (0 : Fin 1) (0 : Fin 1)
        (phaseOracle n k (-1) y *ᵥ (groverUniform n k).ofLp)‖ = 1 := by
      rw [← hbob_eq, norm_bobStep k (hUbob y), S.norm_initState]
    have hWvec : W x *ᵥ (phaseOracle n k (-1) y *ᵥ (groverUniform n k).ofLp) =
        (stdGroverDiff n k * phaseOracle n k (-1) (fun i ↦ xor (x i) (y i))) *ᵥ
          (groverUniform n k).ofLp := by
      simp only [W, Matrix.mulVec_mulVec, Matrix.mul_assoc, phaseOracle_neg_one_mul]
    refine finalCheckProto_correct W hW x y 0 0 _ hnorm_hold ?_ ?_
    · intro i hi
      rw [hWvec]
      have h1 : stdGroverDiff n k = (2 : ℂ) • pureState (groverUniform n k) - 1 := by
        ext r c; simp [stdGroverDiff, groverDiff, pureState_apply]; ring
      rw [← Matrix.mulVec_mulVec, h1, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hg0 : (groverUniform n k).ofLp i = 0 := by simp [groverUniform, hi]
      have hp0 : (phaseOracle n k (-1) (fun j ↦ xor (x j) (y j)) *ᵥ
          (groverUniform n k).ofLp) i = 0 := by
        simp [phaseOracle, Matrix.mulVec_diagonal, groverUniform, hi]
      have hP0 : (pureState (groverUniform n k) *ᵥ
          (phaseOracle n k (-1) (fun j ↦ xor (x j) (y j)) *ᵥ (groverUniform n k).ofLp)) i = 0 := by
        rw [Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [pureState_apply, hg0]
      rw [hP0, hp0]; ring
    · intro hne i hi heq
      change x = y ∨ (hammingDistGraph n (n / 4)).Adj x y at hxy
      rcases hxy with rfl | hadj
      · exact absurd rfl hne
      have hzcard : (Finset.univ.filter fun j : Fin n ↦ xor (x j) (y j) = true).card = n / 4 := by
        have hfilt : (Finset.univ.filter fun j : Fin n ↦ xor (x j) (y j) = true) =
            Finset.univ.filter fun j : Fin n ↦ x j ≠ y j := by
          ext j; cases x j <;> cases y j <;> simp
        rw [hfilt]; exact hadj.2
      have hiter := grover_iter_pow hn hk hd1 hdn hzcard 1
      rw [pow_one] at hiter
      rw [hWvec, hiter]
      have hθ : Real.arcsin (Real.sqrt ((n / 4 : ℕ) / (n : ℝ))) = Real.pi / 6 := by
        have hrat : ((n / 4 : ℕ) : ℝ) / (n : ℝ) = (1 / 2) ^ 2 := by
          obtain ⟨m, rfl⟩ := h4
          rw [show 4 * m / 4 = m by omega]; push_cast
          have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hm]; ring
        rw [hrat, Real.sqrt_sq (by norm_num), ← Real.sin_pi_div_six,
          Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
      have hcos0 :
          Real.cos ((2 * (1 : ℕ) + 1) * Real.arcsin (Real.sqrt ((n / 4 : ℕ) / (n : ℝ)))) = 0 := by
        rw [hθ]; norm_num
        rw [show (3 : ℝ) * (Real.pi / 6) = Real.pi / 2 by ring, Real.cos_pi_div_two]
      have hxorf : xor (x ⟨i.val, hi⟩) (y ⟨i.val, hi⟩) = false := by
        rw [heq]; cases y ⟨i.val, hi⟩ <;> rfl
      simp only [hi, hxorf, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      rw [hcos0]; simp
  exact (rRoundQuantumCC_le_of_scheme S hrounds hsol).trans_eq (by rw [hqubits])

private def mapQuantumProto {X₁ X₂ Y₁ Y₂ R : Type*} [Fintype R] (fX : X₁ → X₂) (fY : Y₁ → Y₂)
    {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    QuantumProtocol X₂ Y₂ R A B → QuantumProtocol X₁ Y₁ R A B
  | .finish meas => .finish (fun y ↦ meas (fY y))
  | .alice l U hU next =>
    .alice l (fun x ↦ U (fX x)) (fun x ↦ hU (fX x)) (mapQuantumProto fX fY next)
  | .bob l U hU next =>
    .bob l (fun y ↦ U (fY y)) (fun y ↦ hU (fY y)) (mapQuantumProto fX fY next)

private theorem mapQuantumProto_numRounds {X₁ X₂ Y₁ Y₂ R : Type*} [Fintype R]
    (fX : X₁ → X₂) (fY : Y₁ → Y₂)
    {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (P : QuantumProtocol X₂ Y₂ R A B) :
    (mapQuantumProto fX fY P).numRounds = P.numRounds := by
  induction P with
  | finish _ => rfl
  | alice _ _ _ _ ih | bob _ _ _ _ ih =>
    simp [mapQuantumProto, QuantumProtocol.numRounds_alice, QuantumProtocol.numRounds_bob, ih]

private theorem mapQuantumProto_numQubits {X₁ X₂ Y₁ Y₂ R : Type*} [Fintype R]
    (fX : X₁ → X₂) (fY : Y₁ → Y₂)
    {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (P : QuantumProtocol X₂ Y₂ R A B) :
    (mapQuantumProto fX fY P).numQubits = P.numQubits := by
  induction P with
  | finish _ => rfl
  | alice _ _ _ _ ih | bob _ _ _ _ ih =>
    simp [mapQuantumProto, QuantumProtocol.numQubits_alice, QuantumProtocol.numQubits_bob, ih]

private theorem mapQuantumProto_outProb {X₁ X₂ Y₁ Y₂ R : Type*} [Fintype R]
    (fX : X₁ → X₂) (fY : Y₁ → Y₂)
    {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (P : QuantumProtocol X₂ Y₂ R A B) (x : X₁) (y : Y₁) (ψ : EuclideanSpace ℂ (A × B)) (r : R) :
    (mapQuantumProto fX fY P).outProb x y ψ r = P.outProb (fX x) (fY y) ψ r := by
  induction P with
  | finish _ => rfl
  | alice _ _ _ _ ih | bob _ _ _ _ ih =>
    simp only [mapQuantumProto, QuantumProtocol.outProb_alice, QuantumProtocol.outProb_bob]
    exact ih _

/-- **Theorem (`thm:exact-grover>n/4`)**: for `d = α n` with `n / 4 < d < n / 2` (`4 * d > n`),
padding `4 * d - n` zeros reduces `PEQ-(n, d)` to `PEQ-(4 * d, d)`, giving a two-round exact
quantum protocol using at most `2 * ⌈log₂ (4 * d)⌉ + 1 ≤ 2 * ⌈log₂ n⌉ + 2 * ⌈log₂ (4 d / n)⌉ + 1`
qubits. -/
theorem twoRoundQuantumCC_hammingDistGraph_gt_quarter {n d : ℕ} (hn : 0 < n) (hd : n < 4 * d)
    (hd2 : 2 * d < n) :
    rRoundQuantumCC 2 (promiseEqDomain (hammingDistGraph n d)) promiseEqFun ≤
      (2 * Nat.clog 2 (4 * d) + 1 : ℕ) ∧
    2 * Nat.clog 2 (4 * d) + 1 ≤
      2 * Nat.clog 2 n + 2 * Nat.clog 2 (Nat.ceil (4 * (d : ℝ) / n)) + 1 := by
  let pad : (Fin n → Bool) → (Fin (4 * d) → Bool) := fun x i ↦
    if hi : i.val < n then x ⟨i.val, hi⟩ else false
  have hpad_inj : Function.Injective pad := fun x y h ↦ funext fun i ↦ by
    have := congrFun h ⟨i.val, lt_trans i.isLt hd⟩
    simpa [pad, i.isLt] using this
  have hpad_dist : ∀ x y, hammingDist (pad x) (pad y) = hammingDist x y := fun x y ↦ by
    unfold hammingDist
    refine Finset.card_bij (fun i hi ↦ ⟨i.val, by
      have hne := (Finset.mem_filter.mp hi).2
      by_contra hnot; simp [pad, hnot] at hne⟩)
      (fun i hi ↦ by
        have hne := (Finset.mem_filter.mp hi).2
        have hlt : i.val < n := by by_contra hnot; simp [pad, hnot] at hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [pad, hlt] using hne)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
      (fun i hi ↦ ⟨⟨i.val, lt_trans i.isLt hd⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [pad, i.isLt] using (Finset.mem_filter.mp hi).2⟩, Fin.ext rfl⟩)
  -- Pull back any `r`-round scheme for `H(4 * d, d)` along `pad`.
  have hpull : ∀ S : QuantumProtocol.Scheme (Fin (4 * d) → Bool) (Fin (4 * d) → Bool) Bool,
      S.numRounds ≤ 2 →
      S.SolvesExact (promiseEqDomain (hammingDistGraph (4 * d) ((4 * d) / 4))) promiseEqFun →
      rRoundQuantumCC 2 (promiseEqDomain (hammingDistGraph n d)) promiseEqFun ≤ S.numQubits := by
    intro S hr hsol
    let S' : QuantumProtocol.Scheme (Fin n → Bool) (Fin n → Bool) Bool :=
      ⟨S.dA, S.dB, S.hdA, S.hdB, mapQuantumProto pad pad S.proto⟩
    have hsol' : S'.SolvesExact (promiseEqDomain (hammingDistGraph n d)) promiseEqFun := by
      intro x y hxy
      have hdom : (pad x, pad y) ∈ promiseEqDomain (hammingDistGraph (4 * d) ((4 * d) / 4)) := by
        change x = y ∨ (hammingDistGraph n d).Adj x y at hxy
        rcases hxy with rfl | hadj
        · exact Or.inl rfl
        · refine Or.inr ⟨hpad_inj.ne hadj.1, ?_⟩
          rw [hpad_dist, show (4 * d) / 4 = d by omega]; exact hadj.2
      have hfun : promiseEqFun (pad x) (pad y) = promiseEqFun x y := by
        simp [promiseEqFun_apply, hpad_inj.eq_iff]
      have h := hsol (pad x) (pad y) hdom
      rw [hfun] at h
      simp only [QuantumProtocol.Scheme.prob_eq_outProb, S', mapQuantumProto_outProb]
      exact h
    exact (rRoundQuantumCC_le_of_scheme S' (by simpa [S', QuantumProtocol.Scheme.numRounds_eq,
      mapQuantumProto_numRounds] using hr) hsol').trans_eq
      (by simp [S', QuantumProtocol.Scheme.numQubits_eq, mapQuantumProto_numQubits])
  have hq := twoRoundQuantumCC_hammingDistGraph_quarter (n := 4 * d) (by omega) ⟨d, rfl⟩
  have h1 : rRoundQuantumCC 2 (promiseEqDomain (hammingDistGraph n d)) promiseEqFun ≤
      (2 * Nat.clog 2 (4 * d) + 1 : ℕ) := by
    by_contra hgt
    push Not at hgt
    have hge : ((2 * Nat.clog 2 (4 * d) + 1 : ℕ) : ℕ∞) + 1 ≤
        rRoundQuantumCC 2 (promiseEqDomain (hammingDistGraph (4 * d) ((4 * d) / 4)))
          promiseEqFun := by
      refine le_iInf fun ⟨S, hr, hsol⟩ ↦ ?_
      have hle := hpull S hr hsol
      have hlt : ((2 * Nat.clog 2 (4 * d) + 1 : ℕ) : ℕ∞) < S.numQubits := lt_of_lt_of_le hgt hle
      have hnat : 2 * Nat.clog 2 (4 * d) + 1 < S.numQubits := by exact_mod_cast hlt
      exact_mod_cast hnat
    have hbad : (2 * Nat.clog 2 (4 * d) + 1) + 1 ≤ 2 * Nat.clog 2 (4 * d) + 1 := by
      exact_mod_cast (hge.trans hq)
    omega
  refine ⟨h1, ?_⟩
  have hmul_le : 4 * d ≤ n * Nat.ceil (4 * (d : ℝ) / n) := by
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hceil : 4 * (d : ℝ) / n ≤ (Nat.ceil (4 * (d : ℝ) / n) : ℝ) := Nat.le_ceil _
    have h2 : (4 * d : ℝ) ≤ (n : ℝ) * (Nat.ceil (4 * (d : ℝ) / n) : ℝ) := by
      rw [div_le_iff₀ hnR] at hceil
      linarith
    exact_mod_cast h2
  have hclog_le : Nat.clog 2 (4 * d) ≤ Nat.clog 2 n + Nat.clog 2 (Nat.ceil (4 * (d : ℝ) / n)) := by
    rw [Nat.clog_le_iff_le_pow (by norm_num), pow_add]
    exact hmul_le.trans (Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) n)
      (Nat.le_pow_clog (by norm_num) _))
  omega


end DistributedGrover

end Papers.arxiv_1812_09290

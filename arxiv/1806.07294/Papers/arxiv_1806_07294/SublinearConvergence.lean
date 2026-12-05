module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Pedregosa, Kilian Fatras, and
   Mattia Casotto, "Proximal Splitting Meets Variance Reduction", arXiv:1806.07294 (v1),
   https://arxiv.org/abs/1806.07294v1 (AISTATS 2019, PMLR Vol. 89).
   Original paper copyright (c) 2018-2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_1806_07294.MasterLyapunov

import PaperLib.Optimization.FirstOrder.ProximalGradient
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Sublinear Convergence of Dense VR-TOS

Formalizes Appendix C.3 and Theorem 1 (`index.tex:597–609, 1760–1931`) of
Pedregosa–Fatras–Casotto (`arXiv:1806.07294v1`): Dense VR-TOS path extractors (`vrtosIter`,
`vrtosDenseY`, `vrtosDenseZ`, `vrtosDenseU`, `vrtosDenseX`), Lemma 14, and Theorem 1 ergodic
saddle-point (Eq. (7)) and repaired expected primal objective (Eq. (8)) `O(1 / (t + 1))`
convergence rates.

## Main declarations

* `vrtosIter`, `vrtosDenseY`, `vrtosDenseZ`, `vrtosDenseU`, `vrtosDenseX`,
  `vrtosDenseY_succ_of_lt`: Dense VR-TOS path sequences and step difference identity.
* `stepExpect_saddle_point_inequality`: single-step expected Lagrangian saddle-point recurrence.
* `sublinear_convergence_saddle_at_step`, `sublinear_convergence_saddle`: ergodic Lagrangian
  sublinear convergence at `γ = 1 / (3 * Lf)` and general `0 < γ ≤ 1 / (3 * Lf)`.
* `sublinear_convergence_obj_at_step`, `sublinear_convergence_obj`: ergodic expected primal
  objective sublinear convergence under `LipschitzWith βh hReal` at `γ = 1 / (3 * Lf)` and
  general `0 < γ ≤ 1 / (3 * Lf)`.

## Source correspondence

Read against `index.tex` (`arXiv:1806.07294v1`):
* Algorithm 1 (`index.tex:290–308`): `vrtosIter`, `vrtosDenseY`, `vrtosDenseZ`,
  `vrtosDenseU`, `vrtosDenseX`.
* Appendix C.3, Lemma 14 (`index.tex:1760–1845`): `stepExpect_saddle_point_inequality`
  (`index.tex:1761` writes `dom(g) × dom(h)` as a typo for `dom(g) × dom(h^*)` used at
  `index.tex:598, 1789, 1850`).
* Theorem 1, Eq. (7) (`index.tex:597–603, 1849–1916`):
  `sublinear_convergence_saddle_at_step`, `sublinear_convergence_saddle`.
* Theorem 1, Eq. (8) (`index.tex:604–609, 1856–1859, 1919–1930`):
  `sublinear_convergence_obj_at_step`, `sublinear_convergence_obj`.

## Formalization notes

* **Omitted expectation `E[·]` on the LHS of Theorem 1, Eq. (8) (`index.tex:606, 1858, 1928`)**:
  Eq. (8) (`index.tex:606`) and `index.tex:1858, 1928` omit `E[·]` on the
  random ergodic suboptimality `P(x̄_t) - P(x⋆)`, and `û = argmin_u L(x̄_t, u)` in `index.tex:1919`
  depends on the random path. Combining the proximal subgradient and Lipschitz bounds directly in
  expectation establishes the repaired expected bound with the exact printed constant `C̃_0`. See
  `SublinearConvergenceExamples.lean` for a counterexample to the pathwise claim without `E[·]`.
-/

public section

noncomputable section

namespace Papers.arxiv_1806_07294

open Filter Set Topology
open scoped Matrix InnerProductSpace RealInnerProductSpace

/-! ### Dense VR-TOS Trajectory Sequence Helpers -/

section DenseTrajectory

private lemma prefix_castSucc_eq {α : Type*} {k m : ℕ} (ωPath : Fin m → α) (hk : k < m) :
    (fun j : Fin k ↦ ωPath ⟨j.castSucc.1, j.castSucc.2.trans_le (Nat.succ_le_of_lt hk)⟩) =
      fun j : Fin k ↦ ωPath ⟨j.1, j.2.trans hk⟩ :=
  funext fun j ↦ congrArg ωPath (Fin.ext (Fin.val_castSucc j))

private lemma prefix_last_eq {α : Type*} {k m : ℕ} (ωPath : Fin m → α) (hk : k < m) :
    ωPath ⟨(Fin.last k).1, (Fin.last k).2.trans_le (Nat.succ_le_of_lt hk)⟩ = ωPath ⟨k, hk⟩ :=
  congrArg ωPath (Fin.ext (Fin.val_last k))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
  (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g h : EuclideanSpace ℝ ι → EReal) (γ : ℝ)
  (init : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι))

/-- Trajectory of Dense VR-TOS states `(y_t, α_t)` driven by a random tape `ωPath`. -/
def vrtosIter (t : ℕ) (ωPath : Fin t → Fin n × Finset (Fin n)) :
    EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι) :=
  vrtosSparseIter (id : ι → ι) (fun _ ↦ Finset.univ) dψ dω g h γ init t ωPath

theorem vrtosIter_def (t : ℕ) (ωPath : Fin t → Fin n × Finset (Fin n)) :
    vrtosIter dψ dω g h γ init t ωPath =
      vrtosSparseIter (id : ι → ι) (fun _ ↦ Finset.univ) dψ dω g h γ init t ωPath := by rfl

@[simp, grind =]
theorem vrtosIter_zero (ωPath : Fin 0 → Fin n × Finset (Fin n)) :
    vrtosIter dψ dω g h γ init 0 ωPath = init := by rw [vrtosIter_def, vrtosSparseIter_zero]

@[simp, grind =]
theorem vrtosIter_succ (t : ℕ) (ωPath : Fin (t + 1) → Fin n × Finset (Fin n)) :
    vrtosIter dψ dω g h γ init (t + 1) ωPath =
      vrtosStep dψ dω g h γ (vrtosIter dψ dω g h γ init t (fun k ↦ ωPath k.castSucc))
        (ωPath (Fin.last t)) := by
  rw [vrtosIter_def, vrtosSparseIter_succ, ← vrtosStep_def, ← vrtosIter_def]

/-- Dual-space iterate sequence `y_k` (`k ≤ m`) along `ωPath`, extended by `0` for `k > m`. -/
def vrtosDenseY (m : ℕ) (ωPath : Fin m → Fin n × Finset (Fin n)) : ℕ → EuclideanSpace ℝ ι :=
  fun k ↦ if hk : k ≤ m then
    (vrtosIter dψ dω g h γ init k (fun j ↦ ωPath ⟨j.1, j.2.trans_le hk⟩)).1 else 0

theorem vrtosDenseY_def (m : ℕ) (ωPath : Fin m → Fin n × Finset (Fin n)) :
    vrtosDenseY dψ dω g h γ init m ωPath = fun k ↦ if hk : k ≤ m then
      (vrtosIter dψ dω g h γ init k (fun j ↦ ωPath ⟨j.1, j.2.trans_le hk⟩)).1 else 0 := by rfl

theorem vrtosDenseY_of_le {m k : ℕ} (ωPath : Fin m → Fin n × Finset (Fin n)) (hk : k ≤ m) :
    vrtosDenseY dψ dω g h γ init m ωPath k =
      (vrtosIter dψ dω g h γ init k (fun j ↦ ωPath ⟨j.1, j.2.trans_le hk⟩)).1 := by
  simp [vrtosDenseY_def, hk]

theorem vrtosDenseY_of_gt {m k : ℕ} (ωPath : Fin m → Fin n × Finset (Fin n)) (hk : m < k) :
    vrtosDenseY dψ dω g h γ init m ωPath k = 0 := by simp [vrtosDenseY_def, not_le.2 hk]

@[simp, grind =]
theorem vrtosDenseY_zero (m : ℕ) (ωPath : Fin m → Fin n × Finset (Fin n)) :
    vrtosDenseY dψ dω g h γ init m ωPath 0 = init.1 := by
  rw [vrtosDenseY_of_le dψ dω g h γ init ωPath (Nat.zero_le m), vrtosIter_zero]

/-- Intermediate `h`-proximal sequence `z_k = prox_{γ h}(y_k)` along `ωPath`. -/
def vrtosDenseZ (m : ℕ) (ωPath : Fin m → Fin n × Finset (Fin n)) : ℕ → EuclideanSpace ℝ ι :=
  fun k ↦ scaledProx 1 γ h (vrtosDenseY dψ dω g h γ init m ωPath k)

theorem vrtosDenseZ_def (m : ℕ) (ωPath : Fin m → Fin n × Finset (Fin n)) :
    vrtosDenseZ dψ dω g h γ init m ωPath =
      fun k ↦ scaledProx 1 γ h (vrtosDenseY dψ dω g h γ init m ωPath k) := by rfl

@[simp, grind =]
theorem vrtosDenseZ_apply (m : ℕ) (ωPath : Fin m → Fin n × Finset (Fin n)) (k : ℕ) :
    vrtosDenseZ dψ dω g h γ init m ωPath k =
      scaledProx 1 γ h (vrtosDenseY dψ dω g h γ init m ωPath k) := by rfl

/-- Dual iterate sequence `u_k = γ⁻¹ • (y_k - z_k)` along `ωPath`. -/
def vrtosDenseU (m : ℕ) (ωPath : Fin m → Fin n × Finset (Fin n)) : ℕ → EuclideanSpace ℝ ι :=
  fun k ↦ dualIterate 1 γ (vrtosDenseY dψ dω g h γ init m ωPath k)
    (vrtosDenseZ dψ dω g h γ init m ωPath k)

theorem vrtosDenseU_def (m : ℕ) (ωPath : Fin m → Fin n × Finset (Fin n)) :
    vrtosDenseU dψ dω g h γ init m ωPath =
      fun k ↦ dualIterate 1 γ (vrtosDenseY dψ dω g h γ init m ωPath k)
        (vrtosDenseZ dψ dω g h γ init m ωPath k) := by rfl

@[simp, grind =]
theorem vrtosDenseU_apply (m : ℕ) (ωPath : Fin m → Fin n × Finset (Fin n)) (k : ℕ) :
    vrtosDenseU dψ dω g h γ init m ωPath k =
      dualIterate 1 γ (vrtosDenseY dψ dω g h γ init m ωPath k)
        (vrtosDenseZ dψ dω g h γ init m ωPath k) := by rfl

/-- Primal `g`-proximal sequence `x_k = prox_{γ g}(2 z_k - y_k - γ v_k)` (`k < m`) along `ωPath`. -/
def vrtosDenseX (m : ℕ) (ωPath : Fin m → Fin n × Finset (Fin n)) : ℕ → EuclideanSpace ℝ ι :=
  fun k ↦ if hk : k < m then
    let st := vrtosIter dψ dω g h γ init k (fun j ↦ ωPath ⟨j.1, j.2.trans hk⟩)
    let z := scaledProx 1 γ h st.1; let draw := ωPath ⟨k, hk⟩
    scaledProx 1 γ g ((2 : ℝ) • z - st.1 - γ • (dψ draw.1 z - st.2 draw.1 + (memAvg st.2 + dω z)))
  else 0

theorem vrtosDenseX_def (m : ℕ) (ωPath : Fin m → Fin n × Finset (Fin n)) :
    vrtosDenseX dψ dω g h γ init m ωPath = fun k ↦ if hk : k < m then
      let st := vrtosIter dψ dω g h γ init k (fun j ↦ ωPath ⟨j.1, j.2.trans hk⟩)
      let z := scaledProx 1 γ h st.1; let draw := ωPath ⟨k, hk⟩
      scaledProx 1 γ g
        ((2 : ℝ) • z - st.1 - γ • (dψ draw.1 z - st.2 draw.1 + (memAvg st.2 + dω z)))
    else 0 := by rfl

theorem vrtosDenseX_of_lt {m k : ℕ} (ωPath : Fin m → Fin n × Finset (Fin n)) (hk : k < m) :
    vrtosDenseX dψ dω g h γ init m ωPath k =
      let st := vrtosIter dψ dω g h γ init k (fun j ↦ ωPath ⟨j.1, j.2.trans hk⟩)
      let z := scaledProx 1 γ h st.1; let draw := ωPath ⟨k, hk⟩
      scaledProx 1 γ g
        ((2 : ℝ) • z - st.1 - γ • (dψ draw.1 z - st.2 draw.1 + (memAvg st.2 + dω z))) := by
  simp [vrtosDenseX_def, hk]

@[simp, grind =]
theorem vrtosDenseX_of_le {m k : ℕ} (ωPath : Fin m → Fin n × Finset (Fin n)) (hk : m ≤ k) :
    vrtosDenseX dψ dω g h γ init m ωPath k = 0 := by simp [vrtosDenseX_def, not_lt.2 hk]

/-- One-step difference relation `y_{k+1} = y_k + (x_k - z_k)` along `ωPath` for `k < m`. -/
theorem vrtosDenseY_succ_of_lt {m k : ℕ} (ωPath : Fin m → Fin n × Finset (Fin n)) (hk : k < m) :
    vrtosDenseY dψ dω g h γ init m ωPath (k + 1) = vrtosDenseY dψ dω g h γ init m ωPath k +
      (vrtosDenseX dψ dω g h γ init m ωPath k - vrtosDenseZ dψ dω g h γ init m ωPath k) := by
  rw [vrtosDenseY_of_le dψ dω g h γ init ωPath (Nat.succ_le_of_lt hk), vrtosIter_succ,
    prefix_castSucc_eq ωPath hk, prefix_last_eq ωPath hk, vrtosStep_eq, vrtosDenseZ_apply,
    vrtosDenseY_of_le dψ dω g h γ init ωPath hk.le, vrtosDenseX_of_lt dψ dω g h γ init ωPath hk]

end DenseTrajectory

/-! ### Private Analytical and Expectation Helpers -/

section PrivateHelpers

private lemma stepExpect_const {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q) (c : ℝ) :
    stepExpect law.prob (fun _ ↦ c) = c := by
  simp only [stepExpect_def, ← Finset.sum_mul, law.sum_prob_eq_one, one_mul]

private lemma pathExpect_const {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q) (m : ℕ) (c : ℝ) :
    pathExpect law.prob m (fun _ ↦ c) = c := by
  simp only [pathExpect_def, ← Finset.sum_mul, sum_pathProb_eq_one law.sum_prob_eq_one, one_mul]

private lemma pathExpect_add {n : ℕ} (p : Fin n × Finset (Fin n) → ℝ) (m : ℕ)
    (φ₁ φ₂ : (Fin m → Fin n × Finset (Fin n)) → ℝ) :
    pathExpect p m (fun tape ↦ φ₁ tape + φ₂ tape) = pathExpect p m φ₁ + pathExpect p m φ₂ := by
  simp only [pathExpect_def, mul_add, Finset.sum_add_distrib]

private lemma pathExpect_sub {n : ℕ} (p : Fin n × Finset (Fin n) → ℝ) (m : ℕ)
    (φ₁ φ₂ : (Fin m → Fin n × Finset (Fin n)) → ℝ) :
    pathExpect p m (fun tape ↦ φ₁ tape - φ₂ tape) = pathExpect p m φ₁ - pathExpect p m φ₂ := by
  simp only [pathExpect_def, mul_sub, Finset.sum_sub_distrib]

private lemma pathExpect_const_mul {n : ℕ} (p : Fin n × Finset (Fin n) → ℝ) (m : ℕ) (c : ℝ)
    (φ : (Fin m → Fin n × Finset (Fin n)) → ℝ) :
    pathExpect p m (fun tape ↦ c * φ tape) = c * pathExpect p m φ := by
  simp only [pathExpect_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma pathExpect_sum {α : Type*} {n : ℕ} (p : Fin n × Finset (Fin n) → ℝ) (m : ℕ)
    (s : Finset α) (Φ : α → (Fin m → Fin n × Finset (Fin n)) → ℝ) :
    pathExpect p m (fun tape ↦ ∑ k ∈ s, Φ k tape) = ∑ k ∈ s, pathExpect p m (Φ k) := by
  simp only [pathExpect_def, Finset.mul_sum]; exact Finset.sum_comm

private lemma pathExpect_prefix_eq {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q) {r m : ℕ}
    (hrm : r ≤ m) (Ψ : (Fin r → Fin n × Finset (Fin n)) → ℝ) :
    pathExpect law.prob m (fun ωPath ↦ Ψ (fun j : Fin r ↦ ωPath ⟨j.1, j.2.trans_le hrm⟩)) =
      pathExpect law.prob r Ψ := by
  induction m with
  | zero => obtain rfl := Nat.le_zero.1 hrm; rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hrm with rfl | hlt
    · rfl
    · have hle : r ≤ m := Nat.lt_succ_iff.1 hlt
      rw [pathExpect_succ]
      have hinner (ωPath : Fin m → Fin n × Finset (Fin n)) :
          stepExpect law.prob (fun s ↦ Ψ (fun j : Fin r ↦
            Fin.snoc (α := fun _ ↦ Fin n × Finset (Fin n)) ωPath s ⟨j.1, j.2.trans_le hrm⟩)) =
            Ψ (fun j : Fin r ↦ ωPath ⟨j.1, j.2.trans_le hle⟩) := by
        have harg (s : Fin n × Finset (Fin n)) :
            (fun j : Fin r ↦ Fin.snoc (α := fun _ ↦ Fin n × Finset (Fin n)) ωPath s
              ⟨j.1, j.2.trans_le hrm⟩) = fun j : Fin r ↦ ωPath ⟨j.1, j.2.trans_le hle⟩ :=
          funext fun j ↦ by
            rw [show (⟨j.1, j.2.trans_le hrm⟩ : Fin (m + 1)) =
              (⟨j.1, j.2.trans_le hle⟩ : Fin m).castSucc from Fin.ext (Fin.val_castSucc _).symm,
              Fin.snoc_castSucc]
        simp_rw [harg, stepExpect_const]
      simp_rw [hinner]; exact ih hle

private lemma pathExpect_telescope_le {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q)
    (W : (k : ℕ) → (Fin k → Fin n × Finset (Fin n)) → ℝ)
    (G : (k : ℕ) → (Fin (k + 1) → Fin n × Finset (Fin n)) → ℝ) {a : ℝ}
    (hstep : ∀ (k : ℕ) (tape : Fin k → Fin n × Finset (Fin n)),
      a * stepExpect law.prob (fun s ↦ G k (Fin.snoc tape s)) +
        stepExpect law.prob (fun s ↦ W (k + 1) (Fin.snoc tape s)) ≤ W k tape)
    (t : ℕ) (gSeq : (Fin (t + 1) → Fin n × Finset (Fin n)) → ℕ → ℝ)
    (hgSeq : ∀ (ωPath : Fin (t + 1) → Fin n × Finset (Fin n)) {k : ℕ} (hk : k < t + 1),
      gSeq ωPath k =
        G k (fun j : Fin (k + 1) ↦ ωPath ⟨j.1, j.2.trans_le (Nat.succ_le_of_lt hk)⟩)) :
    a * pathExpect law.prob (t + 1) (fun ωPath ↦ ∑ k ∈ Finset.range (t + 1), gSeq ωPath k) ≤
      W 0 Fin.elim0 - pathExpect law.prob (t + 1) (W (t + 1)) := by
  rw [pathExpect_sum, Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range (t + 1),
      a * pathExpect law.prob (t + 1) (fun ωPath ↦ gSeq ωPath k) ≤
        pathExpect law.prob k (W k) - pathExpect law.prob (k + 1) (W (k + 1)) := fun k hk ↦ by
    have hklt : k < t + 1 := Finset.mem_range.1 hk
    have hpref : pathExpect law.prob (t + 1) (fun ωPath ↦ gSeq ωPath k) =
        pathExpect law.prob (k + 1) (G k) := by
      simp_rw [hgSeq _ hklt]; exact pathExpect_prefix_eq law (Nat.succ_le_of_lt hklt) (G k)
    rw [hpref, pathExpect_succ law.prob k (G k), pathExpect_succ law.prob k (W (k + 1)),
      ← pathExpect_const_mul]
    have hcomb := pathExpect_mono law.prob_nonneg k fun tape ↦ hstep k tape
    rw [pathExpect_add] at hcomb; linarith only [hcomb]
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_range_sub' (fun r ↦ pathExpect law.prob r (W r)) (t + 1), pathExpect_zero]

private lemma ergodicAvg_weights_sum_one' (t : ℕ) :
    ∑ _k ∈ Finset.range (t + 1), ((t : ℝ) + 1)⁻¹ = 1 := by
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact mul_inv_cancel₀ (by positivity)

private lemma three_point_smooth_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ Lf : ℝ} (hγ_pos : 0 < γ) (hγLf_le : γ * Lf ≤ 1) (y yNext r : E) {gap err : ℝ}
    (hgap : gap ≤ γ⁻¹ * ⟪y - yNext, yNext - r⟫_ℝ + (Lf / 2) * ‖y - yNext‖ ^ 2 + err) :
    2 * γ * gap + ‖yNext - r‖ ^ 2 ≤ ‖y - r‖ ^ 2 + 2 * γ * err := by
  have hmul := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ 2 * γ)
  have h3pt : ‖y - r‖ ^ 2 = ‖y - yNext‖ ^ 2 + 2 * ⟪y - yNext, yNext - r⟫_ℝ + ‖yNext - r‖ ^ 2 := by
    rw [show y - r = (y - yNext) + (yNext - r) by abel, norm_add_sq_real]
  have hneg := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hγLf_le) (sq_nonneg ‖y - yNext‖)
  have halg : 2 * γ * (γ⁻¹ * ⟪y - yNext, yNext - r⟫_ℝ + (Lf / 2) * ‖y - yNext‖ ^ 2 + err) =
      2 * ⟪y - yNext, yNext - r⟫_ℝ + γ * Lf * ‖y - yNext‖ ^ 2 + 2 * γ * err := by
    field_simp [hγ_pos.ne']
  rw [halg] at hmul; linarith only [hmul, h3pt, hneg]

private lemma lyapunov_gap_combine {V1 V0 Y1 Y0 gap S H cH cS dS dH lam two_γ a : ℝ}
    (hly : V1 ≤ V0 + cH * H + cS * S) (hgap : two_γ * gap + Y1 ≤ Y0 + dS * S + dH * H)
    (hlam : 0 ≤ lam) (hbG : lam * two_γ = a) (hbS : cS + lam * dS = 0)
    (hbH : (cH + lam * dH) * H ≤ 0) :
    a * gap + (V1 + lam * Y1) ≤ V0 + lam * Y0 := by
  have hmgap := mul_le_mul_of_nonneg_left hgap hlam
  have hS0 : (cS + lam * dS) * S = 0 := by rw [hbS, zero_mul]
  have hG0 : lam * (two_γ * gap) = a * gap := by rw [← mul_assoc, hbG]
  linarith only [hly, hmgap, hS0, hbH, hG0]

private lemma step_fg_suboptimality_le {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {ψ : Fin n → EuclideanSpace ℝ ι → ℝ} {ω : EuclideanSpace ℝ ι → ℝ}
    {dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (g h : EuclideanSpace ℝ ι → EReal)
    (hf_conv : ConvexOn ℝ Set.univ (smoothObj ψ ω))
    {Lf : ℝ} (hf_smooth : TauCeti.HasLipschitzGrad Lf (smoothObj ψ ω) (smoothGrad dψ dω))
    (hg : IsProperConvexLSC g) {γ : ℝ} (hγ_pos : 0 < γ)
    (y : EuclideanSpace ℝ ι) (α : Fin n → EuclideanSpace ℝ ι)
    {x : EuclideanSpace ℝ ι} (hx_dom : g x ≠ ⊤) (draw : Fin n × Finset (Fin n)) :
    let z := scaledProx 1 γ h y; let uStep := dualIterate 1 γ y z
    let v := dψ draw.1 z - α draw.1 + (memAvg α + dω z)
    let xStep := scaledProx 1 γ g ((2 : ℝ) • z - y - γ • v)
    smoothObj ψ ω xStep + (g xStep).toReal - smoothObj ψ ω x - (g x).toReal ≤
      γ⁻¹ * ⟪z - xStep, xStep - x⟫_ℝ + (Lf / 2) * ‖z - xStep‖ ^ 2 -
        ⟪uStep, xStep - x⟫_ℝ + ⟪smoothGrad dψ dω z - v, xStep - x⟫_ℝ := by
  intro z uStep v xStep
  have hf_z_x := ConvexOn.add_inner_le_of_hasFDerivAt hf_conv (hf_smooth.hasFDerivAt z) x
  have hf_xStep_z := hf_smooth.apply_le_add_inner_add_div_norm_sq z xStep
  have hf_diff : smoothObj ψ ω xStep - smoothObj ψ ω x ≤
      ⟪smoothGrad dψ dω z, xStep - x⟫_ℝ + (Lf / 2) * ‖z - xStep‖ ^ 2 := by
    have hin : ⟪smoothGrad dψ dω z, xStep - z⟫_ℝ - ⟪smoothGrad dψ dω z, x - z⟫_ℝ =
        ⟪smoothGrad dψ dω z, xStep - x⟫_ℝ := by rw [← inner_sub_right]; congr 1; abel
    rw [norm_sub_rev xStep z] at hf_xStep_z; linarith only [hf_z_x, hf_xStep_z, hin]
  have hg_mem := smul_toEuclideanLin_sub_scaledProx_mem_subdifferential Matrix.PosDef.one hγ_pos
    hg.1 hg.2.1 hg.2.2 ((2 : ℝ) • z - y - γ • v)
  have hg_sub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
    (innerₗ (EuclideanSpace ℝ ι)) hg_mem hx_dom
  simp only [innerₗ_apply_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one,
    LinearMap.id_apply] at hg_sub
  have hu_eq : uStep = γ⁻¹ • (y - z) := by
    simp [uStep, dualIterate_def, Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hvec : γ⁻¹ • (((2 : ℝ) • z - y - γ • v) - xStep) = γ⁻¹ • (z - xStep) - uStep - v := by
    rw [hu_eq, show ((2 : ℝ) • z - y - γ • v) - xStep = (z - xStep) - (y - z) - γ • v by module,
      smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hγ_pos.ne', one_smul]
  have hg_diff : (g xStep).toReal - (g x).toReal ≤
      γ⁻¹ * ⟪z - xStep, xStep - x⟫_ℝ - ⟪uStep, xStep - x⟫_ℝ - ⟪v, xStep - x⟫_ℝ := by
    have hin : ⟪x - xStep, γ⁻¹ • (((2 : ℝ) • z - y - γ • v) - xStep)⟫_ℝ =
        -(γ⁻¹ * ⟪z - xStep, xStep - x⟫_ℝ - ⟪uStep, xStep - x⟫_ℝ - ⟪v, xStep - x⟫_ℝ) := by
      rw [hvec, show x - xStep = -(xStep - x) by abel, inner_neg_left, inner_sub_right,
        inner_sub_right, real_inner_smul_right, real_inner_comm (xStep - x) (z - xStep),
        real_inner_comm (xStep - x) uStep, real_inner_comm (xStep - x) v]
    linarith only [hg_sub, hin]
  linarith only [hf_diff, hg_diff, inner_sub_left (𝕜 := ℝ) (smoothGrad dψ dω z) v (xStep - x)]

private lemma stepExpect_inner_grad_err_le {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {q : ℝ}
    (law : UniformQMemLaw n q) (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g h : EuclideanSpace ℝ ι → EReal)
    (hg : IsProperConvexLSC g) {γ Lf η : ℝ} (hγ_pos : 0 < γ) (hη : 0 < η)
    (y xStar x : EuclideanSpace ℝ ι) (α : Fin n → EuclideanSpace ℝ ι)
    {m : Fin n → ℝ} (hm : ∀ i : Fin n, ‖α i - dψ i xStar‖ ^ 2 ≤ 2 * Lf * m i) :
    let z := scaledProx 1 γ h y
    let v (draw : Fin n × Finset (Fin n)) := dψ draw.1 z - α draw.1 + (memAvg α + dω z)
    let xStep (draw : Fin n × Finset (Fin n)) := scaledProx 1 γ g ((2 : ℝ) • z - y - γ • v draw)
    stepExpect law.prob (fun draw ↦ ⟪smoothGrad dψ dω z - v draw, xStep draw - x⟫_ℝ) ≤
      γ * ((1 + η) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖smoothCompGrad dψ dω i z - smoothCompGrad dψ dω i xStar‖ ^ 2) +
        2 * (1 + η⁻¹) * Lf * lyapunovH m) := by
  intro z v xStep
  let dfz := smoothGrad dψ dω z; let xTilde := scaledProx 1 γ g ((2 : ℝ) • z - y - γ • dfz)
  have hunbias : stepExpect law.prob (fun draw ↦ ⟪dfz - v draw, xTilde - x⟫_ℝ) = 0 := by
    rw [stepExpect_fst_eq_avg law
      (fun i ↦ ⟪dfz - (dψ i z - α i + (memAvg α + dω z)), xTilde - x⟫_ℝ),
      ← sum_inner, ← real_inner_smul_left]
    have havg_v : (n : ℝ)⁻¹ • ∑ i : Fin n, (dψ i z - α i + (memAvg α + dω z)) = dfz := by
      simpa only [vrtosGradEst_univ law.n_pos id] using
        avg_vrtosGradEst_eq (id : ι → ι) (isBlockSupportCover_univ law.n_pos id dψ).2 dψ dω z α
    have havg_df : (n : ℝ)⁻¹ • ∑ _i : Fin n, dfz = dfz := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_cancel₀ (Nat.cast_pos.2 law.n_pos).ne', one_smul]
    rw [Finset.sum_sub_distrib, smul_sub, havg_df, havg_v, sub_self, inner_zero_left]
  have hpt (draw : Fin n × Finset (Fin n)) :
      ⟪dfz - v draw, xStep draw - xTilde⟫_ℝ ≤ γ * ‖v draw - dfz‖ ^ 2 := by
    have hprox := weightedNorm_inv_sub_variableMetricProx_le Matrix.PosDef.one hγ_pos hg.1 hg.2.1
      hg.2.2 ((2 : ℝ) • z - y - γ • v draw) ((2 : ℝ) • z - y - γ • dfz)
    simp only [inv_one, Matrix.weightedNorm_one, ← scaledProx_def] at hprox
    rw [show ((2 : ℝ) • z - y - γ • v draw) - ((2 : ℝ) • z - y - γ • dfz) =
        γ • (dfz - v draw) by module,
      norm_smul, Real.norm_of_nonneg hγ_pos.le, norm_sub_rev dfz (v draw)] at hprox
    calc ⟪dfz - v draw, xStep draw - xTilde⟫_ℝ
        ≤ ‖dfz - v draw‖ * ‖xStep draw - xTilde‖ := real_inner_le_norm _ _
      _ = ‖v draw - dfz‖ * ‖xStep draw - xTilde‖ := by rw [norm_sub_rev]
      _ ≤ ‖v draw - dfz‖ * (γ * ‖v draw - dfz‖) :=
          mul_le_mul_of_nonneg_left hprox (norm_nonneg _)
      _ = γ * ‖v draw - dfz‖ ^ 2 := by ring
  have hsplit : (fun draw ↦ ⟪dfz - v draw, xStep draw - x⟫_ℝ) =
      fun draw ↦ ⟪dfz - v draw, xStep draw - xTilde⟫_ℝ + ⟪dfz - v draw, xTilde - x⟫_ℝ := by
    ext draw; rw [← inner_add_right]; congr 1; abel
  rw [hsplit, stepExpect_add, hunbias, add_zero]
  refine (stepExpect_mono law.prob_nonneg hpt).trans ?_
  rw [stepExpect_const_mul]
  exact mul_le_mul_of_nonneg_left
    (stepExpect_norm_vrtosGradEst_dense_sub_smoothGrad_le law dψ dω z xStar α hm hη) hγ_pos.le

private lemma stepExpect_three_point_grad_err_le {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {q : ℝ} (law : UniformQMemLaw n q) (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g h : EuclideanSpace ℝ ι → EReal)
    (hg : IsProperConvexLSC g) {γ Lf η : ℝ} (hγ_pos : 0 < γ) (hγLf_le : γ * Lf ≤ 1) (hη : 0 < η)
    (y xStar x yRef : EuclideanSpace ℝ ι) (α : Fin n → EuclideanSpace ℝ ι) {m : Fin n → ℝ}
    (hm : ∀ i : Fin n, ‖α i - dψ i xStar‖ ^ 2 ≤ 2 * Lf * m i)
    (gap : Fin n × Finset (Fin n) → ℝ)
    (hpt_gap : ∀ draw,
      let z := scaledProx 1 γ h y; let v := dψ draw.1 z - α draw.1 + (memAvg α + dω z)
      let xStep := scaledProx 1 γ g ((2 : ℝ) • z - y - γ • v)
      let yNext := (vrtosStep dψ dω g h γ (y, α) draw).1
      gap draw ≤ γ⁻¹ * ⟪y - yNext, yNext - yRef⟫_ℝ + (Lf / 2) * ‖z - xStep‖ ^ 2 +
        ⟪smoothGrad dψ dω z - v, xStep - x⟫_ℝ) :
    2 * γ * stepExpect law.prob gap +
      stepExpect law.prob (fun draw ↦ ‖(vrtosStep dψ dω g h γ (y, α) draw).1 - yRef‖ ^ 2) ≤
    ‖y - yRef‖ ^ 2 + 2 * γ ^ 2 * (1 + η) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖smoothCompGrad dψ dω i (scaledProx 1 γ h y) - smoothCompGrad dψ dω i xStar‖ ^ 2) +
      4 * γ ^ 2 * (1 + η⁻¹) * Lf * lyapunovH m := by
  let z := scaledProx 1 γ h y
  let v (draw : Fin n × Finset (Fin n)) := dψ draw.1 z - α draw.1 + (memAvg α + dω z)
  let xStep (draw : Fin n × Finset (Fin n)) := scaledProx 1 γ g ((2 : ℝ) • z - y - γ • v draw)
  have hpt (draw : Fin n × Finset (Fin n)) :
      2 * γ * gap draw + ‖(vrtosStep dψ dω g h γ (y, α) draw).1 - yRef‖ ^ 2 ≤
        ‖y - yRef‖ ^ 2 + 2 * γ * ⟪smoothGrad dψ dω z - v draw, xStep draw - x⟫_ℝ := by
    have hy_diff : z - xStep draw = y - (vrtosStep dψ dω g h γ (y, α) draw).1 := by
      dsimp only [z, xStep, v]; rw [vrtosStep_eq]; dsimp only; abel
    have hsq : (Lf / 2) * ‖z - xStep draw‖ ^ 2 =
        (Lf / 2) * ‖y - (vrtosStep dψ dω g h γ (y, α) draw).1‖ ^ 2 := by rw [hy_diff]
    have hg0 : gap draw ≤
        γ⁻¹ * ⟪y - (vrtosStep dψ dω g h γ (y, α) draw).1,
            (vrtosStep dψ dω g h γ (y, α) draw).1 - yRef⟫_ℝ +
          (Lf / 2) * ‖z - xStep draw‖ ^ 2 + ⟪smoothGrad dψ dω z - v draw, xStep draw - x⟫_ℝ :=
      hpt_gap draw
    exact three_point_smooth_step hγ_pos hγLf_le y _ yRef (by linarith only [hg0, hsq])
  have hexp := stepExpect_mono law.prob_nonneg hpt
  rw [stepExpect_add, stepExpect_const_mul, stepExpect_add, stepExpect_const law,
    stepExpect_const_mul] at hexp
  have herr : 2 * γ * stepExpect law.prob
      (fun draw ↦ ⟪smoothGrad dψ dω z - v draw, xStep draw - x⟫_ℝ) ≤
      2 * γ ^ 2 * (1 + η) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖smoothCompGrad dψ dω i z - smoothCompGrad dψ dω i xStar‖ ^ 2) +
      4 * γ ^ 2 * (1 + η⁻¹) * Lf * lyapunovH m :=
    (mul_le_mul_of_nonneg_left
      (stepExpect_inner_grad_err_le law dψ dω g h hg hγ_pos hη y xStar x α hm)
      (by positivity : 0 ≤ 2 * γ)).trans_eq (by ring)
  linarith only [hexp, herr]

private lemma dense_ergodic_mem_domains {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g h : EuclideanSpace ℝ ι → EReal)
    {γ : ℝ} (hγ_pos : 0 < γ) (hg : IsProperConvexLSC g) (hh : IsProperConvexLSC h)
    (init : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι)) (t : ℕ)
    (ωPath : Fin (t + 1) → Fin n × Finset (Fin n)) :
    (∀ k ∈ Finset.range (t + 1), g (vrtosDenseX dψ dω g h γ init (t + 1) ωPath k) ≠ ⊤) ∧
      (∀ k ∈ Finset.range (t + 1),
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h
          (vrtosDenseU dψ dω g h γ init (t + 1) ωPath k) ≠ ⊤) ∧
      g (ergodicAvg (vrtosDenseX dψ dω g h γ init (t + 1) ωPath) t) ≠ ⊤ ∧
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h
        (ergodicAvg (vrtosDenseU dψ dω g h γ init (t + 1) ωPath) t) ≠ ⊤ := by
  have hx_seq : ∀ k ∈ Finset.range (t + 1),
      g (vrtosDenseX dψ dω g h γ init (t + 1) ωPath k) ≠ ⊤ := fun k hk ↦ by
    rw [vrtosDenseX_of_lt dψ dω g h γ init ωPath (Finset.mem_range.1 hk)]
    exact apply_scaledProx_ne_top Matrix.PosDef.one hγ_pos hg.1 hg.2.1 hg.2.2 _
  have hu_seq : ∀ k ∈ Finset.range (t + 1),
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h
        (vrtosDenseU dψ dω g h γ init (t + 1) ωPath k) ≠ ⊤ := fun k _ ↦ by
    rw [vrtosDenseU_apply, vrtosDenseZ_apply]
    have hmem : dualIterate 1 γ (vrtosDenseY dψ dω g h γ init (t + 1) ωPath k)
        (scaledProx 1 γ h (vrtosDenseY dψ dω g h γ init (t + 1) ωPath k)) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) h
          (scaledProx 1 γ h (vrtosDenseY dψ dω g h γ init (t + 1) ωPath k)) := by
      simpa only [dualIterate_def, inv_one] using
        smul_toEuclideanLin_sub_scaledProx_mem_subdifferential Matrix.PosDef.one hγ_pos hh.1 hh.2.1
          hh.2.2 (vrtosDenseY dψ dω g h γ init (t + 1) ωPath k)
    exact TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential
      (innerₗ (EuclideanSpace ℝ ι)) hmem
  have hconv_g :=
    (convexOn_splittingLagrangian_left (h := h) (convexOn_const 0 convex_univ) hg.1 hg.2.1 0).1
  have hconv_h := (convexOn_neg_splittingLagrangian_right (fun _ ↦ 0) g hh.1 0).1
  refine ⟨hx_seq, hu_seq, ?_, ?_⟩
  · rw [ergodicAvg_def, Finset.smul_sum]
    exact hconv_g.sum_mem (fun _ _ ↦ by positivity) (ergodicAvg_weights_sum_one' t) hx_seq
  · rw [ergodicAvg_def, Finset.smul_sum]
    exact hconv_h.sum_mem (fun _ _ ↦ by positivity) (ergodicAvg_weights_sum_one' t) hu_seq

private lemma isProperConvexLSC_of_real_lipschitz {ι : Type*} [Fintype ι] {βh : NNReal}
    {hReal : EuclideanSpace ℝ ι → ℝ} (hh_conv : ConvexOn ℝ Set.univ hReal)
    (hh_lip : LipschitzWith βh hReal) : IsProperConvexLSC (fun x ↦ (hReal x : EReal)) :=
  ⟨TauCeti.isProper_coe hReal,
    by simpa only [mem_univ, ↓reduceIte] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hh_conv,
    (EReal.continuous_coe_iff.2 hh_lip.continuous).lowerSemicontinuous⟩

private lemma norm_le_of_mem_subdifferential_lipschitz {ι : Type*} [Fintype ι] {βh : NNReal}
    {hReal : EuclideanSpace ℝ ι → ℝ} (hh_lip : LipschitzWith βh hReal) {z u : EuclideanSpace ℝ ι}
    (hu : u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
      (fun x ↦ (hReal x : EReal)) z) : ‖u‖ ≤ (βh : ℝ) := by
  have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ (EuclideanSpace ℝ ι)) hReal).1 hu
    (z + u)
  simp only [innerₗ_apply_apply, add_sub_cancel_left, real_inner_self_eq_norm_sq] at hsub
  have hlip := hh_lip.dist_le_mul (z + u) z
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at hlip
  have hsq : ‖u‖ * ‖u‖ ≤ (βh : ℝ) * ‖u‖ := by nlinarith [le_abs_self (hReal (z + u) - hReal z)]
  by_cases h0 : ‖u‖ = 0
  · rw [h0]; exact NNReal.coe_nonneg βh
  · exact le_of_mul_le_mul_right hsq (lt_of_le_of_ne (norm_nonneg u) (Ne.symm h0))

private lemma primalObj_eq_coe_of_ne_top {ι : Type*} {f hReal : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EReal} (hg : IsProperConvexLSC g) {x : EuclideanSpace ℝ ι}
    (hx : g x ≠ ⊤) :
    primalObj f g (fun w ↦ (hReal w : EReal)) x = ((f x + (g x).toReal + hReal x : ℝ) : EReal) := by
  rw [primalObj_def, ← EReal.coe_toReal hx (hg.1.ne_bot x)]; norm_cast

private lemma obj_C0_scalar_bound {Lf q n βh y0x y0y y1y y1x z0x y1y0 H0 W1 : ℝ}
    (hq : 0 < q) (hn : 0 < n) (hLf : 0 < Lf) (hβ : 0 ≤ βh) (hH0 : 0 ≤ H0)
    (htri : y1y0 ≤ y1y + y0y)
    (hy0x : y0x ^ 2 ≤ 2 * z0x ^ 2 + 2 * (1 / (3 * Lf)) ^ 2 * βh ^ 2)
    (hW1 : (3 * Lf * q / (2 * n)) * y1y ^ 2 + (3 * Lf * q / (8 * n)) * y1x ^ 2 ≤ W1) :
    (4 * n / q) * ((3 * Lf * q / (2 * n)) * y0y ^ 2 + H0 +
        (3 * Lf * q / (8 * n)) * y0x ^ 2 - W1) + βh * y1y0 ≤
      (10 * n / q) * ((6 * Lf * q / (20 * n)) * z0x ^ 2 +
        (3 * Lf * q / (2 * n)) * y0y ^ 2 + (q / (15 * n * Lf)) * βh ^ 2 + H0) := by
  let γ := 1 / (3 * Lf)
  let Δ := (3 * Lf * q / (2 * n)) * y0y ^ 2 + (3 * Lf * q / (8 * n)) * y0x ^ 2 -
    ((3 * Lf * q / (2 * n)) * y1y ^ 2 + (3 * Lf * q / (8 * n)) * y1x ^ 2)
  let C0 := (6 * Lf * q / (20 * n)) * z0x ^ 2 + (3 * Lf * q / (2 * n)) * y0y ^ 2 +
    (q / (15 * n * Lf)) * βh ^ 2
  have hγ : 0 < γ := div_pos zero_lt_one (by positivity)
  have hH_part : (4 * n / q) * H0 ≤ (10 * n / q) * H0 :=
    mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hq).2 (by linarith)) hH0
  have hW_step : (4 * n / q) * ((3 * Lf * q / (2 * n)) * y0y ^ 2 + H0 +
      (3 * Lf * q / (8 * n)) * y0x ^ 2 - W1) ≤ (4 * n / q) * Δ + (4 * n / q) * H0 := by
    calc (4 * n / q) * ((3 * Lf * q / (2 * n)) * y0y ^ 2 + H0 +
          (3 * Lf * q / (8 * n)) * y0x ^ 2 - W1)
      _ ≤ (4 * n / q) * (Δ + H0) :=
        mul_le_mul_of_nonneg_left (by dsimp only [Δ]; linarith only [hW1]) (by positivity)
      _ = _ := by ring
  have htri_β : βh * y1y0 ≤ βh * (y1y + y0y) := mul_le_mul_of_nonneg_left htri hβ
  have hrem : (4 * n / q) * Δ + βh * (y1y + y0y) ≤ (10 * n / q) * C0 := by
    suffices hm : 2 * γ * ((4 * n / q) * Δ + βh * (y1y + y0y)) ≤ 2 * γ * ((10 * n / q) * C0) from
      le_of_mul_le_mul_left hm (by positivity : 0 < 2 * γ)
    have hL : 2 * γ * ((4 * n / q) * Δ + βh * (y1y + y0y)) =
        y0x ^ 2 + 4 * y0y ^ 2 - 4 * y1y ^ 2 - y1x ^ 2 + 2 * γ * βh * (y1y + y0y) := by
      dsimp only [γ, Δ]; field_simp [hq.ne', hn.ne', hLf.ne']; ring
    have hR : 2 * γ * ((10 * n / q) * C0) = 2 * z0x ^ 2 + 10 * y0y ^ 2 + 4 * γ ^ 2 * βh ^ 2 := by
      dsimp only [γ, C0]; field_simp [hq.ne', hn.ne', hLf.ne']; ring
    rw [hL, hR]
    nlinarith [hy0x, sq_nonneg y1x, sq_nonneg (2 * y1y - (1 / 2) * γ * βh),
      sq_nonneg (y0y - (1 / 6) * γ * βh), mul_nonneg (sq_nonneg γ) (sq_nonneg βh)]
  change _ ≤ (10 * n / q) * (C0 + H0)
  have hC0_split : (10 * n / q) * (C0 + H0) = (10 * n / q) * C0 + (10 * n / q) * H0 := by ring
  linarith only [hW_step, htri_β, hH_part, hrem, hC0_split]

private lemma stepExpect_lyapunov_dense {ι : Type*} [Nonempty ι] [Fintype ι] [DecidableEq ι]
    {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q)
    (ψ : Fin n → EuclideanSpace ℝ ι → ℝ) (ω : EuclideanSpace ℝ ι → ℝ)
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g h : EuclideanSpace ℝ ι → EReal)
    (hψ_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (ψ i)) (hω_conv : ConvexOn ℝ Set.univ ω)
    {Lψ Lω γ β' c : ℝ}
    (hψ_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i))
    (hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω)
    (hg : IsProperConvexLSC g) (hh : IsProperConvexLSC h)
    (hLf : 0 < Lψ + Lω) (hγ : 0 < γ) (hβ : 0 < β') (hc : 0 ≤ c) {y yStar : EuclideanSpace ℝ ι}
    (hyStar : tosMap 1 γ (smoothGrad dψ dω) g h yStar = yStar)
    (α : Fin n → EuclideanSpace ℝ ι) {m : Fin n → ℝ}
    (hm : ∀ i : Fin n, ‖α i - dψ i (scaledProx 1 γ h yStar)‖ ^ 2 ≤ 2 * (Lψ + Lω) * m i) :
    let Lf := Lψ + Lω; let z := scaledProx 1 γ h y; let xStar := scaledProx 1 γ h yStar
    stepExpect law.prob (fun draw ↦
        lyapunovVal c (vrtosStep dψ dω g h γ (y, α) draw).1 yStar
          (memLyapunovStep ψ ω z xStar draw.2 m)) ≤
      lyapunovVal c y yStar m +
        (2 * Lf * c * γ ^ 2 * (1 + β'⁻¹) - q / (n : ℝ)) * lyapunovH m +
        c * (γ ^ 2 * (1 + β') - γ / Lf) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖smoothCompGrad dψ dω i z - smoothCompGrad dψ dω i xStar‖ ^ 2) +
        (-2 * c * γ + q / (n : ℝ)) * bregmanDivergence (smoothObj ψ ω) z xStar := by
  intro Lf z xStar
  let blockOf : ι → Unit := fun _ ↦ (); let T : Fin n → Finset Unit := fun _ ↦ Finset.univ
  have hcov : IsBlockSupportCover blockOf dψ T :=
    ⟨fun _ _ ↦ by
      rw [blockProj_univ, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply],
      fun _ ↦ ⟨⟨0, law.n_pos⟩, Finset.mem_univ _⟩⟩
  have hω_sep : IsBlockSeparableSmooth blockOf ω dω :=
    ⟨hω_smooth.hasFDerivAt, fun _ ↦ ω, fun _ _ ↦ by
      rw [show (blockProj blockOf {()} : Matrix ι ι ℝ) = 1 by
        ext a b; simp [blockProj_apply, Matrix.one_apply, blockOf],
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply], fun _ ↦ by simp⟩
  have hg_sep : IsBlockSeparableSubdiff blockOf g := by
    rw [isBlockSeparableSubdiff_iff]; intro z₁ z₂ u₁ u₂ hz₁ hz₂ _
    have hm_sub :=
      TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ ι)) hz₂ hz₁
    simp only [innerₗ_apply_apply] at hm_sub; rw [← sub_nonneg, ← inner_sub_right] at hm_sub
    have hsum : ∑ c₀ : ι, (z₁ c₀ - z₂ c₀) * (u₁ c₀ - u₂ c₀) = inner ℝ (z₁ - z₂) (u₁ - u₂) := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
    rw [Finset.filter_true_of_mem (fun _ _ ↦ by simp [blockOf]), hsum]; exact hm_sub
  have hdMax : maxReweight T = 1 := maxReweight_univ law.n_pos
  have hD : reweightMatrix blockOf T = 1 := reweightMatrix_univ law.n_pos blockOf
  have hDinv : (reweightMatrix blockOf T)⁻¹ = 1 := by rw [hD, inv_one]
  have hα : ∀ i : Fin n, (blockProj blockOf (T i)).toEuclideanLin (α i) = α i := fun _ ↦ by
    dsimp only [T]
    rw [blockProj_univ, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  have hly := stepExpect_lyapunov_inequality law blockOf T ψ ω dψ dω g h hcov hω_sep hg hh hg_sep
    le_rfl le_rfl (fun i ↦ strongConvexOn_iff_convex.2 (by simpa using hψ_conv i))
    (strongConvexOn_iff_convex.2 (by simpa using hω_conv)) hψ_smooth hω_smooth
    (by simpa [hdMax] using hLf) hγ hβ zero_lt_one hc (y := y) (by simpa [hD] using hyStar) hα
    (by simpa [hdMax, hDinv] using hm)
  dsimp only at hly
  have hstep_eq (draw : Fin n × Finset (Fin n)) :
      vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw = vrtosStep dψ dω g h γ (y, α) draw :=
    vrtosSparseStep_univ_eq_vrtosStep blockOf dψ dω g h γ (y, α) draw
  have haux_eq (i : Fin n) (w : EuclideanSpace ℝ ι) :
      auxSmoothCompGrad blockOf T dψ dω i w = smoothCompGrad dψ dω i w := by
    dsimp only [T]; rw [auxSmoothCompGrad_def, blockProj_univ, reweightMatrix_univ law.n_pos,
      Matrix.one_mul, smoothCompGrad_def]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  simp_rw [hstep_eq, hDinv, hdMax, one_mul, haux_eq] at hly
  refine hly.trans_eq ?_
  dsimp only [Lf, z, xStar]; field_simp [hLf.ne', (Nat.cast_pos.2 law.n_pos).ne']; ring

private lemma dense_memLyapunov_props {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (ψ : Fin n → EuclideanSpace ℝ ι → ℝ) (ω : EuclideanSpace ℝ ι → ℝ)
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g h : EuclideanSpace ℝ ι → EReal)
    (hψ_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (ψ i)) (hω_conv : ConvexOn ℝ Set.univ ω)
    {Lψ Lω γ : ℝ} (hLf_pos : 0 < Lψ + Lω)
    (hψ_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i))
    (hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω)
    (init : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι)) (xStar : EuclideanSpace ℝ ι) :
    let mSeq := memLyapunov (id : ι → ι) (fun _ ↦ Finset.univ) ψ ω dψ dω g h γ (Lψ + Lω) init xStar
    (∀ k tape j, 0 ≤ mSeq k tape j) ∧
      (∀ k tape j, ‖(vrtosIter dψ dω g h γ init k tape).2 j - dψ j xStar‖ ^ 2 ≤
        2 * (Lψ + Lω) * mSeq k tape j) :=
  ⟨memLyapunov_nonneg (id : ι → ι) (fun _ ↦ Finset.univ) ψ ω dψ dω g h γ (Lf := Lψ + Lω) init
      xStar hLf_pos.le (fun j ↦ convexOn_smoothComp j (hψ_conv j) hω_conv)
      (fun j w ↦ ((hasLipschitzGrad_smoothComp j (hψ_smooth j)
        hω_smooth).hasFDerivAt w).differentiableAt),
    fun k tape j ↦ by
      rw [vrtosIter_def]
      exact norm_vrtosSparseIter_mem_sub_sq_le (id : ι → ι) (fun _ ↦ Finset.univ) ψ ω dψ dω g h
        (γ := γ) (Lf := Lψ + Lω) hLf_pos (by linarith [hω_smooth.nonneg]) hψ_conv hψ_smooth
        hω_conv (fun w ↦ (hω_smooth.hasFDerivAt w).differentiableAt) init xStar k tape j⟩

private lemma lyapunovH_init_le_of_le {ι : Type*} [Fintype ι] {n : ℕ}
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (init : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι)) (xStar : EuclideanSpace ℝ ι)
    {Lf Leff : ℝ} (hLf : 0 < Lf) (hle : Lf ≤ Leff) :
    lyapunovH (fun j ↦ (1 / (2 * Leff)) * ‖init.2 j - dψ j xStar‖ ^ 2) ≤
      lyapunovH (fun j ↦ (1 / (2 * Lf)) * ‖init.2 j - dψ j xStar‖ ^ 2) := by
  rw [lyapunovH_def, lyapunovH_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (by positivity : 0 < 2 * Lf) (by linarith)) (sq_nonneg _))
    (inv_nonneg.2 (Nat.cast_nonneg n))

end PrivateHelpers

/-! ### Saddle-Point Recursive Inequality -/

section SaddlePointInequality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-step expected Lagrangian saddle-point recursive inequality for Dense VR-TOS: for step
size `0 < γ ≤ 1 / Lf`, variance parameter `η > 0`, memory bound `‖α_i - dψ_i(xStar)‖² ≤ 2 Lf m_i`,
and reference pair `(x, u)` in `dom g × dom h^*` with `yRef = x + γ • u`, bounds
`2 γ E[L(x_t, u) - L(x, u_t)] + E[‖y_{t+1} - yRef‖²]`. -/
theorem stepExpect_saddle_point_inequality {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q)
    (ψ : Fin n → EuclideanSpace ℝ ι → ℝ) (ω : EuclideanSpace ℝ ι → ℝ)
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g h : EuclideanSpace ℝ ι → EReal)
    (hψ_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (ψ i)) (hω_conv : ConvexOn ℝ Set.univ ω)
    {Lψ Lω Lf γ η : ℝ}
    (hψ_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i))
    (hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω)
    (hg : IsProperConvexLSC g) (hh : IsProperConvexLSC h)
    (hLf_ge : Lψ + Lω ≤ Lf) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / Lf) (hη : 0 < η)
    (y xStar : EuclideanSpace ℝ ι) (α : Fin n → EuclideanSpace ℝ ι) {m : Fin n → ℝ}
    (hm : ∀ i : Fin n, ‖α i - dψ i xStar‖ ^ 2 ≤ 2 * Lf * m i)
    (x u : EuclideanSpace ℝ ι) (hx_dom : g x ≠ ⊤)
    (hu_dom : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h u ≠ ⊤) :
    let z := scaledProx 1 γ h y; let uStep := dualIterate 1 γ y z
    let xStep (draw : Fin n × Finset (Fin n)) :=
      scaledProx 1 γ g ((2 : ℝ) • z - y - γ • (dψ draw.1 z - α draw.1 + (memAvg α + dω z)))
    let yRef := x + γ • u
    2 * γ * stepExpect law.prob (fun draw ↦
        splittingLagrangian (smoothObj ψ ω) g h (xStep draw) u -
          splittingLagrangian (smoothObj ψ ω) g h x uStep) +
      stepExpect law.prob (fun draw ↦ ‖(vrtosStep dψ dω g h γ (y, α) draw).1 - yRef‖ ^ 2) ≤
    ‖y - yRef‖ ^ 2 +
      2 * γ ^ 2 * (1 + η) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖smoothCompGrad dψ dω i z - smoothCompGrad dψ dω i xStar‖ ^ 2) +
      4 * γ ^ 2 * (1 + η⁻¹) * Lf * lyapunovH m := by
  intro z uStep xStep yRef
  have hLf_nn : 0 ≤ Lf :=
    (add_nonneg (hψ_smooth ⟨0, law.n_pos⟩).nonneg hω_smooth.nonneg).trans hLf_ge
  have hLf_pos : 0 < Lf := lt_of_le_of_ne hLf_nn fun h0 ↦ by rw [← h0, div_zero] at hγ_le; linarith
  have hγLf_le : γ * Lf ≤ 1 := (le_div_iff₀ hLf_pos).1 hγ_le
  have hf_conv := convexOn_smoothObj hψ_conv hω_conv
  have hf_smooth := hasLipschitzGrad_mono hLf_ge
    (hasLipschitzGrad_smoothObj law.n_pos hψ_smooth hω_smooth)
  have hu_mem : uStep ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) h z := by
    simpa only [uStep, dualIterate_def, inv_one] using
      smul_toEuclideanLin_sub_scaledProx_mem_subdifferential Matrix.PosDef.one hγ_pos hh.1 hh.2.1
        hh.2.2 y
  have hz_conj :=
    (mem_subdifferential_iff_mem_subdifferential_conjugate hh.1 hh.2.1 hh.2.2).1 hu_mem
  have hconj_diff :
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h uStep).toReal -
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h u).toReal ≤ ⟪z, uStep - u⟫_ℝ := by
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
      (innerₗ (EuclideanSpace ℝ ι)) hz_conj hu_dom
    simp only [innerₗ_apply_apply] at hsub
    have hin : ⟪u - uStep, z⟫_ℝ = -⟪z, uStep - u⟫_ℝ := by
      rw [real_inner_comm, show u - uStep = -(uStep - u) by abel, inner_neg_right]
    linarith only [hsub, hin]
  have hy_z : y - z = γ • uStep := by
    simp only [uStep, dualIterate_def, inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply, smul_smul, mul_inv_cancel₀ hγ_pos.ne', one_smul]
  refine stepExpect_three_point_grad_err_le law dψ dω g h hg hγ_pos hγLf_le hη y xStar x yRef α hm
    _ fun draw ↦ ?_
  intro z' v xStep' yNext
  have hyNext_eq : yNext = y + (xStep draw - z) := by dsimp only [yNext]; rw [vrtosStep_eq]
  have hy_diff : z - xStep draw = y - yNext := by rw [hyNext_eq]; abel
  have hyNext_ref : yNext - yRef = (xStep draw - x) + γ • (uStep - u) := by
    dsimp only [yRef]; rw [hyNext_eq, show y + (xStep draw - z) - (x + γ • u) =
      (xStep draw - x) + ((y - z) - γ • u) by abel, hy_z, ← smul_sub]
  have hfg : smoothObj ψ ω (xStep draw) + (g (xStep draw)).toReal -
      smoothObj ψ ω x - (g x).toReal ≤
      γ⁻¹ * ⟪z - xStep draw, xStep draw - x⟫_ℝ + (Lf / 2) * ‖z - xStep draw‖ ^ 2 -
        ⟪uStep, xStep draw - x⟫_ℝ + ⟪smoothGrad dψ dω z - v, xStep draw - x⟫_ℝ :=
    step_fg_suboptimality_le g h hf_conv hf_smooth hg hγ_pos y α hx_dom draw
  have hlag_eq : splittingLagrangian (smoothObj ψ ω) g h (xStep draw) u -
      splittingLagrangian (smoothObj ψ ω) g h x uStep =
      (smoothObj ψ ω (xStep draw) + (g (xStep draw)).toReal - smoothObj ψ ω x - (g x).toReal) +
        ((TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h uStep).toReal -
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h u).toReal) +
        ⟪xStep draw, u⟫_ℝ - ⟪x, uStep⟫_ℝ := by simp only [splittingLagrangian_def]; ring
  have hin_comb : -⟪uStep, xStep draw - x⟫_ℝ + ⟪z, uStep - u⟫_ℝ +
      ⟪xStep draw, u⟫_ℝ - ⟪x, uStep⟫_ℝ = ⟪z - xStep draw, uStep - u⟫_ℝ := by
    rw [inner_sub_right, inner_sub_right, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm uStep (xStep draw), real_inner_comm uStep x]; ring
  have hin_y : γ⁻¹ * ⟪z - xStep draw, xStep draw - x⟫_ℝ + ⟪z - xStep draw, uStep - u⟫_ℝ =
      γ⁻¹ * ⟪y - yNext, yNext - yRef⟫_ℝ := by
    rw [hy_diff, hyNext_ref, inner_add_right, real_inner_smul_right, mul_add, ← mul_assoc,
      inv_mul_cancel₀ hγ_pos.ne', one_mul]
  change _ ≤ γ⁻¹ * ⟪y - yNext, yNext - yRef⟫_ℝ + (Lf / 2) * ‖z - xStep draw‖ ^ 2 +
    ⟪smoothGrad dψ dω z - v, xStep draw - x⟫_ℝ
  rw [hlag_eq]; linarith only [hfg, hconj_diff, hin_comb, hin_y]

end SaddlePointInequality

/-! ### Sublinear Saddle-Point and Primal Objective Convergence -/

section SublinearTheorems

variable {ι : Type*} [Nonempty ι] [Fintype ι] [DecidableEq ι]

/-- Sublinear `O(1 / (t + 1))` expected Lagrangian saddle-point convergence of Dense VR-TOS at the
canonical step size `γ = 1 / (3 * (Lψ + Lω))` for all `(x, u) ∈ dom g × dom h^*`. -/
theorem sublinear_convergence_saddle_at_step {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q)
    (hq : 0 < q) (ψ : Fin n → EuclideanSpace ℝ ι → ℝ) (ω : EuclideanSpace ℝ ι → ℝ)
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g h : EuclideanSpace ℝ ι → EReal)
    (hψ_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (ψ i)) (hω_conv : ConvexOn ℝ Set.univ ω)
    {Lψ Lω : ℝ} (hLf_pos : 0 < Lψ + Lω)
    (hψ_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i))
    (hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω)
    (hg : IsProperConvexLSC g) (hh : IsProperConvexLSC h)
    {yStar : EuclideanSpace ℝ ι}
    (hyStar : tosMap 1 (1 / (3 * (Lψ + Lω))) (smoothGrad dψ dω) g h yStar = yStar)
    (init : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι)) :
    let Lf := Lψ + Lω; let γ := 1 / (3 * Lf); let xStar := scaledProx 1 γ h yStar
    let m0 (j : Fin n) := (1 / (2 * Lf)) * ‖init.2 j - dψ j xStar‖ ^ 2
    ∀ (t : ℕ) (x u : EuclideanSpace ℝ ι),
      g x ≠ ⊤ →
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h u ≠ ⊤ →
      (∀ ωPath,
        g (ergodicAvg (vrtosDenseX dψ dω g h γ init (t + 1) ωPath) t) ≠ ⊤ ∧
          TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h
            (ergodicAvg (vrtosDenseU dψ dω g h γ init (t + 1) ωPath) t) ≠ ⊤) ∧
      pathExpect law.prob (t + 1) (fun ωPath ↦
        splittingLagrangian (smoothObj ψ ω) g h
            (ergodicAvg (vrtosDenseX dψ dω g h γ init (t + 1) ωPath) t) u -
          splittingLagrangian (smoothObj ψ ω) g h x
            (ergodicAvg (vrtosDenseU dψ dω g h γ init (t + 1) ωPath) t)) ≤
        (10 * (n : ℝ) / (q * ((t : ℝ) + 1))) *
          ((3 * Lf * q / (20 * (n : ℝ))) * ‖init.1 - (x + γ • u)‖ ^ 2 +
            (3 * Lf * q / (2 * (n : ℝ))) * ‖init.1 - yStar‖ ^ 2 +
            lyapunovH m0) := by
  intro Lf γ xStar m0 t x u hx hu
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 law.n_pos
  have hLf_pos' : 0 < Lf := hLf_pos
  have hγ_pos : 0 < γ := div_pos zero_lt_one (by positivity)
  have hγ_le_Lf : γ ≤ 1 / Lf := one_div_le_one_div_of_le hLf_pos' (by linarith)
  refine ⟨fun ωPath ↦ (dense_ergodic_mem_domains dψ dω g h hγ_pos hg hh init t ωPath).2.2, ?_⟩
  let c := 3 * Lf * q / (2 * (n : ℝ)); let lam := 3 * Lf * q / (20 * (n : ℝ)); let yRef := x + γ • u
  have hc_pos : 0 < c := div_pos (by positivity) (by positivity)
  have hlam_pos : 0 < lam := div_pos (by positivity) (by positivity)
  let mSeq := memLyapunov (id : ι → ι) (fun _ ↦ Finset.univ) ψ ω dψ dω g h γ Lf init xStar
  obtain ⟨hm_nn, hm_bound⟩ :=
    dense_memLyapunov_props (γ := γ) ψ ω dψ dω g h hψ_conv hω_conv hLf_pos hψ_smooth hω_smooth init
      xStar
  let W (k : ℕ) (tape : Fin k → Fin n × Finset (Fin n)) : ℝ :=
    lyapunovVal c (vrtosIter dψ dω g h γ init k tape).1 yStar (mSeq k tape) +
      lam * ‖(vrtosIter dψ dω g h γ init k tape).1 - yRef‖ ^ 2
  let G (k : ℕ) (tape : Fin (k + 1) → Fin n × Finset (Fin n)) : ℝ :=
    let st := vrtosIter dψ dω g h γ init k (fun j ↦ tape j.castSucc)
    let z := scaledProx 1 γ h st.1; let draw := tape (Fin.last k)
    let xStep := scaledProx 1 γ g
      ((2 : ℝ) • z - st.1 - γ • (dψ draw.1 z - st.2 draw.1 + (memAvg st.2 + dω z)))
    splittingLagrangian (smoothObj ψ ω) g h xStep u -
      splittingLagrangian (smoothObj ψ ω) g h x (dualIterate 1 γ st.1 z)
  have hstep : ∀ (k : ℕ) (tape : Fin k → Fin n × Finset (Fin n)),
      (q / (10 * (n : ℝ))) * stepExpect law.prob (fun s ↦ G k (Fin.snoc tape s)) +
        stepExpect law.prob (fun s ↦ W (k + 1) (Fin.snoc tape s)) ≤ W k tape := fun k tape ↦ by
    let st := vrtosIter dψ dω g h γ init k tape
    have hly := stepExpect_lyapunov_dense law ψ ω dψ dω g h hψ_conv hω_conv hψ_smooth hω_smooth
      hg hh hLf_pos hγ_pos (by norm_num : (0 : ℝ) < 3 / 2) hc_pos.le (y := st.1) hyStar st.2
      (hm_bound k tape)
    dsimp only at hly; rw [Prod.mk.eta] at hly
    have hsad := stepExpect_saddle_point_inequality law ψ ω dψ dω g h hψ_conv hω_conv hψ_smooth
      hω_smooth hg hh (le_rfl : Lψ + Lω ≤ Lf) hγ_pos hγ_le_Lf (by norm_num : (0 : ℝ) < 3 / 2)
      st.1 xStar st.2 (hm_bound k tape) x u hx hu
    dsimp only at hsad; rw [Prod.mk.eta] at hsad
    have hsnoc_G (s : Fin n × Finset (Fin n)) : G k (Fin.snoc tape s) =
        let z := scaledProx 1 γ h st.1
        let xStep := scaledProx 1 γ g
          ((2 : ℝ) • z - st.1 - γ • (dψ s.1 z - st.2 s.1 + (memAvg st.2 + dω z)))
        splittingLagrangian (smoothObj ψ ω) g h xStep u -
          splittingLagrangian (smoothObj ψ ω) g h x (dualIterate 1 γ st.1 z) := by
      dsimp only [G, st]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hsnoc_W (s : Fin n × Finset (Fin n)) : W (k + 1) (Fin.snoc tape s) =
        lyapunovVal c (vrtosStep dψ dω g h γ st s).1 yStar
          (memLyapunovStep ψ ω (scaledProx 1 γ h st.1) xStar s.2 (mSeq k tape)) +
          lam * ‖(vrtosStep dψ dω g h γ st s).1 - yRef‖ ^ 2 := by
      dsimp only [W, mSeq, st]; rw [vrtosIter_succ, memLyapunov_succ]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, reweightMatrix_univ law.n_pos, inv_one,
        ← vrtosIter_def]
    simp_rw [hsnoc_G, hsnoc_W]; rw [stepExpect_add, stepExpect_const_mul]
    have hbr_B : -2 * c * γ + q / (n : ℝ) = 0 := by
      dsimp only [c, γ]; field_simp [hn_pos.ne', hLf_pos'.ne']; ring
    rw [hbr_B, zero_mul, add_zero] at hly
    refine lyapunov_gap_combine hly hsad hlam_pos.le ?_ ?_ ?_
    · dsimp only [lam, γ]; field_simp [hn_pos.ne', hLf_pos'.ne']; ring
    · change c * (γ ^ 2 * (1 + (3 / 2 : ℝ)) - γ / Lf) + _ = 0
      dsimp only [c, lam, γ]; field_simp [hn_pos.ne', hLf_pos'.ne']; ring
    · have hb : (2 * Lf * c * γ ^ 2 * (1 + (3 / 2 : ℝ)⁻¹) - q / (n : ℝ)) +
          lam * (4 * γ ^ 2 * (1 + (3 / 2 : ℝ)⁻¹) * Lf) = -(q / (3 * (n : ℝ))) := by
        dsimp only [c, lam, γ]; field_simp [hn_pos.ne', hLf_pos'.ne']; ring
      change ((2 * Lf * c * γ ^ 2 * (1 + (3 / 2 : ℝ)⁻¹) - q / (n : ℝ)) + _) * _ ≤ 0
      rw [hb]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity))
        (lyapunovH_nonneg (hm_nn k tape))
  let gSeq (ωPath : Fin (t + 1) → Fin n × Finset (Fin n)) (k : ℕ) : ℝ :=
    splittingLagrangian (smoothObj ψ ω) g h (vrtosDenseX dψ dω g h γ init (t + 1) ωPath k) u -
      splittingLagrangian (smoothObj ψ ω) g h x (vrtosDenseU dψ dω g h γ init (t + 1) ωPath k)
  have hgSeq : ∀ (ωPath : Fin (t + 1) → Fin n × Finset (Fin n)) {k : ℕ} (hk : k < t + 1),
      gSeq ωPath k =
        G k (fun j : Fin (k + 1) ↦ ωPath ⟨j.1, j.2.trans_le (Nat.succ_le_of_lt hk)⟩) := by
    intro ωPath k hk; dsimp only [gSeq, G]
    rw [prefix_castSucc_eq ωPath hk, prefix_last_eq ωPath hk,
      vrtosDenseX_of_lt dψ dω g h γ init ωPath hk, vrtosDenseU_apply, vrtosDenseZ_apply,
      vrtosDenseY_of_le dψ dω g h γ init ωPath hk.le]
  have htel := pathExpect_telescope_le law W G hstep t gSeq hgSeq
  have hW_nn : 0 ≤ pathExpect law.prob (t + 1) (W (t + 1)) := by
    rw [← pathExpect_const law (t + 1) 0]
    exact pathExpect_mono law.prob_nonneg (t + 1) fun ωPath ↦
      add_nonneg (lyapunovVal_nonneg hc_pos.le _ _ (hm_nn (t + 1) ωPath))
        (mul_nonneg hlam_pos.le (sq_nonneg _))
  have hW0_eq : W 0 Fin.elim0 =
      lam * ‖init.1 - yRef‖ ^ 2 + c * ‖init.1 - yStar‖ ^ 2 + lyapunovH m0 := by
    dsimp only [W, mSeq, m0]; rw [vrtosIter_zero, memLyapunov_zero, lyapunovVal_def]; ring
  have hsum_le : (q / (10 * (n : ℝ))) *
      pathExpect law.prob (t + 1) (fun ωPath ↦ ∑ k ∈ Finset.range (t + 1), gSeq ωPath k) ≤
      lam * ‖init.1 - yRef‖ ^ 2 + c * ‖init.1 - yStar‖ ^ 2 + lyapunovH m0 := by
    linarith only [htel, hW_nn, hW0_eq]
  have hexp_jensen := pathExpect_mono law.prob_nonneg (t + 1) fun ωPath ↦ by
    obtain ⟨hx_seq, hu_seq, _, _⟩ :=
      dense_ergodic_mem_domains dψ dω g h hγ_pos hg hh init t ωPath
    simpa only [gSeq, sub_eq_add_neg, ← mul_add, ← Finset.sum_add_distrib] using add_le_add
      (splittingLagrangian_ergodicAvg_le (h := h) (convexOn_smoothObj hψ_conv hω_conv) hg.1 hg.2.1
        (vrtosDenseX dψ dω g h γ init (t + 1) ωPath) t hx_seq u)
      (neg_splittingLagrangian_ergodicAvg_le (smoothObj ψ ω) g hh.1 x
        (vrtosDenseU dψ dω g h γ init (t + 1) ωPath) t hu_seq)
  rw [pathExpect_const_mul] at hexp_jensen
  have hscale := mul_le_mul_of_nonneg_left hsum_le
    (by positivity : 0 ≤ 10 * (n : ℝ) / (q * ((t : ℝ) + 1)))
  have hcancel : (10 * (n : ℝ) / (q * ((t : ℝ) + 1))) * ((q / (10 * (n : ℝ))) *
      pathExpect law.prob (t + 1) (fun ωPath ↦ ∑ k ∈ Finset.range (t + 1), gSeq ωPath k)) =
      ((t : ℝ) + 1)⁻¹ *
        pathExpect law.prob (t + 1) (fun ωPath ↦ ∑ k ∈ Finset.range (t + 1), gSeq ωPath k) := by
    field_simp [hq.ne', hn_pos.ne', (by positivity : (t : ℝ) + 1 ≠ 0)]
  rw [hcancel] at hscale; exact hexp_jensen.trans hscale

/-- Sublinear `O(1 / (t + 1))` expected Lagrangian saddle-point convergence of Dense VR-TOS for
arbitrary step size `0 < γ ≤ 1 / (3 * (Lψ + Lω))`, via effective smoothness `Leff = 1 / (3 * γ)`. -/
theorem sublinear_convergence_saddle {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q) (hq : 0 < q)
    (ψ : Fin n → EuclideanSpace ℝ ι → ℝ) (ω : EuclideanSpace ℝ ι → ℝ)
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g h : EuclideanSpace ℝ ι → EReal)
    (hψ_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (ψ i)) (hω_conv : ConvexOn ℝ Set.univ ω)
    {Lψ Lω γ : ℝ} (hLf_pos : 0 < Lψ + Lω)
    (hψ_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i))
    (hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω)
    (hg : IsProperConvexLSC g) (hh : IsProperConvexLSC h)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / (3 * (Lψ + Lω))) {yStar : EuclideanSpace ℝ ι}
    (hyStar : tosMap 1 γ (smoothGrad dψ dω) g h yStar = yStar)
    (init : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι)) :
    let Lf := Lψ + Lω; let Leff := 1 / (3 * γ); let xStar := scaledProx 1 γ h yStar
    let m0 (j : Fin n) := (1 / (2 * Lf)) * ‖init.2 j - dψ j xStar‖ ^ 2
    ∀ (t : ℕ) (x u : EuclideanSpace ℝ ι),
      g x ≠ ⊤ →
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h u ≠ ⊤ →
      (∀ ωPath,
        g (ergodicAvg (vrtosDenseX dψ dω g h γ init (t + 1) ωPath) t) ≠ ⊤ ∧
          TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h
            (ergodicAvg (vrtosDenseU dψ dω g h γ init (t + 1) ωPath) t) ≠ ⊤) ∧
      pathExpect law.prob (t + 1) (fun ωPath ↦
        splittingLagrangian (smoothObj ψ ω) g h
            (ergodicAvg (vrtosDenseX dψ dω g h γ init (t + 1) ωPath) t) u -
          splittingLagrangian (smoothObj ψ ω) g h x
            (ergodicAvg (vrtosDenseU dψ dω g h γ init (t + 1) ωPath) t)) ≤
        (10 * (n : ℝ) / (q * ((t : ℝ) + 1))) *
          ((3 * Leff * q / (20 * (n : ℝ))) * ‖init.1 - (x + γ • u)‖ ^ 2 +
            (3 * Leff * q / (2 * (n : ℝ))) * ‖init.1 - yStar‖ ^ 2 +
            lyapunovH m0) := by
  intro Lf Leff xStar m0 t x u hx hu
  have hLf_pos' : 0 < Lf := hLf_pos
  have hLf_le_Leff : Lf ≤ Leff := (le_div_iff₀ (by positivity : 0 < 3 * γ)).2
    (by linarith [(le_div_iff₀ (by positivity : 0 < 3 * Lf)).1 hγ_le])
  let Lψ' := Lψ + (Leff - Lf)
  have hLψ'_eq : Lψ' + Lω = Leff := by dsimp only [Lψ', Lf]; ring
  have hLeff_pos : 0 < Lψ' + Lω := by rw [hLψ'_eq]; exact hLf_pos'.trans_le hLf_le_Leff
  have hγ_eq : 1 / (3 * (Lψ' + Lω)) = γ := by
    rw [hLψ'_eq]; dsimp only [Leff]; field_simp [hγ_pos.ne']
  have hres := sublinear_convergence_saddle_at_step law hq ψ ω dψ dω g h hψ_conv hω_conv hLeff_pos
    (fun i ↦ hasLipschitzGrad_mono (by linarith : Lψ ≤ Lψ') (hψ_smooth i)) hω_smooth hg hh
    (by rwa [hγ_eq]) init t x u hx hu
  rw [hLψ'_eq, show 1 / (3 * Leff) = γ by dsimp only [Leff]; field_simp [hγ_pos.ne']] at hres
  exact ⟨hres.1, hres.2.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (lyapunovH_init_le_of_le dψ init xStar hLf_pos' hLf_le_Leff))
    (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) (by positivity)))⟩

/-- Repaired sublinear `O(1 / (t + 1))` expected primal objective convergence of Dense VR-TOS at
canonical step size `γ = 1 / (3 * (Lψ + Lω))` for `βh`-Lipschitz convex `hReal`. -/
theorem sublinear_convergence_obj_at_step {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q)
    (hq : 0 < q) (ψ : Fin n → EuclideanSpace ℝ ι → ℝ) (ω : EuclideanSpace ℝ ι → ℝ)
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ ι → EReal) (hReal : EuclideanSpace ℝ ι → ℝ)
    (hψ_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (ψ i)) (hω_conv : ConvexOn ℝ Set.univ ω)
    {Lψ Lω : ℝ} (hLf_pos : 0 < Lψ + Lω)
    (hψ_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i))
    (hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω) (hg : IsProperConvexLSC g)
    {βh : NNReal} (hh_conv : ConvexOn ℝ Set.univ hReal) (hh_lip : LipschitzWith βh hReal)
    {yStar : EuclideanSpace ℝ ι}
    (hyStar : tosMap 1 (1 / (3 * (Lψ + Lω))) (smoothGrad dψ dω) g
      (fun x ↦ (hReal x : EReal)) yStar = yStar)
    (init : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι)) :
    let Lf := Lψ + Lω; let γ := 1 / (3 * Lf)
    let h : EuclideanSpace ℝ ι → EReal := fun x ↦ (hReal x : EReal)
    let xStar := scaledProx 1 γ h yStar; let z0 := scaledProx 1 γ h init.1
    let m0 (j : Fin n) := (1 / (2 * Lf)) * ‖init.2 j - dψ j xStar‖ ^ 2
    ∀ t : ℕ,
      ((∀ ωPath,
        primalObj (smoothObj ψ ω) g h
            (ergodicAvg (vrtosDenseX dψ dω g h γ init (t + 1) ωPath) t) ≠ ⊤ ∧
          primalObj (smoothObj ψ ω) g h
            (ergodicAvg (vrtosDenseX dψ dω g h γ init (t + 1) ωPath) t) ≠ ⊥) ∧
        primalObj (smoothObj ψ ω) g h xStar ≠ ⊤ ∧
        primalObj (smoothObj ψ ω) g h xStar ≠ ⊥) ∧
      pathExpect law.prob (t + 1) (fun ωPath ↦
        (primalObj (smoothObj ψ ω) g h
            (ergodicAvg (vrtosDenseX dψ dω g h γ init (t + 1) ωPath) t)).toReal -
          (primalObj (smoothObj ψ ω) g h xStar).toReal) ≤
        (10 * (n : ℝ) / (q * ((t : ℝ) + 1))) *
          ((6 * Lf * q / (20 * (n : ℝ))) * ‖z0 - xStar‖ ^ 2 +
            (3 * Lf * q / (2 * (n : ℝ))) * ‖init.1 - yStar‖ ^ 2 +
            (q / (15 * (n : ℝ) * Lf)) * (βh : ℝ) ^ 2 +
            lyapunovH m0) := by
  intro Lf γ h xStar z0 m0 t
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 law.n_pos
  have hLf_pos' : 0 < Lf := hLf_pos
  have hLf_ne : Lf ≠ 0 := hLf_pos'.ne'
  have hγ_pos : 0 < γ := div_pos zero_lt_one (by positivity)
  have hγLf_le : γ * Lf ≤ 1 :=
    (le_div_iff₀ hLf_pos').1 (one_div_le_one_div_of_le hLf_pos' (by linarith))
  have hh_reg : IsProperConvexLSC h := isProperConvexLSC_of_real_lipschitz hh_conv hh_lip
  have hf_conv := convexOn_smoothObj hψ_conv hω_conv
  have hf_smooth := hasLipschitzGrad_smoothObj law.n_pos hψ_smooth hω_smooth
  have hxStar_dom : g xStar ≠ ⊤ := by
    have htos := hyStar; rw [tosMap_one] at htos; dsimp only [xStar] at htos
    have heq : xStar = scaledProx 1 γ g ((2 : ℝ) • xStar - yStar - γ • smoothGrad dψ dω xStar) :=
      eq_of_sub_eq_zero (by
        rw [show xStar - scaledProx 1 γ g ((2 : ℝ) • xStar - yStar - γ • smoothGrad dψ dω xStar) =
          -((yStar - xStar + scaledProx 1 γ g
            ((2 : ℝ) • xStar - yStar - γ • smoothGrad dψ dω xStar)) - yStar) by abel,
          sub_eq_zero.2 htos, neg_zero])
    rw [heq]; exact apply_scaledProx_ne_top Matrix.PosDef.one hγ_pos hg.1 hg.2.1 hg.2.2 _
  have hP_xStar := primalObj_eq_coe_of_ne_top (f := smoothObj ψ ω) (hReal := hReal) hg hxStar_dom
  refine ⟨⟨fun ωPath ↦ ?_, by rw [hP_xStar]; exact EReal.coe_ne_top _,
      by rw [hP_xStar]; exact EReal.coe_ne_bot _⟩, ?_⟩
  · have hxBar := (dense_ergodic_mem_domains dψ dω g h hγ_pos hg hh_reg init t ωPath).2.2.1
    rw [primalObj_eq_coe_of_ne_top (f := smoothObj ψ ω) (hReal := hReal) hg hxBar]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  let PStar := smoothObj ψ ω xStar + (g xStar).toReal + hReal xStar
  let c := 3 * Lf * q / (2 * (n : ℝ)); let lam := 3 * Lf * q / (8 * (n : ℝ))
  have hc_pos : 0 < c := div_pos (by positivity) (by positivity)
  have hlam_pos : 0 < lam := div_pos (by positivity) (by positivity)
  let mSeq := memLyapunov (id : ι → ι) (fun _ ↦ Finset.univ) ψ ω dψ dω g h γ Lf init xStar
  obtain ⟨hm_nn, hm_bound⟩ :=
    dense_memLyapunov_props (γ := γ) ψ ω dψ dω g h hψ_conv hω_conv hLf_pos hψ_smooth hω_smooth init
      xStar
  let W (k : ℕ) (tape : Fin k → Fin n × Finset (Fin n)) : ℝ :=
    lyapunovVal c (vrtosIter dψ dω g h γ init k tape).1 yStar (mSeq k tape) +
      lam * ‖(vrtosIter dψ dω g h γ init k tape).1 - xStar‖ ^ 2
  let G (k : ℕ) (tape : Fin (k + 1) → Fin n × Finset (Fin n)) : ℝ :=
    let st := vrtosIter dψ dω g h γ init k (fun j ↦ tape j.castSucc)
    let z := scaledProx 1 γ h st.1; let draw := tape (Fin.last k)
    let xStep := scaledProx 1 γ g
      ((2 : ℝ) • z - st.1 - γ • (dψ draw.1 z - st.2 draw.1 + (memAvg st.2 + dω z)))
    smoothObj ψ ω xStep + (g xStep).toReal + hReal z - PStar
  have hstep : ∀ (k : ℕ) (tape : Fin k → Fin n × Finset (Fin n)),
      (q / (4 * (n : ℝ))) * stepExpect law.prob (fun s ↦ G k (Fin.snoc tape s)) +
        stepExpect law.prob (fun s ↦ W (k + 1) (Fin.snoc tape s)) ≤ W k tape := fun k tape ↦ by
    let st := vrtosIter dψ dω g h γ init k tape
    let z := scaledProx 1 γ h st.1; let uStep := dualIterate 1 γ st.1 z
    have hu_mem : uStep ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) h z := by
      simpa only [uStep, dualIterate_def, inv_one] using
        smul_toEuclideanLin_sub_scaledProx_mem_subdifferential Matrix.PosDef.one hγ_pos hh_reg.1
          hh_reg.2.1 hh_reg.2.2 st.1
    have hh_diff : hReal z - hReal xStar ≤ ⟪uStep, z - xStar⟫_ℝ := by
      have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ (EuclideanSpace ℝ ι)) hReal).1
        hu_mem xStar
      simp only [innerₗ_apply_apply] at hsub
      have hin : ⟪xStar - z, uStep⟫_ℝ = -⟪uStep, z - xStar⟫_ℝ := by
        rw [real_inner_comm, show xStar - z = -(z - xStar) by abel, inner_neg_right]
      linarith only [hsub, hin]
    have hy_z : st.1 - z = γ • uStep := by
      simp only [uStep, dualIterate_def, inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one,
        LinearMap.id_apply, smul_smul, mul_inv_cancel₀ hγ_pos.ne', one_smul]
    have hgap_exp := stepExpect_three_point_grad_err_le law dψ dω g h hg hγ_pos hγLf_le
      zero_lt_one st.1 xStar xStar xStar st.2 (hm_bound k tape)
      (fun s ↦ smoothObj ψ ω (scaledProx 1 γ g
        ((2 : ℝ) • z - st.1 - γ • (dψ s.1 z - st.2 s.1 + (memAvg st.2 + dω z)))) +
        (g (scaledProx 1 γ g
          ((2 : ℝ) • z - st.1 - γ • (dψ s.1 z - st.2 s.1 + (memAvg st.2 + dω z))))).toReal +
        hReal z - PStar) fun draw ↦ by
      intro z' v xStep yNext
      have hyNext_eq : yNext = st.1 + (xStep - z) := by dsimp only [yNext]; rw [vrtosStep_eq]
      have hy_diff : z - xStep = st.1 - yNext := by rw [hyNext_eq]; abel
      have hyNext_xStar : yNext - xStar = (xStep - xStar) + γ • uStep := by
        rw [hyNext_eq, show st.1 + (xStep - z) - xStar = (xStep - xStar) + (st.1 - z) by abel, hy_z]
      have hfg : smoothObj ψ ω xStep + (g xStep).toReal -
          smoothObj ψ ω xStar - (g xStar).toReal ≤
          γ⁻¹ * ⟪z - xStep, xStep - xStar⟫_ℝ + (Lf / 2) * ‖z - xStep‖ ^ 2 -
            ⟪uStep, xStep - xStar⟫_ℝ + ⟪smoothGrad dψ dω z - v, xStep - xStar⟫_ℝ :=
        step_fg_suboptimality_le g h hf_conv hf_smooth hg hγ_pos st.1 st.2 hxStar_dom draw
      have hin_u : -⟪uStep, xStep - xStar⟫_ℝ + ⟪uStep, z - xStar⟫_ℝ = ⟪uStep, z - xStep⟫_ℝ := by
        rw [← sub_eq_neg_add, ← inner_sub_right]; congr 1; abel
      have hin_y : γ⁻¹ * ⟪z - xStep, xStep - xStar⟫_ℝ + ⟪uStep, z - xStep⟫_ℝ =
          γ⁻¹ * ⟪st.1 - yNext, yNext - xStar⟫_ℝ := by
        rw [real_inner_comm (z - xStep) uStep, hy_diff, hyNext_xStar, inner_add_right,
          real_inner_smul_right, mul_add, ← mul_assoc, inv_mul_cancel₀ hγ_pos.ne', one_mul]
      change smoothObj ψ ω xStep + (g xStep).toReal + hReal z - PStar ≤
        γ⁻¹ * ⟪st.1 - yNext, yNext - xStar⟫_ℝ + (Lf / 2) * ‖z - xStep‖ ^ 2 +
          ⟪smoothGrad dψ dω z - v, xStep - xStar⟫_ℝ
      dsimp only [PStar]; linarith only [hfg, hh_diff, hin_u, hin_y]
    rw [Prod.mk.eta] at hgap_exp
    have hly := stepExpect_lyapunov_dense law ψ ω dψ dω g h hψ_conv hω_conv hψ_smooth hω_smooth
      hg hh_reg hLf_pos hγ_pos zero_lt_one hc_pos.le (y := st.1) hyStar st.2 (hm_bound k tape)
    dsimp only at hly; rw [Prod.mk.eta] at hly
    have hsnoc_G (s : Fin n × Finset (Fin n)) : G k (Fin.snoc tape s) =
        smoothObj ψ ω (scaledProx 1 γ g
          ((2 : ℝ) • z - st.1 - γ • (dψ s.1 z - st.2 s.1 + (memAvg st.2 + dω z)))) +
          (g (scaledProx 1 γ g
            ((2 : ℝ) • z - st.1 - γ • (dψ s.1 z - st.2 s.1 + (memAvg st.2 + dω z))))).toReal +
          hReal z - PStar := by
      dsimp only [G, st, z]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hsnoc_W (s : Fin n × Finset (Fin n)) : W (k + 1) (Fin.snoc tape s) =
        lyapunovVal c (vrtosStep dψ dω g h γ st s).1 yStar
          (memLyapunovStep ψ ω z xStar s.2 (mSeq k tape)) +
          lam * ‖(vrtosStep dψ dω g h γ st s).1 - xStar‖ ^ 2 := by
      dsimp only [W, mSeq, st, z]; rw [vrtosIter_succ, memLyapunov_succ]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, reweightMatrix_univ law.n_pos, inv_one,
        ← vrtosIter_def]
    simp_rw [hsnoc_G, hsnoc_W]; rw [stepExpect_add, stepExpect_const_mul]
    have hbr_B : -2 * c * γ + q / (n : ℝ) = 0 := by
      dsimp only [c, γ]; field_simp [hn_pos.ne', hLf_ne]; ring
    rw [hbr_B, zero_mul, add_zero] at hly
    refine lyapunov_gap_combine hly hgap_exp hlam_pos.le ?_ ?_ ?_
    · dsimp only [lam, γ]; field_simp [hn_pos.ne', hLf_ne]; ring
    · change c * (γ ^ 2 * (1 + (1 : ℝ)) - γ / Lf) + _ = 0
      dsimp only [c, lam, γ]; field_simp [hn_pos.ne', hLf_ne]; ring
    · have hb : (2 * Lf * c * γ ^ 2 * (1 + (1 : ℝ)⁻¹) - q / (n : ℝ)) +
          lam * (4 * γ ^ 2 * (1 + (1 : ℝ)⁻¹) * Lf) = 0 := by
        dsimp only [c, lam, γ]; field_simp [hn_pos.ne', hLf_ne]; ring
      change ((2 * Lf * c * γ ^ 2 * (1 + (1 : ℝ)⁻¹) - q / (n : ℝ)) + _) * _ ≤ 0
      rw [hb, zero_mul]
  let gSeq (ωPath : Fin (t + 1) → Fin n × Finset (Fin n)) (k : ℕ) : ℝ :=
    smoothObj ψ ω (vrtosDenseX dψ dω g h γ init (t + 1) ωPath k) +
      (g (vrtosDenseX dψ dω g h γ init (t + 1) ωPath k)).toReal +
      hReal (vrtosDenseZ dψ dω g h γ init (t + 1) ωPath k) - PStar
  have hgSeq : ∀ (ωPath : Fin (t + 1) → Fin n × Finset (Fin n)) {k : ℕ} (hk : k < t + 1),
      gSeq ωPath k =
        G k (fun j : Fin (k + 1) ↦ ωPath ⟨j.1, j.2.trans_le (Nat.succ_le_of_lt hk)⟩) := by
    intro ωPath k hk; dsimp only [gSeq, G]
    rw [prefix_castSucc_eq ωPath hk, prefix_last_eq ωPath hk,
      vrtosDenseX_of_lt dψ dω g h γ init ωPath hk, vrtosDenseZ_apply,
      vrtosDenseY_of_le dψ dω g h γ init ωPath hk.le]
  have htel_scaled : pathExpect law.prob (t + 1)
      (fun ωPath ↦ ∑ k ∈ Finset.range (t + 1), gSeq ωPath k) ≤
      (4 * (n : ℝ) / q) * (W 0 Fin.elim0 - pathExpect law.prob (t + 1) (W (t + 1))) := by
    have hm := mul_le_mul_of_nonneg_left (pathExpect_telescope_le law W G hstep t gSeq hgSeq)
      (by positivity : 0 ≤ 4 * (n : ℝ) / q)
    rwa [show (4 * (n : ℝ) / q) * ((q / (4 * (n : ℝ))) * pathExpect law.prob (t + 1)
        (fun ωPath ↦ ∑ k ∈ Finset.range (t + 1), gSeq ωPath k)) =
      pathExpect law.prob (t + 1) (fun ωPath ↦ ∑ k ∈ Finset.range (t + 1), gSeq ωPath k) by
      field_simp [hq.ne', hn_pos.ne']] at hm
  have hjensen_pt (ωPath : Fin (t + 1) → Fin n × Finset (Fin n)) :
      (primalObj (smoothObj ψ ω) g h
          (ergodicAvg (vrtosDenseX dψ dω g h γ init (t + 1) ωPath) t)).toReal -
        (primalObj (smoothObj ψ ω) g h xStar).toReal ≤
      ((t : ℝ) + 1)⁻¹ * ((∑ k ∈ Finset.range (t + 1), gSeq ωPath k) +
        (βh : ℝ) * ‖(vrtosIter dψ dω g h γ init (t + 1) ωPath).1 - init.1‖) := by
    let xSeq := vrtosDenseX dψ dω g h γ init (t + 1) ωPath
    let zSeq := vrtosDenseZ dψ dω g h γ init (t + 1) ωPath
    let ySeq := vrtosDenseY dψ dω g h γ init (t + 1) ωPath
    obtain ⟨hx_seq, _, hxBar, _⟩ :=
      dense_ergodic_mem_domains dψ dω g h hγ_pos hg hh_reg init t ωPath
    rw [primalObj_eq_coe_of_ne_top hg hxBar, hP_xStar, EReal.toReal_coe, EReal.toReal_coe]
    have hcomp_j := (TauCeti.convexOn_compositeObj hf_conv hg.2.1 hg.1.ne_bot).map_sum_le
      (t := Finset.range (t + 1)) (w := fun _ ↦ ((t : ℝ) + 1)⁻¹) (p := xSeq)
      (fun _ _ ↦ by positivity) (ergodicAvg_weights_sum_one' t) hx_seq
    simp only [TauCeti.compositeObj_def, smul_eq_mul, ← Finset.mul_sum,
      ← Finset.smul_sum, ← ergodicAvg_def] at hcomp_j
    have hh_j := hh_conv.map_sum_le (t := Finset.range (t + 1)) (w := fun _ ↦ ((t : ℝ) + 1)⁻¹)
      (p := zSeq) (fun _ _ ↦ by positivity) (ergodicAvg_weights_sum_one' t) (fun _ _ ↦ mem_univ _)
    simp only [smul_eq_mul, ← Finset.mul_sum, ← Finset.smul_sum, ← ergodicAvg_def] at hh_j
    have hsum_xz : ∑ k ∈ Finset.range (t + 1), (xSeq k - zSeq k) =
        (vrtosIter dψ dω g h γ init (t + 1) ωPath).1 - init.1 := by
      have hcongr : ∑ k ∈ Finset.range (t + 1), (xSeq k - zSeq k) =
          ∑ k ∈ Finset.range (t + 1), (ySeq (k + 1) - ySeq k) :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hyk := vrtosDenseY_succ_of_lt dψ dω g h γ init ωPath (Finset.mem_range.1 hk)
          dsimp only [xSeq, zSeq, ySeq]; rw [hyk]; abel
      rw [hcongr, Finset.sum_range_sub ySeq (t + 1)]
      dsimp only [ySeq]; rw [vrtosDenseY_of_le dψ dω g h γ init ωPath le_rfl, vrtosDenseY_zero]
    have hlip_xz : hReal (ergodicAvg xSeq t) - hReal (ergodicAvg zSeq t) ≤
        ((t : ℝ) + 1)⁻¹ *
          ((βh : ℝ) * ‖(vrtosIter dψ dω g h γ init (t + 1) ωPath).1 - init.1‖) := by
      have hdist := hh_lip.dist_le_mul (ergodicAvg xSeq t) (ergodicAvg zSeq t)
      have hxz : dist (ergodicAvg xSeq t) (ergodicAvg zSeq t) =
          ((t : ℝ) + 1)⁻¹ * ‖(vrtosIter dψ dω g h γ init (t + 1) ωPath).1 - init.1‖ := by
        rw [dist_eq_norm, ergodicAvg_def, ergodicAvg_def, ← smul_sub, ← Finset.sum_sub_distrib,
          hsum_xz, norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [Real.dist_eq, hxz] at hdist
      have hcomm : (βh : ℝ) *
          (((t : ℝ) + 1)⁻¹ * ‖(vrtosIter dψ dω g h γ init (t + 1) ωPath).1 - init.1‖) =
          ((t : ℝ) + 1)⁻¹ *
            ((βh : ℝ) * ‖(vrtosIter dψ dω g h γ init (t + 1) ωPath).1 - init.1‖) := by ring
      linarith [le_abs_self (hReal (ergodicAvg xSeq t) - hReal (ergodicAvg zSeq t)), hdist, hcomm]
    have hPStar_sum : PStar = ((t : ℝ) + 1)⁻¹ * ∑ _k ∈ Finset.range (t + 1), PStar := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        ← mul_assoc, inv_mul_cancel₀ (by positivity : (t : ℝ) + 1 ≠ 0), one_mul]
    have hsum_split : ((t : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (t + 1), gSeq ωPath k =
        ((t : ℝ) + 1)⁻¹ *
            ∑ k ∈ Finset.range (t + 1), (smoothObj ψ ω (xSeq k) + (g (xSeq k)).toReal) +
          ((t : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (t + 1), hReal (zSeq k) - PStar := by
      rw [hPStar_sum]
      simp only [gSeq, xSeq, zSeq, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
    linarith only [hcomp_j, hh_j, hlip_xz, hsum_split]
  have hexp_j := pathExpect_mono law.prob_nonneg (t + 1) hjensen_pt
  rw [pathExpect_const_mul, pathExpect_add] at hexp_j
  have hcomb_exp : pathExpect law.prob (t + 1)
        (fun ωPath ↦ ∑ k ∈ Finset.range (t + 1), gSeq ωPath k) +
      pathExpect law.prob (t + 1) (fun ωPath ↦
        (βh : ℝ) * ‖(vrtosIter dψ dω g h γ init (t + 1) ωPath).1 - init.1‖) ≤
      pathExpect law.prob (t + 1) (fun ωPath ↦
        (4 * (n : ℝ) / q) * (W 0 Fin.elim0 - W (t + 1) ωPath) +
          (βh : ℝ) * ‖(vrtosIter dψ dω g h γ init (t + 1) ωPath).1 - init.1‖) := by
    rw [pathExpect_add]; refine add_le_add ?_ le_rfl
    rw [pathExpect_const_mul, pathExpect_sub, pathExpect_const law]; exact htel_scaled
  let u0 := γ⁻¹ • (init.1 - z0)
  have hu0_mem : u0 ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) h z0 := by
    simpa only [u0, z0, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply] using
      smul_toEuclideanLin_sub_scaledProx_mem_subdifferential Matrix.PosDef.one hγ_pos hh_reg.1
        hh_reg.2.1 hh_reg.2.2 init.1
  have hu0_norm : ‖u0‖ ≤ (βh : ℝ) := norm_le_of_mem_subdifferential_lipschitz hh_lip hu0_mem
  have hy0_xStar_sq : ‖init.1 - xStar‖ ^ 2 ≤ 2 * ‖z0 - xStar‖ ^ 2 + 2 * γ ^ 2 * (βh : ℝ) ^ 2 := by
    have hsplit_y0 : init.1 - xStar = (z0 - xStar) + γ • u0 := by
      dsimp only [u0]; rw [smul_smul, mul_inv_cancel₀ hγ_pos.ne', one_smul]; abel
    have hpara : ‖(z0 - xStar) + γ • u0‖ ^ 2 ≤ 2 * ‖z0 - xStar‖ ^ 2 + 2 * ‖γ • u0‖ ^ 2 := by
      linarith [norm_sub_sq_real (z0 - xStar) (γ • u0), norm_add_sq_real (z0 - xStar) (γ • u0),
        sq_nonneg ‖(z0 - xStar) - γ • u0‖]
    have hsmul_sq : ‖γ • u0‖ ^ 2 ≤ γ ^ 2 * (βh : ℝ) ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u0) hu0_norm 2) (sq_nonneg γ)
    rw [hsplit_y0]; linarith only [hpara, hsmul_sq]
  have hH0_nn : 0 ≤ lyapunovH m0 := lyapunovH_nonneg fun j ↦ by dsimp only [m0]; positivity
  have hpt_C0 (ωPath : Fin (t + 1) → Fin n × Finset (Fin n)) :
      (4 * (n : ℝ) / q) * (W 0 Fin.elim0 - W (t + 1) ωPath) +
        (βh : ℝ) * ‖(vrtosIter dψ dω g h γ init (t + 1) ωPath).1 - init.1‖ ≤
      (10 * (n : ℝ) / q) * ((6 * Lf * q / (20 * (n : ℝ))) * ‖z0 - xStar‖ ^ 2 +
        (3 * Lf * q / (2 * (n : ℝ))) * ‖init.1 - yStar‖ ^ 2 +
        (q / (15 * (n : ℝ) * Lf)) * (βh : ℝ) ^ 2 + lyapunovH m0) := by
    let y1 := (vrtosIter dψ dω g h γ init (t + 1) ωPath).1
    have hW0_eq : W 0 Fin.elim0 =
        c * ‖init.1 - yStar‖ ^ 2 + lyapunovH m0 + lam * ‖init.1 - xStar‖ ^ 2 := by
      dsimp only [W, mSeq, m0]; rw [vrtosIter_zero, memLyapunov_zero, lyapunovVal_def]
    have hW1_ge : c * ‖y1 - yStar‖ ^ 2 + lam * ‖y1 - xStar‖ ^ 2 ≤ W (t + 1) ωPath := by
      dsimp only [W, y1]; rw [lyapunovVal_def]; linarith [lyapunovH_nonneg (hm_nn (t + 1) ωPath)]
    have htri : ‖y1 - init.1‖ ≤ ‖y1 - yStar‖ + ‖init.1 - yStar‖ := by
      calc ‖y1 - init.1‖ = ‖(y1 - yStar) + (yStar - init.1)‖ := by congr 1; abel
        _ ≤ ‖y1 - yStar‖ + ‖yStar - init.1‖ := norm_add_le _ _
        _ = ‖y1 - yStar‖ + ‖init.1 - yStar‖ := by rw [norm_sub_rev yStar init.1]
    rw [hW0_eq]
    exact obj_C0_scalar_bound hq hn_pos hLf_pos' (NNReal.coe_nonneg βh) hH0_nn htri hy0_xStar_sq
      hW1_ge
  have hexp_C0 := (hcomb_exp.trans (pathExpect_mono law.prob_nonneg (t + 1) hpt_C0)).trans_eq
    (pathExpect_const law (t + 1) _)
  refine hexp_j.trans ((mul_le_mul_of_nonneg_left hexp_C0 (by positivity)).trans_eq ?_)
  field_simp [hq.ne', (by positivity : (t : ℝ) + 1 ≠ 0)]

/-- Repaired sublinear `O(1 / (t + 1))` expected primal objective convergence of Dense VR-TOS for
arbitrary step size `0 < γ ≤ 1 / (3 * (Lψ + Lω))` under `βh`-Lipschitz convex `hReal`, via
effective smoothness `Leff = 1 / (3 * γ)`. -/
theorem sublinear_convergence_obj {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q) (hq : 0 < q)
    (ψ : Fin n → EuclideanSpace ℝ ι → ℝ) (ω : EuclideanSpace ℝ ι → ℝ)
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ ι → EReal) (hReal : EuclideanSpace ℝ ι → ℝ)
    (hψ_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (ψ i)) (hω_conv : ConvexOn ℝ Set.univ ω)
    {Lψ Lω γ : ℝ} (hLf_pos : 0 < Lψ + Lω)
    (hψ_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i))
    (hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω) (hg : IsProperConvexLSC g)
    {βh : NNReal} (hh_conv : ConvexOn ℝ Set.univ hReal) (hh_lip : LipschitzWith βh hReal)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / (3 * (Lψ + Lω))) {yStar : EuclideanSpace ℝ ι}
    (hyStar : tosMap 1 γ (smoothGrad dψ dω) g (fun x ↦ (hReal x : EReal)) yStar = yStar)
    (init : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι)) :
    let Lf := Lψ + Lω; let Leff := 1 / (3 * γ)
    let h : EuclideanSpace ℝ ι → EReal := fun x ↦ (hReal x : EReal)
    let xStar := scaledProx 1 γ h yStar; let z0 := scaledProx 1 γ h init.1
    let m0 (j : Fin n) := (1 / (2 * Lf)) * ‖init.2 j - dψ j xStar‖ ^ 2
    ∀ t : ℕ,
      ((∀ ωPath,
        primalObj (smoothObj ψ ω) g h
            (ergodicAvg (vrtosDenseX dψ dω g h γ init (t + 1) ωPath) t) ≠ ⊤ ∧
          primalObj (smoothObj ψ ω) g h
            (ergodicAvg (vrtosDenseX dψ dω g h γ init (t + 1) ωPath) t) ≠ ⊥) ∧
        primalObj (smoothObj ψ ω) g h xStar ≠ ⊤ ∧
        primalObj (smoothObj ψ ω) g h xStar ≠ ⊥) ∧
      pathExpect law.prob (t + 1) (fun ωPath ↦
        (primalObj (smoothObj ψ ω) g h
            (ergodicAvg (vrtosDenseX dψ dω g h γ init (t + 1) ωPath) t)).toReal -
          (primalObj (smoothObj ψ ω) g h xStar).toReal) ≤
        (10 * (n : ℝ) / (q * ((t : ℝ) + 1))) *
          ((6 * Leff * q / (20 * (n : ℝ))) * ‖z0 - xStar‖ ^ 2 +
            (3 * Leff * q / (2 * (n : ℝ))) * ‖init.1 - yStar‖ ^ 2 +
            (q / (15 * (n : ℝ) * Leff)) * (βh : ℝ) ^ 2 +
            lyapunovH m0) := by
  intro Lf Leff h xStar z0 m0 t
  have hLf_pos' : 0 < Lf := hLf_pos
  have hLf_le_Leff : Lf ≤ Leff := (le_div_iff₀ (by positivity : 0 < 3 * γ)).2
    (by linarith [(le_div_iff₀ (by positivity : 0 < 3 * Lf)).1 hγ_le])
  let Lψ' := Lψ + (Leff - Lf)
  have hLψ'_eq : Lψ' + Lω = Leff := by dsimp only [Lψ', Lf]; ring
  have hLeff_pos : 0 < Lψ' + Lω := by rw [hLψ'_eq]; exact hLf_pos'.trans_le hLf_le_Leff
  have hγ_eq : 1 / (3 * (Lψ' + Lω)) = γ := by
    rw [hLψ'_eq]; dsimp only [Leff]; field_simp [hγ_pos.ne']
  have hres := sublinear_convergence_obj_at_step law hq ψ ω dψ dω g hReal hψ_conv hω_conv
    hLeff_pos (fun i ↦ hasLipschitzGrad_mono (by linarith : Lψ ≤ Lψ') (hψ_smooth i)) hω_smooth hg
    hh_conv hh_lip (by rwa [hγ_eq]) init t
  rw [hLψ'_eq, show 1 / (3 * Leff) = γ by dsimp only [Leff]; field_simp [hγ_pos.ne']] at hres
  exact ⟨hres.1, hres.2.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (lyapunovH_init_le_of_le dψ init xStar hLf_pos' hLf_le_Leff))
    (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) (by positivity)))⟩

end SublinearTheorems

end Papers.arxiv_1806_07294

end

end

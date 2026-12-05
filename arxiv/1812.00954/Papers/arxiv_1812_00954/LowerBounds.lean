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

public import Papers.arxiv_1812_00954.PauliCounting
public import Papers.arxiv_1812_00954.AliasComparator
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information-Theoretic Counting Lower Bounds

This module proves the unconditional Clifford+T and BCHK2018 counting lower bounds of Low,
Kliuchnikov, and Schaeffer (`arXiv:1812.00954`, `main.tex:352-398`):

## Main definitions

* `embedSysFirst`: embeds an `n`-qubit state `|ψ⟩` into `|ψ⟩ ⊗ |0^{q-n}⟩` on `q ≥ n` qubits.
* `splitFirstEquiv`: equivalence `(Fin n → Bool) × (Fin (q - n) → Bool) ≃ (Fin q → Bool)`.

## Main results

* `traceDistance_symm`: symmetry of `Cslib.Quantum.traceDistance`.
* `dataLookup_lower_bound`: any `q`-qubit Clifford+T family with `tCount ≤ Γ` implementing all
  `2^(b * 2^n)` Boolean functions satisfies `b * 2^n ≤ 2 * (q * Γ + 2 * q^2 + q)`
  (`main.tex:363-366`).
* `pureStatePrep_lower_bound`: real-hemisphere packing + `eq:unique_circuits` gives
  `(1 / (12 * ε)) ^ (2^n - 1) ≤ 4^(q * Γ + 2 * q^2 + q)` (`main.tex:369-372`).
* `bchk2018_statePrep_lower_bound`: BCHK2018 arbitrary-ancilla measurement lower bound
  `(1 / (8 * ε)) ^ (2^n - 1) ≤ 4 * 4^(Γ * (Γ + n))` (`main.tex:375-396`).
* `isometrySynth_lower_bound`: sequential Knill-1995 `K`-column isometry packing gives
  `(1 / (12 * ε)) ^ (∑ k : Fin K, (2^n - k - 1)) ≤ 4^(q * Γ + 2 * q^2 + q)` (`main.tex:373`).
-/

public section

namespace Papers.arxiv_1812_00954

open Cslib.Quantum Matrix Finset Real Complex
open scoped BigOperators

/-! ### System embedding and trace-distance symmetry helpers -/

/-- Embeds an `n`-qubit state `ψ` into `q ≥ n` qubits as `|ψ⟩ ⊗ |0^{q-n}⟩` on wires `0..n-1`. -/
noncomputable def embedSysFirst {n q : ℕ} (hn : n ≤ q) (ψ : Qubits n) : Qubits q :=
  WithLp.toLp 2 fun x : Fin q → Bool ↦
    if ∀ i : Fin (q - n), x ⟨n + i.1, by omega⟩ = false then
      ψ.ofLp (fun k : Fin n ↦ x ⟨k.1, by omega⟩)
    else 0

/-- Splits `Fin q → Bool` into the first `n` system bits and the remaining `q - n` ancilla bits. -/
def splitFirstEquiv {n q : ℕ} (hn : n ≤ q) :
    (Fin n → Bool) × (Fin (q - n) → Bool) ≃ (Fin q → Bool) where
  toFun p j := if h : j.1 < n then p.1 ⟨j.1, h⟩ else p.2 ⟨j.1 - n, by omega⟩
  invFun x := (fun k ↦ x ⟨k.1, by omega⟩, fun i ↦ x ⟨n + i.1, by omega⟩)
  left_inv p := by
    refine Prod.ext (funext fun k ↦ ?_) (funext fun i ↦ ?_)
    · simp [k.2]
    · simp only [show ¬(n + i.1 < n) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
  right_inv x := by
    funext j; by_cases h : j.1 < n
    · simp [h]
    · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)

private theorem norm_embedSysFirst {n q : ℕ} (hn : n ≤ q) (ψ : Qubits n) :
    ‖embedSysFirst hn ψ‖ = ‖ψ‖ := by
  have hsq : ‖embedSysFirst hn ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← Fintype.sum_equiv (splitFirstEquiv hn) _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single (fun _ : Fin (q - n) ↦ false)]
    · have hall : ∀ i : Fin (q - n),
          splitFirstEquiv hn (u, fun _ ↦ false) ⟨n + i.1, by omega⟩ = false := fun i ↦ by
        simp only [splitFirstEquiv, Equiv.coe_fn_mk, show ¬(n + i.1 < n) by omega, ↓reduceDIte]
      have hfst : (fun k : Fin n ↦
          splitFirstEquiv hn (u, fun _ ↦ false) ⟨k.1, by omega⟩) = u := by
        funext k; simp [splitFirstEquiv, k.2]
      simp [embedSysFirst, hall, hfst]
    · intro v _ hv
      have hnot : ¬∀ i : Fin (q - n), splitFirstEquiv hn (u, v) ⟨n + i.1, by omega⟩ = false := by
        intro hall; apply hv; funext i
        have hi := hall i
        simp only [splitFirstEquiv, Equiv.coe_fn_mk, show ¬(n + i.1 < n) by omega, ↓reduceDIte,
          Nat.add_sub_cancel_left] at hi
        exact hi
      simp [embedSysFirst, hnot]
    · intro h; exact (h (Finset.mem_univ _)).elim
  nlinarith [norm_nonneg (embedSysFirst hn ψ), norm_nonneg ψ]

private theorem embedSysFirst_sub {n q : ℕ} (hn : n ≤ q) (ψ₁ ψ₂ : Qubits n) :
    embedSysFirst hn (ψ₁ - ψ₂) = embedSysFirst hn ψ₁ - embedSysFirst hn ψ₂ := by
  ext x; simp only [embedSysFirst, WithLp.ofLp_sub, Pi.sub_apply]; split_ifs <;> ring

private theorem embedSysFirst_smul {n q : ℕ} (hn : n ≤ q) (c : ℂ) (ψ : Qubits n) :
    embedSysFirst hn (c • ψ) = c • embedSysFirst hn ψ := by
  ext x; simp only [embedSysFirst, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem traceDistance_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) :
    Cslib.Quantum.traceDistance ρ σ = Cslib.Quantum.traceDistance σ ρ := by
  have htn : ∀ A : Matrix ι ι ℂ, (-A).traceNorm ≤ A.traceNorm := fun A ↦ by
    obtain ⟨U, hU, htr, _⟩ := Matrix.traceNorm_eq_max_re_trace (-A)
    have hmU : -U ∈ Matrix.unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_neg,
        Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      exact Matrix.mem_unitaryGroup_iff'.mp hU
    have hle := Matrix.re_trace_conjTranspose_mul_le_traceNorm A (-U) hmU
    have heq : ((-U)ᴴ * A).trace = (Uᴴ * (-A)).trace := by
      rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg]
    rw [heq, htr] at hle
    exact hle
  have heq : (ρ - σ).traceNorm = (σ - ρ).traceNorm :=
    le_antisymm (by simpa [neg_sub] using htn (σ - ρ)) (by simpa [neg_sub] using htn (ρ - σ))
  simp only [Cslib.Quantum.traceDistance, heq]

/-- Expresses `(C.eval (ket x)).ofLp` as the matrix-vector product `C.matrix *ᵥ (ket x).ofLp`. -/
theorem eval_ket_ofLp {q : ℕ} (C : LayeredCircuit q) (x : Fin q → Bool) :
    (C.eval (ket x)).ofLp =
      (C.matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) *ᵥ (ket x).ofLp := by
  ext y
  rw [C.eval_ket_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
  · simp [ket_apply]
  · intro b _ hb; simp [ket_apply, hb]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- If two circuits have proportional matrices, their evaluations on any state are proportional. -/
theorem eval_eq_smul_of_matrix_eq {q : ℕ} {C₁ C₂ : LayeredCircuit q} {α : ℂ}
    (hmat : (C₁.matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) =
      α • (C₂.matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)) (ψ : Qubits q) :
    C₁.eval ψ = α • C₂.eval ψ := by
  have hket : ∀ x : Fin q → Bool, C₁.eval (ket x) = α • C₂.eval (ket x) := fun x ↦ by
    ext y
    rw [C₁.eval_ket_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      C₂.eval_ket_apply, hmat]
    rfl
  have hψ : ψ = ∑ x : Fin q → Bool, ψ.ofLp x • ket x := by
    ext y
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single y]
    · simp [ket_apply]
    · intro x _ hx; simp [ket_apply, Ne.symm hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  conv_lhs => rw [hψ]
  conv_rhs => rw [hψ]
  rw [map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, map_smul, hket x, smul_comm]

/-! ### Haar-measure volume packing engine -/

private theorem covering_card_ge_of_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure] {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (F : Finset E) (hcov : Metric.closedBall (0 : E) R ⊆ ⋃ x ∈ F, Metric.closedBall x r) :
    (R / r) ^ Module.finrank ℝ E ≤ (F.card : ℝ) := by
  have hpos : 0 < μ (Metric.closedBall (0 : E) 1) := Metric.measure_closedBall_pos μ 0 zero_lt_one
  have hfin : μ (Metric.closedBall (0 : E) 1) ≠ ⊤ :=
    (MeasureTheory.measure_closedBall_lt_top (μ := μ)).ne
  have hmeas : μ (Metric.closedBall (0 : E) R) ≤
      (F.card : ENNReal) * μ (Metric.closedBall (0 : E) r) := by
    calc μ (Metric.closedBall (0 : E) R)
        ≤ μ (⋃ x ∈ F, Metric.closedBall x r) := MeasureTheory.measure_mono hcov
      _ ≤ ∑ x ∈ F, μ (Metric.closedBall x r) := MeasureTheory.measure_biUnion_finset_le F _
      _ = ∑ _ ∈ F, μ (Metric.closedBall (0 : E) r) :=
          Finset.sum_congr rfl fun x _ ↦ MeasureTheory.Measure.addHaar_closedBall_center μ x r
      _ = (F.card : ENNReal) * μ (Metric.closedBall (0 : E) r) := by simp
  rw [MeasureTheory.Measure.addHaar_closedBall' μ 0 hR.le,
    MeasureTheory.Measure.addHaar_closedBall' μ 0 hr.le, ← mul_assoc] at hmeas
  have h1 : ENNReal.ofReal (R ^ Module.finrank ℝ E) ≤
      (F.card : ENNReal) * ENNReal.ofReal (r ^ Module.finrank ℝ E) :=
    (ENNReal.mul_le_mul_iff_left hpos.ne' hfin).mp hmeas
  have h2 : ENNReal.ofReal (R ^ Module.finrank ℝ E) ≤
      ENNReal.ofReal ((F.card : ℝ) * r ^ Module.finrank ℝ E) := by
    rwa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have h3 : R ^ Module.finrank ℝ E ≤ (F.card : ℝ) * r ^ Module.finrank ℝ E :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
  rw [div_pow, div_le_iff₀ (pow_pos hr _)]
  exact h3

private theorem exists_separated_finset_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    ∃ P : Finset E,
      (∀ x ∈ P, x ∈ Metric.closedBall (0 : E) R) ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ < dist x y) ∧
      (R / δ) ^ Module.finrank ℝ E ≤ (P.card : ℝ) := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : MeasureTheory.Measure E := MeasureTheory.Measure.addHaar
  have hpos : 0 < μ (Metric.closedBall (0 : E) 1) := Metric.measure_closedBall_pos μ 0 zero_lt_one
  have hfin : μ (Metric.closedBall (0 : E) 1) ≠ ⊤ :=
    (MeasureTheory.measure_closedBall_lt_top (μ := μ)).ne
  set M : ℕ := Nat.ceil (((R + δ / 4) / (δ / 4)) ^ Module.finrank ℝ E)
  have hbound : ∀ P : Finset E,
      (∀ x ∈ P, x ∈ Metric.closedBall (0 : E) R) →
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ < dist x y) → P.card ≤ M := by
    intro P hPR hPsep
    have hdisj : Set.PairwiseDisjoint (P : Set E) (fun x ↦ Metric.closedBall x (δ / 4)) := by
      intro x hx y hy hxy
      rw [Function.onFun, Set.disjoint_left]
      intro z hzx hzy
      have h1 : dist z x ≤ δ / 4 := Metric.mem_closedBall.mp hzx
      have h2 : dist z y ≤ δ / 4 := Metric.mem_closedBall.mp hzy
      have h3 : dist x y ≤ δ / 2 := by
        calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
          _ = dist z x + dist z y := by rw [dist_comm]
          _ ≤ δ / 4 + δ / 4 := add_le_add h1 h2
          _ = δ / 2 := by ring
      linarith [hPsep x hx y hy hxy]
    have hsub : (⋃ x ∈ P, Metric.closedBall x (δ / 4)) ⊆ Metric.closedBall (0 : E) (R + δ / 4) := by
      intro z hz
      simp only [Set.mem_iUnion, Metric.mem_closedBall] at hz ⊢
      obtain ⟨x, hx, hzx⟩ := hz
      have hxR : dist x 0 ≤ R := Metric.mem_closedBall.mp (hPR x hx)
      calc dist z 0 ≤ dist z x + dist x 0 := dist_triangle z x 0
        _ ≤ δ / 4 + R := add_le_add hzx hxR
        _ = R + δ / 4 := add_comm _ _
    have hmeas : (P.card : ENNReal) * μ (Metric.closedBall (0 : E) (δ / 4)) ≤
        μ (Metric.closedBall (0 : E) (R + δ / 4)) := by
      calc (P.card : ENNReal) * μ (Metric.closedBall (0 : E) (δ / 4))
          = ∑ _ ∈ P, μ (Metric.closedBall (0 : E) (δ / 4)) := by simp
        _ = ∑ x ∈ P, μ (Metric.closedBall x (δ / 4)) :=
            Finset.sum_congr rfl fun x _ ↦
              (MeasureTheory.Measure.addHaar_closedBall_center μ x (δ / 4)).symm
        _ = μ (⋃ x ∈ P, Metric.closedBall x (δ / 4)) :=
            (MeasureTheory.measure_biUnion_finset hdisj
              (fun _ _ ↦ measurableSet_closedBall)).symm
        _ ≤ μ (Metric.closedBall (0 : E) (R + δ / 4)) := MeasureTheory.measure_mono hsub
    rw [MeasureTheory.Measure.addHaar_closedBall' μ 0 (by linarith : 0 ≤ δ / 4),
      MeasureTheory.Measure.addHaar_closedBall' μ 0 (by linarith : 0 ≤ R + δ / 4),
      ← mul_assoc] at hmeas
    have h1 : (P.card : ENNReal) * ENNReal.ofReal ((δ / 4) ^ Module.finrank ℝ E) ≤
        ENNReal.ofReal ((R + δ / 4) ^ Module.finrank ℝ E) :=
      (ENNReal.mul_le_mul_iff_left hpos.ne' hfin).mp hmeas
    have h2 : ENNReal.ofReal ((P.card : ℝ) * (δ / 4) ^ Module.finrank ℝ E) ≤
        ENNReal.ofReal ((R + δ / 4) ^ Module.finrank ℝ E) := by
      rwa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have h3 : (P.card : ℝ) * (δ / 4) ^ Module.finrank ℝ E ≤
        (R + δ / 4) ^ Module.finrank ℝ E :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
    have h4 : (P.card : ℝ) ≤ ((R + δ / 4) / (δ / 4)) ^ Module.finrank ℝ E := by
      rw [div_pow, le_div_iff₀ (pow_pos (by linarith) _)]; exact h3
    exact_mod_cast le_trans h4 (Nat.le_ceil _)
  let valid : ℕ → Prop := fun k ↦
    ∃ P : Finset E, (∀ x ∈ P, x ∈ Metric.closedBall (0 : E) R) ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ < dist x y) ∧ P.card = k
  have hne : (Finset.range (M + 1)).filter (fun k ↦ valid k) |>.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos M), ∅, by simp⟩⟩
  set kMax := ((Finset.range (M + 1)).filter (fun k ↦ valid k)).max' hne
  have hkMem := Finset.max'_mem _ hne
  obtain ⟨P, hPR, hPsep, hPcard⟩ := (Finset.mem_filter.mp hkMem).2
  refine ⟨P, hPR, hPsep, covering_card_ge_of_closedBall μ hR hδ P ?_⟩
  intro y hy
  simp only [Set.mem_iUnion, Metric.mem_closedBall]
  by_contra hncov
  push Not at hncov
  have hy_not : y ∉ P := fun hm ↦ by
    have := hncov y hm; rw [dist_self] at this; linarith
  have hQ_sub : ∀ x ∈ insert y P, x ∈ Metric.closedBall (0 : E) R := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxP
    · exact hy
    · exact hPR x hxP
  have hQ_sep : ∀ x₁ ∈ insert y P, ∀ x₂ ∈ insert y P, x₁ ≠ x₂ → δ < dist x₁ x₂ := by
    intro x₁ h1 x₂ h2 hne12
    rcases Finset.mem_insert.mp h1 with rfl | h1P <;> rcases Finset.mem_insert.mp h2 with rfl | h2P
    · exact absurd rfl hne12
    · exact hncov x₂ h2P
    · rw [dist_comm]; exact hncov x₁ h1P
    · exact hPsep x₁ h1P x₂ h2P hne12
  have hQ_card : (insert y P).card = kMax + 1 := by rw [Finset.card_insert_of_notMem hy_not, hPcard]
  have hQ_le : kMax + 1 ≤ M := hQ_card ▸ hbound (insert y P) hQ_sub hQ_sep
  have hQ_mem : kMax + 1 ∈ (Finset.range (M + 1)).filter (fun k ↦ valid k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), insert y P, hQ_sub, hQ_sep, hQ_card⟩
  have hle_max := Finset.le_max' _ _ hQ_mem
  omega

/-! ### 1. Data-lookup lower bound (`main.tex:363-366`) -/

/-- **Data-lookup oracle lower bound (`main.tex:363-366`)**: if every Boolean function
`f : (Fin n → Bool) → (Fin b → Bool)` is implemented (even up to global phase, using `q - n - b`
arbitrary clean or dirty ancillas) by a `q`-qubit Clifford+T circuit of T-count `≤ Γ`, then
`b * 2^n ≤ 2 * (q * Γ + 2 * q^2 + q)`, i.e. `q Γ = Ω(b N - q²)`. -/
theorem dataLookup_lower_bound {n b q Γ : ℕ} (hq : n + b ≤ q)
    (himpl : ∀ f : (Fin n → Bool) → (Fin b → Bool),
      ∃ C : LayeredCircuit q, C.tCount ≤ Γ ∧
        ∀ x : Fin n → Bool, ∃ ph : ℂ, ‖ph‖ = 1 ∧
          C.eval (ket (fun w : Fin q ↦ if h : w.1 < n then x ⟨w.1, h⟩ else false)) =
            ph • ket (fun w : Fin q ↦
              if h1 : w.1 < n then x ⟨w.1, h1⟩
              else if h2 : w.1 < n + b then f x ⟨w.1 - n, by omega⟩
              else false)) :
    b * 2 ^ n ≤ 2 * (q * Γ + 2 * q ^ 2 + q) := by
  classical
  let pick (f : (Fin n → Bool) → (Fin b → Bool)) : LayeredCircuit q := (himpl f).choose
  have hpickT : ∀ f, (pick f).tCount ≤ Γ := fun f ↦ (himpl f).choose_spec.1
  have hpickE : ∀ f x, ∃ ph : ℂ, ‖ph‖ = 1 ∧
      (pick f).eval (ket (fun w : Fin q ↦ if h : w.1 < n then x ⟨w.1, h⟩ else false)) =
        ph • ket (fun w : Fin q ↦
          if h1 : w.1 < n then x ⟨w.1, h1⟩
          else if h2 : w.1 < n + b then f x ⟨w.1 - n, by omega⟩
          else false) := fun f ↦ (himpl f).choose_spec.2
  have hdist_f : ∀ f₁ f₂, f₁ ≠ f₂ → ∀ α : ℂ, ‖α‖ = 1 →
      ((pick f₁).matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) ≠
        α • ((pick f₂).matrix : Matrix _ _ ℂ) := by
    intro f₁ f₂ hne α hα hmat
    apply hne; funext x i
    obtain ⟨ph₁, hph₁, he₁⟩ := hpickE f₁ x
    obtain ⟨ph₂, hph₂, he₂⟩ := hpickE f₂ x
    set inp : Fin q → Bool := fun w ↦ if h : w.1 < n then x ⟨w.1, h⟩ else false
    set out₁ : Fin q → Bool := fun w ↦
      if h1 : w.1 < n then x ⟨w.1, h1⟩
      else if h2 : w.1 < n + b then f₁ x ⟨w.1 - n, by omega⟩
      else false
    set out₂ : Fin q → Bool := fun w ↦
      if h1 : w.1 < n then x ⟨w.1, h1⟩
      else if h2 : w.1 < n + b then f₂ x ⟨w.1 - n, by omega⟩
      else false
    have heval : (pick f₁).eval (ket inp) = α • (pick f₂).eval (ket inp) :=
      eval_eq_smul_of_matrix_eq hmat (ket inp)
    rw [he₁, he₂, smul_smul] at heval
    have hval := congrArg (fun v : Qubits q ↦ v.ofLp out₁) heval
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, ↓reduceIte,
      mul_one] at hval
    have hout : out₁ = out₂ := by
      by_contra hne_out
      simp only [hne_out, ↓reduceIte, mul_zero] at hval
      rw [hval, norm_zero] at hph₁; norm_num at hph₁
    have hwi := congrFun hout ⟨n + i.1, by omega⟩
    simp only [out₁, out₂, show ¬(n + i.1 < n) by omega, show n + i.1 < n + b by omega,
      ↓reduceDIte, Nat.add_sub_cancel_left] at hwi
    exact hwi
  have hinj : Function.Injective pick := fun f₁ f₂ h ↦ by
    by_contra hne; exact hdist_f f₁ f₂ hne 1 (by norm_num) (by rw [h, one_smul])
  let S : Finset (LayeredCircuit q) := Finset.univ.image pick
  have hS_card : S.card = 2 ^ (b * 2 ^ n) := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul]
  have hbound := unique_cliffordT_circuits_card_le S
    (fun c hc ↦ by obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hc; exact hpickT f)
    (fun c₁ hc₁ c₂ hc₂ hne α hα ↦ by
      obtain ⟨f₁, _, rfl⟩ := Finset.mem_image.mp hc₁
      obtain ⟨f₂, _, rfl⟩ := Finset.mem_image.mp hc₂
      exact hdist_f f₁ f₂ (fun h ↦ hne (h ▸ rfl)) α hα)
  rw [hS_card, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul] at hbound
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hbound

/-! ### 2. Northern-hemisphere embedding, Helstrom separation, and pure state lower bounds -/

private noncomputable def hemiEmbed {n : ℕ} (y : EuclideanSpace ℝ (Fin (2 ^ n - 1))) : Qubits n :=
  WithLp.toLp 2 fun x : Fin n → Bool ↦
    if h : bitsToNat x < 2 ^ n - 1 then ((y.ofLp ⟨bitsToNat x, h⟩ : ℝ) : ℂ)
    else ((Real.sqrt (1 - ‖y‖ ^ 2) : ℝ) : ℂ)

private theorem hemiEmbed_norm {n : ℕ} {y : EuclideanSpace ℝ (Fin (2 ^ n - 1))}
    (hy : ‖y‖ ≤ 1 / 2) : ‖hemiEmbed y‖ = 1 := by
  have hN : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  have hsq : ‖hemiEmbed y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hbij : ∑ x : Fin n → Bool, ‖(hemiEmbed y).ofLp x‖ ^ 2 =
        ∑ k : Fin (2 ^ n),
          if h : k.1 < 2 ^ n - 1 then |y.ofLp ⟨k.1, h⟩| ^ 2 else 1 - ‖y‖ ^ 2 := by
      refine Finset.sum_bij (fun x _ ↦ ⟨bitsToNat x, bitsToNat_lt x⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun x₁ _ x₂ _ h ↦ by
          have hv : bitsToNat x₁ = bitsToNat x₂ := congrArg Fin.val h
          rw [← spNatToBits_bitsToNat x₁, ← spNatToBits_bitsToNat x₂, hv])
        (fun k _ ↦ ⟨spNatToBits n k.1, Finset.mem_univ _, Fin.ext (bitsToNat_spNatToBits k.2)⟩)
        (fun x _ ↦ by
          simp only [hemiEmbed]
          split_ifs with h
          · rw [Complex.norm_real, Real.norm_eq_abs]
          · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
              Real.sq_sqrt (by nlinarith [norm_nonneg y])])
    rw [hbij]
    set lastK : Fin (2 ^ n) := ⟨2 ^ n - 1, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastK)]
    have hlast : (if h : lastK.1 < 2 ^ n - 1 then |y.ofLp ⟨lastK.1, h⟩| ^ 2 else 1 - ‖y‖ ^ 2) =
        1 - ‖y‖ ^ 2 := by simp [lastK]
    have hrest : ∑ k ∈ Finset.univ.erase lastK,
        (if h : k.1 < 2 ^ n - 1 then |y.ofLp ⟨k.1, h⟩| ^ 2 else 1 - ‖y‖ ^ 2) = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_bij (fun k hk ↦ ⟨k.1, by
          have hne : k ≠ lastK := (Finset.mem_erase.mp hk).1
          have hlt := k.2
          have hval : k.1 ≠ 2 ^ n - 1 := fun h ↦ hne (Fin.ext h)
          omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin (2 ^ n - 1) → ℕ) h))
        (fun i _ ↦ ⟨⟨i.1, by omega⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ by
            have := congrArg Fin.val h; dsimp only [lastK] at this; omega,
            Finset.mem_univ _⟩, Fin.ext rfl⟩)
        (fun k hk ↦ by
          have hlt : k.1 < 2 ^ n - 1 := by
            have hne : k ≠ lastK := (Finset.mem_erase.mp hk).1
            have hval : k.1 ≠ 2 ^ n - 1 := fun h ↦ hne (Fin.ext h)
            have := k.2; omega
          simp [hlt, Real.norm_eq_abs])
    rw [hlast, hrest]; ring
  nlinarith [norm_nonneg (hemiEmbed y)]

private theorem hemiEmbed_phase_sep {n : ℕ} {y z : EuclideanSpace ℝ (Fin (2 ^ n - 1))}
    (hy : ‖y‖ ≤ 1 / 2) (hz : ‖z‖ ≤ 1 / 2) (ph : ℂ) :
    ‖y - z‖ ≤ 3 * ‖hemiEmbed y - ph • hemiEmbed z‖ := by
  have hN : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  set a : ℝ := Real.sqrt (1 - ‖y‖ ^ 2)
  set b : ℝ := Real.sqrt (1 - ‖z‖ ^ 2)
  set d : ℝ := ‖hemiEmbed y - ph • hemiEmbed z‖
  have ha_ge : (3 / 4 : ℝ) ≤ a := by
    have h1 : (3 / 4 : ℝ) ^ 2 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    calc (3 / 4 : ℝ) = Real.sqrt ((3 / 4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 - ‖y‖ ^ 2) := Real.sqrt_le_sqrt h1
  have hb_ge : (3 / 4 : ℝ) ≤ b := by
    have h1 : (3 / 4 : ℝ) ^ 2 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    calc (3 / 4 : ℝ) = Real.sqrt ((3 / 4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 - ‖z‖ ^ 2) := Real.sqrt_le_sqrt h1
  have hab_diff : |a - b| ≤ (2 / 3 : ℝ) * ‖y - z‖ := by
    have hsq : |a - b| * (a + b) = |‖z‖ - ‖y‖| * (‖z‖ + ‖y‖) := by
      rw [← abs_of_nonneg (by linarith : 0 ≤ a + b), ← abs_mul,
        ← abs_of_nonneg (by positivity : 0 ≤ ‖z‖ + ‖y‖), ← abs_mul]
      have h1 : (a - b) * (a + b) = ‖z‖ ^ 2 - ‖y‖ ^ 2 := by
        have ha2 : a ^ 2 = 1 - ‖y‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg y])
        have hb2 : b ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg z])
        nlinarith
      have h2 : (‖z‖ - ‖y‖) * (‖z‖ + ‖y‖) = ‖z‖ ^ 2 - ‖y‖ ^ 2 := by ring
      rw [h1, h2]
    have htri : |‖z‖ - ‖y‖| ≤ ‖y - z‖ := by
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le y z
    have hmul : |a - b| * (3 / 2 : ℝ) ≤ ‖y - z‖ * 1 := by
      calc |a - b| * (3 / 2 : ℝ) ≤ |a - b| * (a + b) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = |‖z‖ - ‖y‖| * (‖z‖ + ‖y‖) := hsq
        _ ≤ ‖y - z‖ * 1 := mul_le_mul htri (by linarith) (by positivity) (norm_nonneg _)
    linarith
  have hlast_le : ‖(a : ℂ) - ph * (b : ℂ)‖ ≤ d := by
    set xLast : Fin n → Bool := spNatToBits n (2 ^ n - 1)
    have hxLast : bitsToNat xLast = 2 ^ n - 1 := bitsToNat_spNatToBits (by omega)
    have hcomp : ‖(hemiEmbed y - ph • hemiEmbed z).ofLp xLast‖ ≤ d :=
      PiLp.norm_apply_le (hemiEmbed y - ph • hemiEmbed z) xLast
    simpa only [hemiEmbed, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, hxLast, lt_self_iff_false, ↓reduceDIte] using hcomp
  have hph_diff : ‖(1 : ℂ) - ph‖ ≤ (4 / 3 : ℝ) * d + (8 / 9 : ℝ) * ‖y - z‖ := by
    have h1 : ‖((1 : ℂ) - ph) * (b : ℂ)‖ ≤ ‖(a : ℂ) - ph * (b : ℂ)‖ + ‖(a : ℂ) - (b : ℂ)‖ := by
      have heq : ((1 : ℂ) - ph) * (b : ℂ) =
          ((a : ℂ) - ph * (b : ℂ)) - ((a : ℂ) - (b : ℂ)) := by ring
      rw [heq]; exact norm_sub_le _ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ b),
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 : ‖(1 : ℂ) - ph‖ * (3 / 4 : ℝ) ≤ ‖(1 : ℂ) - ph‖ * b :=
      mul_le_mul_of_nonneg_left hb_ge (norm_nonneg _)
    linarith
  -- Complex coordinate comparison on the first `2^n - 1` coordinates.
  let liftC (v : EuclideanSpace ℝ (Fin (2 ^ n - 1))) : EuclideanSpace ℂ (Fin (2 ^ n - 1)) :=
    WithLp.toLp 2 fun i ↦ (v.ofLp i : ℂ)
  have hnorm_lift : ∀ v, ‖liftC v‖ = ‖v‖ := fun v ↦ by
    have hsq : ‖liftC v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [liftC]
    nlinarith [norm_nonneg (liftC v), norm_nonneg v]
  have hlift_sub : ‖liftC y - ph • liftC z‖ ≤ d := by
    have hsq : ‖liftC y - ph • liftC z‖ ^ 2 ≤ d ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin (2 ^ n - 1), ‖(liftC y - ph • liftC z).ofLp i‖ ^ 2
          = ∑ i : Fin (2 ^ n - 1),
              ‖(hemiEmbed y - ph • hemiEmbed z).ofLp (spNatToBits n i.1)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hbi : bitsToNat (spNatToBits n i.1) = i.1 :=
              bitsToNat_spNatToBits (by have := i.2; omega)
            simp [liftC, hemiEmbed, hbi, i.2]
        _ = ∑ x ∈ Finset.univ.image (fun i : Fin (2 ^ n - 1) ↦ spNatToBits n i.1),
              ‖(hemiEmbed y - ph • hemiEmbed z).ofLp x‖ ^ 2 := by
            rw [Finset.sum_image]
            intro i₁ _ i₂ _ h
            dsimp only at h
            have h1 := bitsToNat_spNatToBits (b := n) (k := i₁.1) (by have := i₁.2; omega)
            have h2 := bitsToNat_spNatToBits (b := n) (k := i₂.1) (by have := i₂.2; omega)
            exact Fin.ext (by rw [← h1, ← h2, h])
        _ ≤ ∑ x : Fin n → Bool, ‖(hemiEmbed y - ph • hemiEmbed z).ofLp x‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    nlinarith [norm_nonneg (liftC y - ph • liftC z), norm_nonneg (hemiEmbed y - ph • hemiEmbed z)]
  have hyz_le : ‖y - z‖ ≤ d + ‖(1 : ℂ) - ph‖ * (1 / 2) := by
    have heq : liftC (y - z) = (liftC y - ph • liftC z) - ((1 : ℂ) - ph) • liftC z := by
      ext i; simp only [liftC, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Complex.ofReal_sub]; ring
    calc ‖y - z‖ = ‖liftC (y - z)‖ := (hnorm_lift (y - z)).symm
      _ = ‖(liftC y - ph • liftC z) - ((1 : ℂ) - ph) • liftC z‖ := by rw [heq]
      _ ≤ ‖liftC y - ph • liftC z‖ + ‖((1 : ℂ) - ph) • liftC z‖ := norm_sub_le _ _
      _ = ‖liftC y - ph • liftC z‖ + ‖(1 : ℂ) - ph‖ * ‖z‖ := by rw [norm_smul, hnorm_lift]
      _ ≤ d + ‖(1 : ℂ) - ph‖ * (1 / 2) :=
          add_le_add hlift_sub (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  linarith

private theorem traceDistance_pureState_real_ge {n : ℕ} (u v : Qubits n)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hru : ∀ x, (u.ofLp x).im = 0) (hrv : ∀ x, (v.ofLp x).im = 0) :
    (1 / 2 : ℝ) * ‖u + v‖ * ‖u - v‖ ≤
      Cslib.Quantum.traceDistance (Cslib.Quantum.pureState u) (Cslib.Quantum.pureState v) := by
  by_cases hs0 : u + v = 0
  · rw [hs0, norm_zero, mul_zero, zero_mul]
    rw [Cslib.Quantum.traceDistance]
    have htr := Matrix.re_trace_conjTranspose_mul_le_traceNorm
      (Cslib.Quantum.pureState u - Cslib.Quantum.pureState v) 1 (one_mem _)
    have hneg := Matrix.re_trace_conjTranspose_mul_le_traceNorm
      (Cslib.Quantum.pureState u - Cslib.Quantum.pureState v) (-1) (by
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_neg,
          Matrix.conjTranspose_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.one_mul])
    simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_one, Matrix.neg_mul, Matrix.one_mul,
      Matrix.trace_neg, Complex.neg_re] at htr hneg
    linarith
  by_cases hd0 : u - v = 0
  · rw [hd0, norm_zero, mul_zero]
    have huv : u = v := sub_eq_zero.mp hd0
    subst huv; rw [Cslib.Quantum.traceDistance_self]
  set s := u + v
  set d := u - v
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
  have hreal_in : inner ℂ u v = inner ℂ v u := by
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hu_eq : u.ofLp x = ((u.ofLp x).re : ℂ) := Complex.ext rfl (by simp [hru x])
    have hv_eq : v.ofLp x = ((v.ofLp x).re : ℂ) := Complex.ext rfl (by simp [hrv x])
    rw [hu_eq, hv_eq, Complex.conj_ofReal, Complex.conj_ofReal, mul_comm]
  have hsd_orth : inner ℂ s d = 0 := by
    simp only [s, d, inner_add_left, inner_sub_right, inner_self_eq_norm_sq_to_K, hu, hv, hreal_in]
    ring
  set e₁ : Qubits n := ((‖s‖ : ℝ)⁻¹ : ℂ) • s
  set e₂ : Qubits n := ((‖d‖ : ℝ)⁻¹ : ℂ) • d
  have he1_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos,
      inv_mul_cancel₀ hs_pos.ne']
  have he2_norm : ‖e₂‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd_pos,
      inv_mul_cancel₀ hd_pos.ne']
  have he12_orth : inner ℂ e₁ e₂ = 0 := by
    simp only [e₁, e₂, inner_smul_left, inner_smul_right, hsd_orth, mul_zero]
  set w : Qubits n := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (e₁ - e₂)
  have hw_norm_sq : ∑ x : Fin n → Bool, star (w.ofLp x) * w.ofLp x = 1 := by
    have h1 : ∑ x : Fin n → Bool, star (w.ofLp x) * w.ofLp x = inner ℂ w w := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, mul_comm]
    rw [h1, inner_self_eq_norm_sq_to_K]
    have hwn : ‖w‖ ^ 2 = 1 := by
      rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hsub_sq : ‖e₁ - e₂‖ ^ 2 = 2 := by
        rw [norm_sub_sq (𝕜 := ℂ), he1_norm, he2_norm, he12_orth, map_zero]
        norm_num
      rw [hsub_sq]; norm_num
    change ((‖w‖ : ℝ) : ℂ) ^ 2 = 1
    rw [← Complex.ofReal_pow, hwn]; norm_num
  let V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    Matrix.of fun x y ↦ (if x = y then 1 else 0) - 2 * w.ofLp x * star (w.ofLp y)
  have hVH : Vᴴ = V := by
    ext x y
    simp only [V, Matrix.conjTranspose_apply, Matrix.of_apply, star_sub, star_mul, star_star]
    have h2 : star (2 : ℂ) = 2 := by norm_num
    rw [h2]
    by_cases hxy : x = y
    · subst hxy; simp; ring
    · simp [hxy, Ne.symm hxy]; ring
  have hVU : V ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hVH]
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hexp : ∀ k, V x k * V k y =
        (if x = k then (if k = y then (1 : ℂ) else 0) else 0) -
        (if x = k then 2 * w.ofLp k * star (w.ofLp y) else 0) -
        (if k = y then 2 * w.ofLp x * star (w.ofLp k) else 0) +
        4 * w.ofLp x * star (w.ofLp y) * (star (w.ofLp k) * w.ofLp k) := fun k ↦ by
      simp only [V, Matrix.of_apply]; split_ifs <;> ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, hw_norm_sq]
    ring
  have htr_pure : ∀ ψ : Qubits n,
      (Vᴴ * Cslib.Quantum.pureState ψ).trace =
        inner ℂ ψ ψ - 2 * (inner ℂ w ψ * inner ℂ ψ w) := fun ψ ↦ by
    rw [hVH]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, V, Matrix.of_apply,
      Cslib.Quantum.pureState_apply, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hdiag : ∑ x : Fin n → Bool, ψ.ofLp x * star (ψ.ofLp x) = inner ℂ ψ ψ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def]
    rw [hdiag]
    congr 1
    have h1 : inner ℂ w ψ = ∑ y, ψ.ofLp y * star (w.ofLp y) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def]
    have h2 : inner ℂ ψ w = ∑ x, w.ofLp x * star (ψ.ofLp x) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def]
    rw [h1, h2, Finset.mul_sum (s := Finset.univ) (f := fun x ↦ w.ofLp x * star (ψ.ofLp x)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  have htr_diff : (Vᴴ * (Cslib.Quantum.pureState u - Cslib.Quantum.pureState v)).trace.re =
      ‖s‖ * ‖d‖ := by
    rw [Matrix.mul_sub, Matrix.trace_sub, htr_pure u, htr_pure v]
    have hu1 : inner ℂ u u = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; norm_num
    have hv1 : inner ℂ v v = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; norm_num
    have hsC : (‖s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hdC : (‖d‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
    have hu_dec : u = ((‖s‖ / 2 : ℝ) : ℂ) • e₁ + ((‖d‖ / 2 : ℝ) : ℂ) • e₂ := by
      simp only [e₁, e₂, smul_smul]
      have h1 : ((‖s‖ / 2 : ℝ) : ℂ) * ((‖s‖ : ℝ) : ℂ)⁻¹ = 1 / 2 := by push_cast; field_simp [hsC]
      have h2 : ((‖d‖ / 2 : ℝ) : ℂ) * ((‖d‖ : ℝ) : ℂ)⁻¹ = 1 / 2 := by push_cast; field_simp [hdC]
      rw [h1, h2]
      ext x; simp only [s, d, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hv_dec : v = ((‖s‖ / 2 : ℝ) : ℂ) • e₁ - ((‖d‖ / 2 : ℝ) : ℂ) • e₂ := by
      simp only [e₁, e₂, smul_smul]
      have h1 : ((‖s‖ / 2 : ℝ) : ℂ) * ((‖s‖ : ℝ) : ℂ)⁻¹ = 1 / 2 := by push_cast; field_simp [hsC]
      have h2 : ((‖d‖ / 2 : ℝ) : ℂ) * ((‖d‖ : ℝ) : ℂ)⁻¹ = 1 / 2 := by push_cast; field_simp [hdC]
      rw [h1, h2]
      ext x; simp only [s, d, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hwe1 : inner ℂ w e₁ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      simp only [w, inner_smul_left, inner_sub_left, inner_self_eq_norm_sq_to_K, he1_norm,
        show inner ℂ e₂ e₁ = 0 by rw [← inner_conj_symm, he12_orth, map_zero],
        Complex.conj_ofReal]
      norm_num
    have hwe2 : inner ℂ w e₂ = -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      simp only [w, inner_smul_left, inner_sub_left, inner_self_eq_norm_sq_to_K, he2_norm,
        he12_orth, Complex.conj_ofReal]
      norm_num
    have hwu : inner ℂ w u = (((Real.sqrt 2)⁻¹ * (‖s‖ / 2 - ‖d‖ / 2) : ℝ) : ℂ) := by
      rw [hu_dec, inner_add_right, inner_smul_right (y := e₁), inner_smul_right (y := e₂),
        hwe1, hwe2]
      push_cast; ring
    have hwv : inner ℂ w v = (((Real.sqrt 2)⁻¹ * (‖s‖ / 2 + ‖d‖ / 2) : ℝ) : ℂ) := by
      rw [hv_dec, inner_sub_right, inner_smul_right (y := e₁), inner_smul_right (y := e₂),
        hwe1, hwe2]
      push_cast; ring
    have huw : inner ℂ u w = inner ℂ w u := by
      rw [← inner_conj_symm, hwu, Complex.conj_ofReal]
    have hvw : inner ℂ v w = inner ℂ w v := by
      rw [← inner_conj_symm, hwv, Complex.conj_ofReal]
    rw [hu1, hv1, huw, hvw, hwu, hwv]
    have hsq2 : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have halg : (1 : ℂ) - 2 * ((((Real.sqrt 2)⁻¹ * (‖s‖ / 2 - ‖d‖ / 2) : ℝ) : ℂ) *
        (((Real.sqrt 2)⁻¹ * (‖s‖ / 2 - ‖d‖ / 2) : ℝ) : ℂ)) -
        ((1 : ℂ) - 2 * ((((Real.sqrt 2)⁻¹ * (‖s‖ / 2 + ‖d‖ / 2) : ℝ) : ℂ) *
        (((Real.sqrt 2)⁻¹ * (‖s‖ / 2 + ‖d‖ / 2) : ℝ) : ℂ))) =
        (((‖s‖ * ‖d‖ : ℝ) : ℂ)) := by
      norm_cast; nlinarith [hsq2]
    rw [halg, Complex.ofReal_re]
  have hle := Matrix.re_trace_conjTranspose_mul_le_traceNorm
    (Cslib.Quantum.pureState u - Cslib.Quantum.pureState v) V hVU
  rw [htr_diff] at hle
  rw [Cslib.Quantum.traceDistance]
  linarith

private theorem hemiEmbed_traceDistance_ge {n : ℕ}
    {y z : EuclideanSpace ℝ (Fin (2 ^ n - 1))} (hy : ‖y‖ ≤ 1 / 2) (hz : ‖z‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) * ‖y - z‖ ≤
      Cslib.Quantum.traceDistance (Cslib.Quantum.pureState (hemiEmbed y))
        (Cslib.Quantum.pureState (hemiEmbed z)) := by
  have hN : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  have hge := traceDistance_pureState_real_ge (hemiEmbed y) (hemiEmbed z)
    (hemiEmbed_norm hy) (hemiEmbed_norm hz)
    (fun x ↦ by simp only [hemiEmbed]; split_ifs <;> simp)
    (fun x ↦ by simp only [hemiEmbed]; split_ifs <;> simp)
  have hsum_ge : 1 ≤ ‖hemiEmbed y + hemiEmbed z‖ := by
    set xLast : Fin n → Bool := spNatToBits n (2 ^ n - 1)
    have hxLast : bitsToNat xLast = 2 ^ n - 1 := bitsToNat_spNatToBits (by omega)
    have ha : (3 / 4 : ℝ) ≤ Real.sqrt (1 - ‖y‖ ^ 2) := by
      calc (3 / 4 : ℝ) = Real.sqrt ((3 / 4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (1 - ‖y‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg y])
    have hb : (3 / 4 : ℝ) ≤ Real.sqrt (1 - ‖z‖ ^ 2) := by
      calc (3 / 4 : ℝ) = Real.sqrt ((3 / 4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (1 - ‖z‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg z])
    have hcomp := PiLp.norm_apply_le (hemiEmbed y + hemiEmbed z) xLast
    simp only [hemiEmbed, WithLp.ofLp_add, Pi.add_apply, hxLast, lt_self_iff_false,
      ↓reduceDIte, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ Real.sqrt (1 - ‖y‖ ^ 2) + Real.sqrt (1 - ‖z‖ ^ 2))] at hcomp
    change Real.sqrt (1 - ‖y‖ ^ 2) + Real.sqrt (1 - ‖z‖ ^ 2) ≤ ‖hemiEmbed y + hemiEmbed z‖ at hcomp
    linarith
  have hdiff_ge : ‖y - z‖ ≤ ‖hemiEmbed y - hemiEmbed z‖ := by
    have hsq : ‖y - z‖ ^ 2 ≤ ‖hemiEmbed y - hemiEmbed z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin (2 ^ n - 1), ‖(y - z).ofLp i‖ ^ 2
          = ∑ i : Fin (2 ^ n - 1),
              ‖(hemiEmbed y - hemiEmbed z).ofLp (spNatToBits n i.1)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hbi : bitsToNat (spNatToBits n i.1) = i.1 :=
              bitsToNat_spNatToBits (by have := i.2; omega)
            simp [hemiEmbed, hbi, i.2, ← Complex.ofReal_sub]
        _ = ∑ x ∈ Finset.univ.image (fun i : Fin (2 ^ n - 1) ↦ spNatToBits n i.1),
              ‖(hemiEmbed y - hemiEmbed z).ofLp x‖ ^ 2 := by
            rw [Finset.sum_image]
            intro i₁ _ i₂ _ h
            dsimp only at h
            have h1 := bitsToNat_spNatToBits (b := n) (k := i₁.1) (by have := i₁.2; omega)
            have h2 := bitsToNat_spNatToBits (b := n) (k := i₂.1) (by have := i₂.2; omega)
            exact Fin.ext (by rw [← h1, ← h2, h])
        _ ≤ ∑ x : Fin n → Bool, ‖(hemiEmbed y - hemiEmbed z).ofLp x‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    nlinarith [norm_nonneg (y - z), norm_nonneg (hemiEmbed y - hemiEmbed z)]
  have hmul : (1 / 2 : ℝ) * ‖y - z‖ ≤ (1 / 2 : ℝ) * ‖hemiEmbed y + hemiEmbed z‖ *
      ‖hemiEmbed y - hemiEmbed z‖ := by
    calc (1 / 2 : ℝ) * ‖y - z‖ = (1 / 2 : ℝ) * 1 * ‖y - z‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖hemiEmbed y + hemiEmbed z‖ * ‖hemiEmbed y - hemiEmbed z‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsum_ge (by norm_num)) hdiff_ge
            (norm_nonneg _) (by positivity)
  exact le_trans hmul hge

/-- **Pure state preparation lower bound (`main.tex:369-372`)**: if every unit `n`-qubit state
`ψ : Qubits n` is approximated to error `ε > 0` (up to global phase) by a `q`-qubit Clifford+T
circuit (`q ≥ n`) of T-count `≤ Γ`, then `(1 / (12 * ε)) ^ (2^n - 1) ≤ 4^(q * Γ + 2 * q^2 + q)`,
i.e. `q Γ = Ω(N log(1 / ε) - q²)`. -/
theorem pureStatePrep_lower_bound {n q Γ : ℕ} (hn : n ≤ q) {ε : ℝ} (hε : 0 < ε)
    (himpl : ∀ ψ : Qubits n, ‖ψ‖ = 1 →
      ∃ (C : LayeredCircuit q) (ph : ℂ), C.tCount ≤ Γ ∧ ‖ph‖ = 1 ∧
        ‖C.eval (ket (fun _ ↦ false)) - ph • embedSysFirst hn ψ‖ ≤ ε) :
    (1 / (12 * ε)) ^ (2 ^ n - 1) ≤ (4 ^ (q * Γ + 2 * q ^ 2 + q) : ℝ) := by
  classical
  obtain ⟨P, hPR, hPsep, hPcard⟩ :=
    exists_separated_finset_closedBall (E := EuclideanSpace ℝ (Fin (2 ^ n - 1)))
      (R := 1 / 2) (δ := 6 * ε) (by norm_num) (by linarith)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 ^ n - 1))) = 2 ^ n - 1 := by
    simp [finrank_euclideanSpace]
  rw [hdim, show (1 / 2 : ℝ) / (6 * ε) = 1 / (12 * ε) by ring] at hPcard
  have hnormP : ∀ y ∈ P, ‖y‖ ≤ 1 / 2 := fun y hy ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hPR y hy
  let pick (y : EuclideanSpace ℝ (Fin (2 ^ n - 1))) : LayeredCircuit q :=
    if hy : y ∈ P then (himpl (hemiEmbed y) (hemiEmbed_norm (hnormP y hy))).choose
    else LayeredCircuit.empty q
  have hdist_y : ∀ y₁ ∈ P, ∀ y₂ ∈ P, y₁ ≠ y₂ → ∀ α : ℂ, ‖α‖ = 1 →
      ((pick y₁).matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) ≠
        α • ((pick y₂).matrix : Matrix _ _ ℂ) := by
    intro y₁ hy₁ y₂ hy₂ hne α hα hmat
    have hspec1 := (himpl (hemiEmbed y₁) (hemiEmbed_norm (hnormP y₁ hy₁))).choose_spec
    have hspec2 := (himpl (hemiEmbed y₂) (hemiEmbed_norm (hnormP y₂ hy₂))).choose_spec
    obtain ⟨ph₁, _, hph₁, herr₁⟩ := hspec1
    obtain ⟨ph₂, _, _, herr₂⟩ := hspec2
    simp only [pick, hy₁, hy₂, ↓reduceDIte] at hmat
    set C₁ := (himpl (hemiEmbed y₁) (hemiEmbed_norm (hnormP y₁ hy₁))).choose
    set C₂ := (himpl (hemiEmbed y₂) (hemiEmbed_norm (hnormP y₂ hy₂))).choose
    have hev : C₁.eval (ket (fun _ ↦ false)) = α • C₂.eval (ket (fun _ ↦ false)) :=
      eval_eq_smul_of_matrix_eq hmat (ket (fun _ ↦ false))
    have hph₁_ne : ph₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hph₁; norm_num at hph₁
    set β : ℂ := ph₁⁻¹ * α * ph₂
    have hdiff : ‖hemiEmbed y₁ - β • hemiEmbed y₂‖ ≤ 2 * ε := by
      have h1 : ‖embedSysFirst hn (hemiEmbed y₁ - β • hemiEmbed y₂)‖ =
          ‖ph₁ • embedSysFirst hn (hemiEmbed y₁) -
            (α * ph₂) • embedSysFirst hn (hemiEmbed y₂)‖ := by
        rw [embedSysFirst_sub, embedSysFirst_smul, ← one_mul ‖_‖, ← hph₁, ← norm_smul,
          smul_sub, smul_smul]
        congr 2; simp only [β]; field_simp [hph₁_ne]
      rw [← norm_embedSysFirst hn, h1]
      have hsplit : ph₁ • embedSysFirst hn (hemiEmbed y₁) -
            (α * ph₂) • embedSysFirst hn (hemiEmbed y₂) =
          (ph₁ • embedSysFirst hn (hemiEmbed y₁) - C₁.eval (ket (fun _ ↦ false))) +
          α • (C₂.eval (ket (fun _ ↦ false)) - ph₂ • embedSysFirst hn (hemiEmbed y₂)) := by
        rw [hev, smul_sub, smul_smul]; abel
      rw [hsplit]
      calc ‖(ph₁ • embedSysFirst hn (hemiEmbed y₁) - C₁.eval (ket (fun _ ↦ false))) +
              α • (C₂.eval (ket (fun _ ↦ false)) - ph₂ • embedSysFirst hn (hemiEmbed y₂))‖
          ≤ ‖ph₁ • embedSysFirst hn (hemiEmbed y₁) - C₁.eval (ket (fun _ ↦ false))‖ +
            ‖α • (C₂.eval (ket (fun _ ↦ false)) - ph₂ • embedSysFirst hn (hemiEmbed y₂))‖ :=
            norm_add_le _ _
        _ = ‖C₁.eval (ket (fun _ ↦ false)) - ph₁ • embedSysFirst hn (hemiEmbed y₁)‖ +
            ‖C₂.eval (ket (fun _ ↦ false)) - ph₂ • embedSysFirst hn (hemiEmbed y₂)‖ := by
            rw [norm_sub_rev, norm_smul, hα, one_mul]
        _ ≤ ε + ε := add_le_add herr₁ herr₂
        _ = 2 * ε := by ring
    have hsep := hemiEmbed_phase_sep (hnormP y₁ hy₁) (hnormP y₂ hy₂) β
    have hgt : 6 * ε < ‖y₁ - y₂‖ := by simpa [dist_eq_norm] using hPsep y₁ hy₁ y₂ hy₂ hne
    linarith
  have hinj : Set.InjOn pick P := fun y₁ hy₁ y₂ hy₂ h ↦ by
    by_contra hne; exact hdist_y y₁ hy₁ y₂ hy₂ hne 1 (by norm_num) (by rw [h, one_smul])
  let S : Finset (LayeredCircuit q) := P.image pick
  have hS_bound := unique_cliffordT_circuits_card_le S
    (fun c hc ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
      simp only [pick, hy, ↓reduceDIte]
      exact (himpl (hemiEmbed y) (hemiEmbed_norm (hnormP y hy))).choose_spec.choose_spec.1)
    (fun c₁ hc₁ c₂ hc₂ hne α hα ↦ by
      obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hc₁
      obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hc₂
      exact hdist_y y₁ hy₁ y₂ hy₂ (fun h ↦ hne (h ▸ rfl)) α hα)
  rw [Finset.card_image_of_injOn hinj] at hS_bound
  have hcast : (P.card : ℝ) ≤ (4 ^ (q * Γ + 2 * q ^ 2 + q) : ℝ) := by exact_mod_cast hS_bound
  exact le_trans hPcard hcast

/-- **BCHK2018 arbitrary-ancilla measurement state-preparation lower bound (`main.tex:375-396`)**:
if every unit `n`-qubit pure state `ψ` can be approximated in trace distance to error `ε > 0` by a
`BCHKStateSpec Γ n hn` circuit (`n ≤ Γ`, arbitrary ancillas + Pauli measurements), then
`(1 / (8 * ε)) ^ (2^n - 1) ≤ 4 * 4^(Γ * (Γ + n))`, i.e. `Γ = Ω(√(N log(1 / ε)))`. -/
theorem bchk2018_statePrep_lower_bound {Γ n : ℕ} (hn : n ≤ Γ) {ε : ℝ} (hε : 0 < ε)
    (himpl : ∀ ψ : Qubits n, ‖ψ‖ = 1 →
      ∃ s : BCHKStateSpec Γ n hn,
        Cslib.Quantum.traceDistance (bchkPrepState s) (Cslib.Quantum.pureState ψ) ≤ ε) :
    (1 / (8 * ε)) ^ (2 ^ n - 1) ≤ (4 * 4 ^ (Γ * (Γ + n)) : ℝ) := by
  classical
  obtain ⟨P, hPR, hPsep, hPcard⟩ :=
    exists_separated_finset_closedBall (E := EuclideanSpace ℝ (Fin (2 ^ n - 1)))
      (R := 1 / 2) (δ := 4 * ε) (by norm_num) (by linarith)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 ^ n - 1))) = 2 ^ n - 1 := by
    simp [finrank_euclideanSpace]
  rw [hdim, show (1 / 2 : ℝ) / (4 * ε) = 1 / (8 * ε) by ring] at hPcard
  have hnormP : ∀ y ∈ P, ‖y‖ ≤ 1 / 2 := fun y hy ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hPR y hy
  have hdist_y : ∀ (y₁ : EuclideanSpace ℝ (Fin (2 ^ n - 1))) (hy₁ : y₁ ∈ P)
      (y₂ : EuclideanSpace ℝ (Fin (2 ^ n - 1))) (hy₂ : y₂ ∈ P), y₁ ≠ y₂ →
      bchkPrepState (himpl (hemiEmbed y₁) (hemiEmbed_norm (hnormP y₁ hy₁))).choose ≠
      bchkPrepState (himpl (hemiEmbed y₂) (hemiEmbed_norm (hnormP y₂ hy₂))).choose := by
    intro y₁ hy₁ y₂ hy₂ hne heq
    have h1 := (himpl (hemiEmbed y₁) (hemiEmbed_norm (hnormP y₁ hy₁))).choose_spec
    have h2 := (himpl (hemiEmbed y₂) (hemiEmbed_norm (hnormP y₂ hy₂))).choose_spec
    have htd : Cslib.Quantum.traceDistance
        (Cslib.Quantum.pureState (hemiEmbed y₁))
        (Cslib.Quantum.pureState (hemiEmbed y₂)) ≤ 2 * ε := by
      calc Cslib.Quantum.traceDistance (Cslib.Quantum.pureState (hemiEmbed y₁))
              (Cslib.Quantum.pureState (hemiEmbed y₂))
          ≤ Cslib.Quantum.traceDistance (Cslib.Quantum.pureState (hemiEmbed y₁))
              (bchkPrepState (himpl (hemiEmbed y₁) (hemiEmbed_norm (hnormP y₁ hy₁))).choose) +
            Cslib.Quantum.traceDistance
              (bchkPrepState (himpl (hemiEmbed y₁) (hemiEmbed_norm (hnormP y₁ hy₁))).choose)
              (Cslib.Quantum.pureState (hemiEmbed y₂)) :=
            Cslib.Quantum.traceDistance_triangle _ _ _
        _ = Cslib.Quantum.traceDistance
              (bchkPrepState (himpl (hemiEmbed y₁) (hemiEmbed_norm (hnormP y₁ hy₁))).choose)
              (Cslib.Quantum.pureState (hemiEmbed y₁)) +
            Cslib.Quantum.traceDistance
              (bchkPrepState (himpl (hemiEmbed y₂) (hemiEmbed_norm (hnormP y₂ hy₂))).choose)
              (Cslib.Quantum.pureState (hemiEmbed y₂)) := by
            rw [traceDistance_symm, heq]
        _ ≤ ε + ε := add_le_add h1 h2
        _ = 2 * ε := by ring
    have hge := hemiEmbed_traceDistance_ge (hnormP y₁ hy₁) (hnormP y₂ hy₂)
    have hgt : 4 * ε < ‖y₁ - y₂‖ := by simpa [dist_eq_norm] using hPsep y₁ hy₁ y₂ hy₂ hne
    linarith
  let toSpec : { y // y ∈ P } → BCHKStateSpec Γ n hn := fun y ↦
    (himpl (hemiEmbed y.1) (hemiEmbed_norm (hnormP y.1 y.2))).choose
  have hinj : Function.Injective toSpec := fun y₁ y₂ h ↦ Subtype.ext (by
    by_contra hne; exact hdist_y y₁.1 y₁.2 y₂.1 y₂.2 hne (congrArg bchkPrepState h))
  let S : Finset (BCHKStateSpec Γ n hn) := Finset.univ.image toSpec
  have hS_card : S.card = P.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
  have hS_bound := bchk2018_states_card_le hn S fun s₁ hs₁ s₂ hs₂ hne ↦ by
    obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp hs₁
    obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp hs₂
    exact hdist_y y₁.1 y₁.2 y₂.1 y₂.2 (fun h ↦ hne (congrArg toSpec (Subtype.ext h)))
  rw [hS_card] at hS_bound
  have hcast : (P.card : ℝ) ≤ (4 * 4 ^ (Γ * (Γ + n)) : ℝ) := by exact_mod_cast hS_bound
  exact le_trans hPcard hcast

/-! ### 3. Knill-1995 `K`-column isometry packing and unitary lower bound (`main.tex:373`) -/

private noncomputable def hemiEmbedReal {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 fun j : Fin (d + 1) ↦
    if h : j.1 < d then y.ofLp ⟨j.1, h⟩ else Real.sqrt (1 - ‖y‖ ^ 2)

private theorem hemiEmbedReal_norm {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ ≤ 1 / 2) :
    ‖hemiEmbedReal y‖ = 1 := by
  have hsq : ‖hemiEmbedReal y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    have hrest : ∑ i : Fin d, ‖(hemiEmbedReal y).ofLp i.castSucc‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [hemiEmbedReal, i.2]
    have hlast : ‖(hemiEmbedReal y).ofLp (Fin.last d)‖ ^ 2 = 1 - ‖y‖ ^ 2 := by
      simp only [hemiEmbedReal, Fin.val_last, lt_self_iff_false, ↓reduceDIte, Real.norm_eq_abs,
        sq_abs]
      exact Real.sq_sqrt (by nlinarith [norm_nonneg y])
    rw [hrest, hlast]; ring
  nlinarith [norm_nonneg (hemiEmbedReal y)]

private theorem hemiEmbedReal_dist_ge {d : ℕ} (y z : EuclideanSpace ℝ (Fin d)) :
    ‖y - z‖ ≤ ‖hemiEmbedReal y - hemiEmbedReal z‖ := by
  have hsq : ‖y - z‖ ^ 2 ≤ ‖hemiEmbedReal y - hemiEmbedReal z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    have hrest : ∑ i : Fin d, ‖(hemiEmbedReal y - hemiEmbedReal z).ofLp i.castSucc‖ ^ 2 =
        ∑ i : Fin d, ‖(y - z).ofLp i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [hemiEmbedReal, i.2]
    rw [hrest]; linarith [sq_nonneg ‖(hemiEmbedReal y - hemiEmbedReal z).ofLp (Fin.last d)‖]
  nlinarith [norm_nonneg (y - z), norm_nonneg (hemiEmbedReal y - hemiEmbedReal z)]

private theorem real_isometry_packing {N K : ℕ} (hK : K ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset (Fin K → EuclideanSpace ℝ (Fin N)),
      (∀ u ∈ S, ∀ j k : Fin K, inner ℝ (u j) (u k) = if j = k then 1 else 0) ∧
      (∀ u ∈ S, ∀ h0 : 0 < K,
        0 ≤ (u ⟨0, h0⟩).ofLp ⟨N - 1, by omega⟩ ∧
        (3 / 4 : ℝ) ≤ ((u ⟨0, h0⟩).ofLp ⟨N - 1, by omega⟩) ^ 2) ∧
      (∀ u₁ ∈ S, ∀ u₂ ∈ S, u₁ ≠ u₂ →
        (∃ h0 : 0 < K, u₁ ⟨0, h0⟩ ≠ u₂ ⟨0, h0⟩ ∧
          δ < ‖(WithLp.toLp 2 (fun i : Fin (N - 1) ↦
            (u₁ ⟨0, h0⟩).ofLp ⟨i.1, by omega⟩ - (u₂ ⟨0, h0⟩).ofLp ⟨i.1, by omega⟩) :
            EuclideanSpace ℝ (Fin (N - 1)))‖) ∨
        ((∀ h0 : 0 < K, u₁ ⟨0, h0⟩ = u₂ ⟨0, h0⟩) ∧ ∃ j : Fin K, 0 < j.1 ∧ δ < ‖u₁ j - u₂ j‖)) ∧
      (1 / (2 * δ)) ^ (∑ k : Fin K, (N - k.1 - 1)) ≤ (S.card : ℝ) := by
  classical
  induction K with
  | zero =>
    refine ⟨{Fin.elim0}, ?_, ?_, ?_, ?_⟩
    · intro _ _ j; exact Fin.elim0 j
    · intro _ _ h0; omega
    · intro u₁ h1 u₂ h2 hne
      rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2] at hne
      exact absurd rfl hne
    · simp
  | succ K ih =>
    cases K with
    | zero =>
      -- Base step `K = 1`: pack directly on the northern hemisphere of `ℝ^N`.
      have hN1 : 1 ≤ N := hK
      obtain ⟨P, hPR, hPsep, hPcard⟩ :=
        exists_separated_finset_closedBall (E := EuclideanSpace ℝ (Fin (N - 1)))
          (R := 1 / 2) (δ := δ) (by norm_num) hδ
      have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (N - 1))) = N - 1 := by
        simp [finrank_euclideanSpace]
      rw [hdim, show (1 / 2 : ℝ) / δ = 1 / (2 * δ) by ring] at hPcard
      have hnormP : ∀ y ∈ P, ‖y‖ ≤ 1 / 2 := fun y hy ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hPR y hy
      let emb (y : EuclideanSpace ℝ (Fin (N - 1))) : Fin 1 → EuclideanSpace ℝ (Fin N) :=
        fun _ ↦ WithLp.toLp 2 fun j : Fin N ↦
          if h : j.1 < N - 1 then y.ofLp ⟨j.1, h⟩ else Real.sqrt (1 - ‖y‖ ^ 2)
      have hinj : Function.Injective emb := fun y₁ y₂ h ↦ by
        ext i
        have hi := congrArg
          (fun f : Fin 1 → EuclideanSpace ℝ (Fin N) ↦ (f 0).ofLp ⟨i.1, by omega⟩) h
        simpa [emb, i.2] using hi
      refine ⟨P.image emb, ?_, ?_, ?_, ?_⟩
      · intro u hu j k
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
        have hjk : j = k := Fin.ext (by have := j.2; have := k.2; omega)
        subst hjk; simp only [↓reduceIte, real_inner_self_eq_norm_sq]
        have heq : ‖emb y j‖ = ‖hemiEmbedReal y‖ := by
          have hsq : ‖emb y j‖ ^ 2 = ‖hemiEmbedReal y‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            refine Finset.sum_bij (fun t _ ↦ ⟨t.1, by have := t.2; omega⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (N - 1 + 1) → ℕ) h))
              (fun t _ ↦ ⟨⟨t.1, by have := t.2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun t _ ↦ by simp [emb, hemiEmbedReal])
          nlinarith [norm_nonneg (emb y j), norm_nonneg (hemiEmbedReal y)]
        rw [heq, hemiEmbedReal_norm (hnormP y hy), one_pow]
      · intro u hu _
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
        simp only [emb, lt_self_iff_false, ↓reduceDIte]
        refine ⟨Real.sqrt_nonneg _, ?_⟩
        rw [Real.sq_sqrt (by nlinarith [hnormP y hy, norm_nonneg y])]
        nlinarith [hnormP y hy, norm_nonneg y]
      · intro u₁ h1 u₂ h2 hne
        obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp h2
        have hne_y : y₁ ≠ y₂ := fun h ↦ hne (h ▸ rfl)
        left; refine ⟨Nat.zero_lt_one, fun h0 ↦ hne_y (hinj (funext fun j ↦ by
            have : j = 0 := Fin.ext (by have := j.2; omega); subst this; exact h0)), ?_⟩
        have hgt : δ < ‖y₁ - y₂‖ := by simpa [dist_eq_norm] using hPsep y₁ hy₁ y₂ hy₂ hne_y
        have heq : (WithLp.toLp 2 (fun i : Fin (N - 1) ↦
            (emb y₁ 0).ofLp ⟨i.1, by omega⟩ - (emb y₂ 0).ofLp ⟨i.1, by omega⟩) :
            EuclideanSpace ℝ (Fin (N - 1))) = y₁ - y₂ := by
          ext i; simp [emb, i.2]
        simpa [heq] using hgt
      · rw [Finset.card_image_of_injective _ hinj]
        simpa using hPcard
    | succ m =>
      -- Inductive step `m + 1 → m + 2`: extend each `(m + 1)`-tuple in `(span range u)ᗮ`.
      obtain ⟨S₀, hS₀_orth, hS₀_pos, hS₀_sep, hS₀_card⟩ := ih (by omega)
      have hdim_ext : ∀ u ∈ S₀,
          Module.finrank ℝ ((Submodule.span ℝ (Set.range u))ᗮ) = N - (m + 1) := by
        intro u hu
        have horth : Orthonormal ℝ u := by
          rw [orthonormal_iff_ite]; intro j k; exact hS₀_orth u hu j k
        have hli : LinearIndependent ℝ u := horth.linearIndependent
        have hfin_span : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = m + 1 := by
          rw [finrank_span_eq_card hli, Fintype.card_fin]
        have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range u))
        rw [hfin_span, finrank_euclideanSpace, Fintype.card_fin] at hadd
        omega
      set d : ℕ := N - (m + 1) - 1
      obtain ⟨P, hPR, hPsep, hPcard⟩ :=
        exists_separated_finset_closedBall (E := EuclideanSpace ℝ (Fin d))
          (R := 1 / 2) (δ := δ) (by norm_num) hδ
      have hdimP : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
        simp [finrank_euclideanSpace]
      rw [hdimP, show (1 / 2 : ℝ) / δ = 1 / (2 * δ) by ring] at hPcard
      have hnormP : ∀ y ∈ P, ‖y‖ ≤ 1 / 2 := fun y hy ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hPR y hy
      -- Isometric embedding `ℝ^(d + 1) → (span range u)ᗮ ⊆ ℝ^N` for each `u ∈ S₀`.
      let extVec (u : Fin (m + 1) → EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin d)) :
          EuclideanSpace ℝ (Fin N) :=
        if hu : u ∈ S₀ then
          let W := (Submodule.span ℝ (Set.range u))ᗮ
          let bW := stdOrthonormalBasis ℝ W
          let eW : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] W :=
            (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
              (finCongr (by rw [hdim_ext u hu]; omega))).trans bW.repr.symm
          (eW (hemiEmbedReal y) : EuclideanSpace ℝ (Fin N))
        else 0
      let snocCol (u : Fin (m + 1) → EuclideanSpace ℝ (Fin N))
          (v : EuclideanSpace ℝ (Fin N)) : Fin (m + 2) → EuclideanSpace ℝ (Fin N) :=
        Fin.snoc u v
      have hext_orth : ∀ u ∈ S₀, ∀ y ∈ P,
          ‖extVec u y‖ = 1 ∧ ∀ j : Fin (m + 1), inner ℝ (u j) (extVec u y) = 0 := by
        intro u hu y hy
        simp only [extVec, hu, ↓reduceDIte]
        set W := (Submodule.span ℝ (Set.range u))ᗮ
        set eW : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] W :=
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
            (finCongr (by rw [hdim_ext u hu]; omega))).trans (stdOrthonormalBasis ℝ W).repr.symm
        refine ⟨?_, fun j ↦ ?_⟩
        · change ‖eW (hemiEmbedReal y)‖ = 1
          rw [LinearIsometryEquiv.norm_map, hemiEmbedReal_norm (hnormP y hy)]
        · have hmem : (eW (hemiEmbedReal y) : EuclideanSpace ℝ (Fin N)) ∈ W :=
            (eW (hemiEmbedReal y)).2
          exact (Submodule.mem_orthogonal (Submodule.span ℝ (Set.range u)) _).mp hmem
            (u j) (Submodule.subset_span ⟨j, rfl⟩)
      have hext_dist : ∀ u ∈ S₀, ∀ y₁ ∈ P, ∀ y₂ ∈ P, y₁ ≠ y₂ →
          δ < ‖extVec u y₁ - extVec u y₂‖ := by
        intro u hu y₁ hy₁ y₂ hy₂ hne
        simp only [extVec, hu, ↓reduceDIte]
        set W := (Submodule.span ℝ (Set.range u))ᗮ
        set eW : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] W :=
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
            (finCongr (by rw [hdim_ext u hu]; omega))).trans (stdOrthonormalBasis ℝ W).repr.symm
        have hnorm : ‖(eW (hemiEmbedReal y₁) : EuclideanSpace ℝ (Fin N)) -
            (eW (hemiEmbedReal y₂) : EuclideanSpace ℝ (Fin N))‖ =
            ‖hemiEmbedReal y₁ - hemiEmbedReal y₂‖ := by
          change ‖eW (hemiEmbedReal y₁) - eW (hemiEmbedReal y₂)‖ = _
          rw [← map_sub, LinearIsometryEquiv.norm_map]
        rw [hnorm]
        have hgt : δ < ‖y₁ - y₂‖ := by simpa [dist_eq_norm] using hPsep y₁ hy₁ y₂ hy₂ hne
        exact lt_of_lt_of_le hgt (hemiEmbedReal_dist_ge y₁ y₂)
      let S : Finset (Fin (m + 2) → EuclideanSpace ℝ (Fin N)) :=
        (S₀ ×ˢ P).image fun p ↦ snocCol p.1 (extVec p.1 p.2)
      have hinj_pair : Set.InjOn (fun p : (Fin (m + 1) → EuclideanSpace ℝ (Fin N)) ×
          EuclideanSpace ℝ (Fin d) ↦ snocCol p.1 (extVec p.1 p.2))
          ((S₀ ×ˢ P : Finset _) : Set _) := by
        intro ⟨u₁, y₁⟩ h1 ⟨u₂, y₂⟩ h2 h
        have hu₁ := (Finset.mem_product.mp (Finset.mem_coe.mp h1)).1
        have hy₁ := (Finset.mem_product.mp (Finset.mem_coe.mp h1)).2
        have hy₂ := (Finset.mem_product.mp (Finset.mem_coe.mp h2)).2
        have hu_eq : u₁ = u₂ := funext fun j ↦ by
          have hj := congrFun h j.castSucc
          simpa only [snocCol, Fin.snoc_castSucc] using hj
        subst hu_eq
        have hv_eq : extVec u₁ y₁ = extVec u₁ y₂ := by
          have hl := congrFun h (Fin.last (m + 1))
          simpa only [snocCol, Fin.snoc_last] using hl
        have hy_eq : y₁ = y₂ := by
          by_contra hne
          have hgt := hext_dist u₁ hu₁ y₁ hy₁ y₂ hy₂ hne
          rw [hv_eq, sub_self, norm_zero] at hgt; linarith
        exact Prod.ext rfl hy_eq
      refine ⟨S, ?_, ?_, ?_, ?_⟩
      · intro u hu j k
        obtain ⟨⟨u₀, y⟩, hp, rfl⟩ := Finset.mem_image.mp hu
        have hu₀ := (Finset.mem_product.mp hp).1
        have hy := (Finset.mem_product.mp hp).2
        obtain ⟨hnorm, horth⟩ := hext_orth u₀ hu₀ y hy
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> refine Fin.lastCases ?_ (fun k' ↦ ?_) k
        · simp only [snocCol, Fin.snoc_last, ↓reduceIte, real_inner_self_eq_norm_sq, hnorm, one_pow]
        · have hne : Fin.last (m + 1) ≠ k'.castSucc := (Fin.castSucc_lt_last k').ne'
          simp only [snocCol, Fin.snoc_last, Fin.snoc_castSucc, hne, ↓reduceIte]
          rw [real_inner_comm, horth k']
        · have hne : j'.castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last j').ne
          simp only [snocCol, Fin.snoc_last, Fin.snoc_castSucc, hne, ↓reduceIte, horth j']
        · have hiff : j'.castSucc = k'.castSucc ↔ j' = k' := Fin.castSucc_inj
          simp only [snocCol, Fin.snoc_castSucc, if_congr hiff rfl rfl]
          exact hS₀_orth u₀ hu₀ j' k'
      · intro u hu _
        obtain ⟨⟨u₀, y⟩, hp, rfl⟩ := Finset.mem_image.mp hu
        have hu₀ := (Finset.mem_product.mp hp).1
        have h0eq : (⟨0, Nat.zero_lt_succ _⟩ : Fin (m + 2)) =
            (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).castSucc := rfl
        rw [h0eq]; simp only [snocCol, Fin.snoc_castSucc]
        exact hS₀_pos u₀ hu₀ (Nat.zero_lt_succ m)
      · intro u₁ h1 u₂ h2 hne
        obtain ⟨⟨u₀₁, y₁⟩, hp₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨⟨u₀₂, y₂⟩, hp₂, rfl⟩ := Finset.mem_image.mp h2
        have hu₁ := (Finset.mem_product.mp hp₁).1
        have hy₁ := (Finset.mem_product.mp hp₁).2
        have hu₂ := (Finset.mem_product.mp hp₂).1
        have hy₂ := (Finset.mem_product.mp hp₂).2
        by_cases hu_eq : u₀₁ = u₀₂
        · subst hu_eq
          have hy_ne : y₁ ≠ y₂ := fun h ↦ hne (h ▸ rfl)
          right
          have h0eq : (⟨0, Nat.zero_lt_succ _⟩ : Fin (m + 2)) =
              (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).castSucc := rfl
          refine ⟨fun _ ↦ by simp only [h0eq, snocCol, Fin.snoc_castSucc],
            Fin.last (m + 1), by simp, ?_⟩
          simpa only [snocCol, Fin.snoc_last] using hext_dist u₀₁ hu₁ y₁ hy₁ y₂ hy₂ hy_ne
        · rcases hS₀_sep u₀₁ hu₁ u₀₂ hu₂ hu_eq with ⟨_, h0ne, hgt⟩ | ⟨h0s, j, hj0, hgt⟩
          · left
            have h0eq : (⟨0, Nat.zero_lt_succ _⟩ : Fin (m + 2)) =
                (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).castSucc := rfl
            refine ⟨Nat.zero_lt_succ _, ?_, ?_⟩
            · simpa only [h0eq, snocCol, Fin.snoc_castSucc] using h0ne
            · simpa only [h0eq, snocCol, Fin.snoc_castSucc] using hgt
          · right
            have h0eq : (⟨0, Nat.zero_lt_succ _⟩ : Fin (m + 2)) =
                (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).castSucc := rfl
            refine ⟨fun _ ↦ by
              simpa only [h0eq, snocCol, Fin.snoc_castSucc] using h0s (Nat.zero_lt_succ m),
              j.castSucc, hj0, ?_⟩
            simpa only [snocCol, Fin.snoc_castSucc] using hgt
      · rw [Finset.card_image_of_injOn hinj_pair, Finset.card_product, Nat.cast_mul,
          Fin.sum_univ_castSucc, pow_add]
        simp only [Fin.val_castSucc, Fin.val_last]
        exact mul_le_mul hS₀_card hPcard (by positivity) (by positivity)

/-- **Unitary / `K`-column isometry synthesis lower bound (`main.tex:373`, Knill 1995)**:
if every `K`-column `n`-qubit isometry (`1 ≤ K ≤ 2^n`) can be approximated in the `K`-column norm
`max_{j < K} ‖C|j, 0^{q-n}⟩ - ph |u_j, 0^{q-n}⟩‖ ≤ ε` by a `q`-qubit Clifford+T circuit (`q ≥ n`)
of T-count `≤ Γ`, then `(1 / (12 * ε)) ^ (∑ k : Fin K, (2^n - k - 1)) ≤ 4^(q * Γ + 2 * q^2 + q)`,
i.e. `q Γ = Ω(K (N - K) log(1 / ε) - q²)`. -/
theorem isometrySynth_lower_bound {n K q Γ : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ 2 ^ n) (hn : n ≤ q)
    {ε : ℝ} (hε : 0 < ε)
    (himpl : ∀ u : Fin K → Qubits n,
      (∀ j k : Fin K, inner ℂ (u j) (u k) = if j = k then 1 else 0) →
      ∃ (C : LayeredCircuit q) (ph : ℂ), C.tCount ≤ Γ ∧ ‖ph‖ = 1 ∧
        ∀ j : Fin K,
          ‖C.eval (embedSysFirst hn (ket (spNatToBits n j.1))) -
            ph • embedSysFirst hn (u j)‖ ≤ ε) :
    (1 / (12 * ε)) ^ (∑ k : Fin K, (2 ^ n - k.1 - 1)) ≤
      (4 ^ (q * Γ + 2 * q ^ 2 + q) : ℝ) := by
  classical
  have hN1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  obtain ⟨S₀, hS₀_orth, hS₀_pos, hS₀_sep, hS₀_card⟩ :=
    real_isometry_packing (N := 2 ^ n) (K := K) hKN (δ := 6 * ε) (by linarith)
  rw [show 2 * (6 * ε) = 12 * ε by ring] at hS₀_card
  let toQubits (v : EuclideanSpace ℝ (Fin (2 ^ n))) : Qubits n :=
    WithLp.toLp 2 fun x : Fin n → Bool ↦ ((v.ofLp ⟨bitsToNat x, bitsToNat_lt x⟩ : ℝ) : ℂ)
  have hinner_toQ : ∀ v w : EuclideanSpace ℝ (Fin (2 ^ n)),
      inner ℂ (toQubits v) (toQubits w) = ((inner ℝ v w : ℝ) : ℂ) := fun v w ↦ by
    simp only [toQubits, PiLp.inner_apply, RCLike.inner_apply, Complex.conj_ofReal,
      Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_bij (fun x _ ↦ ⟨bitsToNat x, bitsToNat_lt x⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ _ x₂ _ h ↦ by
        have hv : bitsToNat x₁ = bitsToNat x₂ := congrArg Fin.val h
        rw [← spNatToBits_bitsToNat x₁, ← spNatToBits_bitsToNat x₂, hv])
      (fun k _ ↦ ⟨spNatToBits n k.1, Finset.mem_univ _, Fin.ext (bitsToNat_spNatToBits k.2)⟩)
      (fun _ _ ↦ by simp)
  have hnorm_toQ : ∀ v : EuclideanSpace ℝ (Fin (2 ^ n)), ‖toQubits v‖ = ‖v‖ := fun v ↦ by
    have hsq : ‖toQubits v‖ ^ 2 = ‖v‖ ^ 2 := by
      have h1 : ((‖toQubits v‖ ^ 2 : ℝ) : ℂ) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        have hL : inner ℂ (toQubits v) (toQubits v) = ((‖toQubits v‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]; simp
        rw [← hL, hinner_toQ, real_inner_self_eq_norm_sq]
      exact_mod_cast h1
    nlinarith [norm_nonneg (toQubits v), norm_nonneg v]
  have hsub_toQ : ∀ v w, toQubits (v - w) = toQubits v - toQubits w := fun v w ↦ by
    ext x; simp [toQubits]
  have horth_toQ : ∀ u ∈ S₀, ∀ j k : Fin K,
      inner ℂ (toQubits (u j)) (toQubits (u k)) = if j = k then 1 else 0 := fun u hu j k ↦ by
    rw [hinner_toQ, hS₀_orth u hu j k]; split_ifs <;> simp
  let pick (u : Fin K → EuclideanSpace ℝ (Fin (2 ^ n))) : LayeredCircuit q :=
    if hu : u ∈ S₀ then (himpl (fun j ↦ toQubits (u j)) (horth_toQ u hu)).choose
    else LayeredCircuit.empty q
  have hdist_u : ∀ u₁ ∈ S₀, ∀ u₂ ∈ S₀, u₁ ≠ u₂ → ∀ α : ℂ, ‖α‖ = 1 →
      ((pick u₁).matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) ≠
        α • ((pick u₂).matrix : Matrix _ _ ℂ) := by
    intro u₁ hu₁ u₂ hu₂ hne α hα hmat
    have hspec1 := (himpl (fun j ↦ toQubits (u₁ j)) (horth_toQ u₁ hu₁)).choose_spec
    have hspec2 := (himpl (fun j ↦ toQubits (u₂ j)) (horth_toQ u₂ hu₂)).choose_spec
    obtain ⟨ph₁, _, hph₁, herr₁⟩ := hspec1
    obtain ⟨ph₂, _, _, herr₂⟩ := hspec2
    simp only [pick, hu₁, hu₂, ↓reduceDIte] at hmat
    set C₁ := (himpl (fun j ↦ toQubits (u₁ j)) (horth_toQ u₁ hu₁)).choose
    set C₂ := (himpl (fun j ↦ toQubits (u₂ j)) (horth_toQ u₂ hu₂)).choose
    have hph₁_ne : ph₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hph₁; norm_num at hph₁
    set β : ℂ := ph₁⁻¹ * α * ph₂
    have hcol : ∀ j : Fin K, ‖toQubits (u₁ j) - β • toQubits (u₂ j)‖ ≤ 2 * ε := fun j ↦ by
      set inp := embedSysFirst hn (ket (spNatToBits n j.1))
      have hev : C₁.eval inp = α • C₂.eval inp := eval_eq_smul_of_matrix_eq hmat inp
      have h1 : ‖embedSysFirst hn (toQubits (u₁ j) - β • toQubits (u₂ j))‖ =
          ‖ph₁ • embedSysFirst hn (toQubits (u₁ j)) -
            (α * ph₂) • embedSysFirst hn (toQubits (u₂ j))‖ := by
        rw [embedSysFirst_sub, embedSysFirst_smul, ← one_mul ‖_‖, ← hph₁, ← norm_smul,
          smul_sub, smul_smul]
        congr 2; simp only [β]; field_simp [hph₁_ne]
      rw [← norm_embedSysFirst hn, h1]
      have hsplit : ph₁ • embedSysFirst hn (toQubits (u₁ j)) -
            (α * ph₂) • embedSysFirst hn (toQubits (u₂ j)) =
          (ph₁ • embedSysFirst hn (toQubits (u₁ j)) - C₁.eval inp) +
          α • (C₂.eval inp - ph₂ • embedSysFirst hn (toQubits (u₂ j))) := by
        rw [hev, smul_sub, smul_smul]; abel
      rw [hsplit]
      calc ‖(ph₁ • embedSysFirst hn (toQubits (u₁ j)) - C₁.eval inp) +
              α • (C₂.eval inp - ph₂ • embedSysFirst hn (toQubits (u₂ j)))‖
          ≤ ‖ph₁ • embedSysFirst hn (toQubits (u₁ j)) - C₁.eval inp‖ +
            ‖α • (C₂.eval inp - ph₂ • embedSysFirst hn (toQubits (u₂ j)))‖ := norm_add_le _ _
        _ = ‖C₁.eval inp - ph₁ • embedSysFirst hn (toQubits (u₁ j))‖ +
            ‖C₂.eval inp - ph₂ • embedSysFirst hn (toQubits (u₂ j))‖ := by
            rw [norm_sub_rev, norm_smul, hα, one_mul]
        _ ≤ ε + ε := add_le_add (herr₁ j) (herr₂ j)
        _ = 2 * ε := by ring
    rcases hS₀_sep u₁ hu₁ u₂ hu₂ hne with ⟨h0, _, hgt⟩ | ⟨h0eq_all, j, _, hgt⟩
    · -- Column 0 differs: northern-hemisphere phase separation.
      let y₁ : EuclideanSpace ℝ (Fin (2 ^ n - 1)) :=
        WithLp.toLp 2 fun i ↦ (u₁ ⟨0, h0⟩).ofLp ⟨i.1, by omega⟩
      let y₂ : EuclideanSpace ℝ (Fin (2 ^ n - 1)) :=
        WithLp.toLp 2 fun i ↦ (u₂ ⟨0, h0⟩).ofLp ⟨i.1, by omega⟩
      have hy_le : ∀ (u : Fin K → EuclideanSpace ℝ (Fin (2 ^ n))) (hu : u ∈ S₀),
          ‖(WithLp.toLp 2 fun i : Fin (2 ^ n - 1) ↦ (u ⟨0, h0⟩).ofLp ⟨i.1, by omega⟩ :
            EuclideanSpace ℝ (Fin (2 ^ n - 1)))‖ ≤ 1 / 2 ∧
          toQubits (u ⟨0, h0⟩) = hemiEmbed
            (WithLp.toLp 2 fun i : Fin (2 ^ n - 1) ↦ (u ⟨0, h0⟩).ofLp ⟨i.1, by omega⟩) := by
        intro u hu
        set y : EuclideanSpace ℝ (Fin (2 ^ n - 1)) :=
          WithLp.toLp 2 fun i ↦ (u ⟨0, h0⟩).ofLp ⟨i.1, by omega⟩
        obtain ⟨hlast_nn, hlast_sq⟩ := hS₀_pos u hu h0
        have hu_sq : ‖u ⟨0, h0⟩‖ ^ 2 = 1 := by
          have := hS₀_orth u hu ⟨0, h0⟩ ⟨0, h0⟩; simpa [real_inner_self_eq_norm_sq] using this
        have hsplit_sq : ‖y‖ ^ 2 + ((u ⟨0, h0⟩).ofLp ⟨2 ^ n - 1, by omega⟩) ^ 2 = 1 := by
          rw [← hu_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          set lastIdx : Fin (2 ^ n) := ⟨2 ^ n - 1, by omega⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx)]
          have hsum_eq : ∑ i : Fin (2 ^ n - 1), ‖y.ofLp i‖ ^ 2 =
              ∑ k ∈ Finset.univ.erase lastIdx, ‖(u ⟨0, h0⟩).ofLp k‖ ^ 2 := by
            refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩)
              (fun i _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
                have := congrArg Fin.val h; dsimp only [lastIdx] at this; omega, Finset.mem_univ _⟩)
              (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (2 ^ n) → ℕ) h))
              (fun k hk ↦ ⟨⟨k.1, by
                have hne := (Finset.mem_erase.mp hk).1
                have hval : k.1 ≠ 2 ^ n - 1 := fun h ↦ hne (Fin.ext h)
                have := k.2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun _ _ ↦ rfl)
          rw [hsum_eq, Real.norm_eq_abs, sq_abs, add_comm]
        have hy_half : ‖y‖ ≤ 1 / 2 := by nlinarith [norm_nonneg y, hlast_sq]
        refine ⟨hy_half, ?_⟩
        ext x
        simp only [toQubits, hemiEmbed]
        by_cases hx : bitsToNat x < 2 ^ n - 1
        · simp [y, hx]
        · have hxeq : bitsToNat x = 2 ^ n - 1 := by have := bitsToNat_lt x; omega
          have hfin : (⟨bitsToNat x, bitsToNat_lt x⟩ : Fin (2 ^ n)) = ⟨2 ^ n - 1, by omega⟩ :=
            Fin.ext hxeq
          simp only [hx, ↓reduceDIte, hfin]
          congr 1
          have hsqrt : Real.sqrt (1 - ‖y‖ ^ 2) = (u ⟨0, h0⟩).ofLp ⟨2 ^ n - 1, by omega⟩ := by
            have : 1 - ‖y‖ ^ 2 = ((u ⟨0, h0⟩).ofLp ⟨2 ^ n - 1, by omega⟩) ^ 2 := by linarith
            rw [this, Real.sqrt_sq hlast_nn]
          exact hsqrt.symm
      obtain ⟨hy₁_le, htoQ₁⟩ := hy_le u₁ hu₁
      obtain ⟨hy₂_le, htoQ₂⟩ := hy_le u₂ hu₂
      have hsep := hemiEmbed_phase_sep hy₁_le hy₂_le β
      rw [← htoQ₁, ← htoQ₂] at hsep
      have h0col := hcol ⟨0, h0⟩
      have hy_diff : (WithLp.toLp 2 (fun i : Fin (2 ^ n - 1) ↦
          (u₁ ⟨0, h0⟩).ofLp ⟨i.1, by omega⟩ - (u₂ ⟨0, h0⟩).ofLp ⟨i.1, by omega⟩) :
          EuclideanSpace ℝ (Fin (2 ^ n - 1))) = y₁ - y₂ := by ext i; rfl
      rw [hy_diff] at hgt
      linarith
    · -- Column `j > 0` differs and `u₁ 0 = u₂ 0`, so `|1 - β| ≤ 2ε`.
      have h0eq : u₁ ⟨0, hK1⟩ = u₂ ⟨0, hK1⟩ := h0eq_all hK1
      have h0norm : ‖toQubits (u₁ ⟨0, hK1⟩)‖ = 1 := by
        rw [hnorm_toQ]
        have hsq := hS₀_orth u₁ hu₁ ⟨0, hK1⟩ ⟨0, hK1⟩
        simp only [↓reduceIte, real_inner_self_eq_norm_sq] at hsq
        nlinarith [norm_nonneg (u₁ ⟨0, hK1⟩)]
      have h1β : ‖(1 : ℂ) - β‖ ≤ 2 * ε := by
        have h0 := hcol ⟨0, hK1⟩
        rw [← h0eq, show toQubits (u₁ ⟨0, hK1⟩) - β • toQubits (u₁ ⟨0, hK1⟩) =
            ((1 : ℂ) - β) • toQubits (u₁ ⟨0, hK1⟩) by module,
          norm_smul, h0norm, mul_one] at h0
        exact h0
      have hjnorm : ‖toQubits (u₂ j)‖ = 1 := by
        rw [hnorm_toQ]
        have hsq := hS₀_orth u₂ hu₂ j j
        simp only [↓reduceIte, real_inner_self_eq_norm_sq] at hsq
        nlinarith [norm_nonneg (u₂ j)]
      have hdiff : ‖u₁ j - u₂ j‖ ≤ 4 * ε := by
        rw [← hnorm_toQ, hsub_toQ]
        have hsplit : toQubits (u₁ j) - toQubits (u₂ j) =
            (toQubits (u₁ j) - β • toQubits (u₂ j)) - ((1 : ℂ) - β) • toQubits (u₂ j) := by
          module
        rw [hsplit]
        calc ‖(toQubits (u₁ j) - β • toQubits (u₂ j)) - ((1 : ℂ) - β) • toQubits (u₂ j)‖
            ≤ ‖toQubits (u₁ j) - β • toQubits (u₂ j)‖ + ‖((1 : ℂ) - β) • toQubits (u₂ j)‖ :=
              norm_sub_le _ _
          _ = ‖toQubits (u₁ j) - β • toQubits (u₂ j)‖ + ‖(1 : ℂ) - β‖ := by
              rw [norm_smul, hjnorm, mul_one]
          _ ≤ 2 * ε + 2 * ε := add_le_add (hcol j) h1β
          _ = 4 * ε := by ring
      linarith
  have hinj : Set.InjOn pick S₀ := fun u₁ hu₁ u₂ hu₂ h ↦ by
    by_contra hne; exact hdist_u u₁ hu₁ u₂ hu₂ hne 1 (by norm_num) (by rw [h, one_smul])
  let S : Finset (LayeredCircuit q) := S₀.image pick
  have hS_bound := unique_cliffordT_circuits_card_le S
    (fun c hc ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hc
      simp only [pick, hu, ↓reduceDIte]
      exact (himpl (fun j ↦ toQubits (u j)) (horth_toQ u hu)).choose_spec.choose_spec.1)
    (fun c₁ hc₁ c₂ hc₂ hne α hα ↦ by
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hc₁
      obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hc₂
      exact hdist_u u₁ hu₁ u₂ hu₂ (fun h ↦ hne (h ▸ rfl)) α hα)
  rw [Finset.card_image_of_injOn hinj] at hS_bound
  have hcast : (S₀.card : ℝ) ≤ (4 ^ (q * Γ + 2 * q ^ 2 + q) : ℝ) := by exact_mod_cast hS_bound
  exact le_trans hS₀_card hcast


end Papers.arxiv_1812_00954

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

public import Papers.arxiv_1812_00954.LowerBounds
public import Papers.arxiv_1812_00954.StatePrep
public import Papers.arxiv_1812_00954.BooleanFunc
public import Papers.arxiv_1812_00954.UnitarySynth
public import Papers.arxiv_1812_00954.PurifiedStatePrep
public import Papers.arxiv_1812_00954.LightCone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Purified-State Lower Bound, Case-1 Source Disproofs, and Non-Vacuity Witnesses

This module completes the lower-bound and verification suite for Low, Kliuchnikov, and Schaeffer
(`arXiv:1812.00954`):

## Main results

* `purifiedStatePrep_lower_bound`: `ℓ¹` probability-simplex packing lower bound (`main.tex:373`).
* `theorem2_part1_literal_disproof`: Case-1 disproof of the literal `O(√N)` T-count claim of
  Theorem 2 Part 1 (`main.tex:630`) via arbitrary-ancilla Pauli commutation (`2^n - n - 1 ≤ Γ`).
* `lower_bound_main397_literal_disproof`: Case-1 disproof of the literal `Ω(√(N log N log(1/ε)))`
  claim at `main.tex:397`, via `pureStatePrep_adaptiveLam`.
* `witness_selectSwap_phaseMux_add_nonempty`, `witness_comp_swapNetwork_linearMap_nonempty`,
  `witness_headline_synthesis_nonvacuous`: non-degenerate joint non-vacuity witnesses for headline
  wire bundles and synthesis theorems.
-/

public section

namespace Papers.arxiv_1812_00954

open Cslib.Quantum Matrix Finset Real Complex
open scoped BigOperators

/-! ### 4. Probability-simplex packing and purified state lower bound (`main.tex:373`) -/

/-- **Purified state preparation lower bound (`main.tex:373`)**: if every diagonal `n`-qubit
density matrix `diag(p)` (for probability distributions `p : Fin (2^n) → ℝ`) can be prepared to
trace-distance error `ε > 0` by tracing out `q - n` ancilla/garbage qubits from a `q`-qubit
Clifford+T circuit (`q ≥ n`) of T-count `≤ Γ`, then
`(1 / (8 * ε)) ^ (2^n - 1) ≤ 4^(q * Γ + 2 * q^2 + q)`. -/
theorem purifiedStatePrep_lower_bound {n q Γ : ℕ} (hn : n ≤ q) {ε : ℝ} (hε : 0 < ε)
    (himpl : ∀ p : Fin (2 ^ n) → ℝ, (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
      ∃ C : LayeredCircuit q, C.tCount ≤ Γ ∧
        Cslib.Quantum.traceDistance
          (Cslib.Quantum.partialTraceRight
            ((Cslib.Quantum.pureState (C.eval (ket (fun _ ↦ false)))).submatrix
              (splitFirstEquiv hn) (splitFirstEquiv hn)))
          (Matrix.diagonal fun u : Fin n → Bool ↦
            ((p ⟨bitsToNat u, bitsToNat_lt u⟩ : ℝ) : ℂ)) ≤ ε) :
    (1 / (8 * ε)) ^ (2 ^ n - 1) ≤ (4 ^ (q * Γ + 2 * q ^ 2 + q) : ℝ) := by
  classical
  have hN1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  set d := 2 ^ n - 1
  let L1 := PiLp 1 (fun _ : Fin d ↦ ℝ)
  let : MeasurableSpace L1 := borel L1
  have : BorelSpace L1 := ⟨rfl⟩
  let μ : MeasureTheory.Measure L1 := MeasureTheory.Measure.addHaar
  have hdim : Module.finrank ℝ L1 = d :=
    (WithLp.linearEquiv 1 ℝ (Fin d → ℝ)).finrank_eq.trans (Module.finrank_fin_fun ℝ)
  let Δ : Set L1 := { y : L1 | (∀ i, 0 ≤ y.ofLp i) ∧ ∑ i : Fin d, y.ofLp i ≤ 1 }
  have hΔ_sub : Δ ⊆ Metric.closedBall (0 : L1) 1 := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right,
      PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
    simp only [ENNReal.toReal_one, rpow_one, one_div, inv_one, Real.norm_eq_abs]
    calc ∑ i : Fin d, |y.ofLp i| = ∑ i : Fin d, y.ofLp i :=
          Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hy.1 i)
      _ ≤ 1 := hy.2
  -- Sign reflections cover `closedBall 0 1` by `2^d` isometric images of `Δ`.
  let signFlip (σ : Fin d → Bool) : L1 →ₗ[ℝ] L1 :=
    { toFun := fun y ↦ WithLp.toLp 1 fun i ↦ if σ i then -y.ofLp i else y.ofLp i
      map_add' := fun y₁ y₂ ↦ by
        ext i; dsimp only [L1]
        simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c y ↦ by
        ext i; dsimp only [L1]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  have hdet_abs : ∀ σ : Fin d → Bool, |LinearMap.det (signFlip σ)| = 1 := fun σ ↦ by
    have hcomp : (signFlip σ).comp (signFlip σ) = LinearMap.id := by
      ext y i; simp only [LinearMap.comp_apply, LinearMap.id_apply, signFlip, LinearMap.coe_mk,
        AddHom.coe_mk]; split_ifs <;> ring
    have hsq : LinearMap.det (signFlip σ) ^ 2 = 1 := by
      rw [sq, ← LinearMap.det_comp, hcomp, LinearMap.det_id]
    have habs : |LinearMap.det (signFlip σ)| ^ 2 = 1 := by rw [sq_abs, hsq]
    nlinarith [abs_nonneg (LinearMap.det (signFlip σ))]
  have hcov_ball : Metric.closedBall (0 : L1) 1 ⊆
      ⋃ σ ∈ (Finset.univ : Finset (Fin d → Bool)), (signFlip σ) '' Δ := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right,
      PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)] at hx
    simp only [ENNReal.toReal_one, rpow_one, one_div, inv_one, Real.norm_eq_abs] at hx
    let σ : Fin d → Bool := fun i ↦ decide (x.ofLp i < 0)
    refine Set.mem_iUnion₂.mpr ⟨σ, Finset.mem_univ _, signFlip σ x, ⟨fun i ↦ ?_, ?_⟩, ?_⟩
    · simp only [signFlip, LinearMap.coe_mk, AddHom.coe_mk, σ]
      by_cases h : x.ofLp i < 0 <;> simp [h] <;> linarith
    · calc ∑ i : Fin d, (signFlip σ x).ofLp i = ∑ i : Fin d, |x.ofLp i| :=
            Finset.sum_congr rfl fun i _ ↦ by
              simp only [signFlip, LinearMap.coe_mk, AddHom.coe_mk, σ]
              by_cases h : x.ofLp i < 0
              · simp [h, abs_of_neg h]
              · simp [h, abs_of_nonneg (le_of_not_gt h)]
        _ ≤ 1 := hx
    · ext i; simp only [signFlip, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> ring
  have hpos : 0 < μ (Metric.closedBall (0 : L1) 1) := Metric.measure_closedBall_pos μ 0 zero_lt_one
  have hfin : μ (Metric.closedBall (0 : L1) 1) ≠ ⊤ :=
    (MeasureTheory.measure_closedBall_lt_top (μ := μ)).ne
  have hμΔ_ge : μ (Metric.closedBall (0 : L1) 1) ≤ ((2 ^ d : ℕ) : ENNReal) * μ Δ := by
    calc μ (Metric.closedBall (0 : L1) 1)
        ≤ μ (⋃ σ ∈ (Finset.univ : Finset (Fin d → Bool)), (signFlip σ) '' Δ) :=
            MeasureTheory.measure_mono hcov_ball
      _ ≤ ∑ σ ∈ (Finset.univ : Finset (Fin d → Bool)), μ ((signFlip σ) '' Δ) :=
          MeasureTheory.measure_biUnion_finset_le Finset.univ _
      _ = ∑ σ : Fin d → Bool, μ Δ := Finset.sum_congr rfl fun σ _ ↦ by
          rw [MeasureTheory.Measure.addHaar_image_linearMap, hdet_abs σ,
            ENNReal.ofReal_one, one_mul]
      _ = ((2 ^ d : ℕ) : ENNReal) * μ Δ := by
          simp [Fintype.card_bool, Fintype.card_fin]
  -- Pick a maximal `(4 * ε)`-separated finite subset `P ⊆ Δ`.
  set δ : ℝ := 4 * ε
  have hδ : 0 < δ := by linarith
  set M : ℕ := Nat.ceil (((1 + δ / 4) / (δ / 4)) ^ d)
  have hbound_Δ : ∀ P : Finset L1, (∀ y ∈ P, y ∈ Δ) →
      (∀ y₁ ∈ P, ∀ y₂ ∈ P, y₁ ≠ y₂ → δ < dist y₁ y₂) → P.card ≤ M := by
    intro P hPΔ hPsep
    have hdisj : Set.PairwiseDisjoint (P : Set L1) (fun x ↦ Metric.closedBall x (δ / 4)) := by
      intro x hx y hy hxy
      rw [Function.onFun, Set.disjoint_left]; intro z hzx hzy
      have h3 : dist x y ≤ δ / 2 := by
        calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
          _ = dist z x + dist z y := by rw [dist_comm]
          _ ≤ δ / 4 + δ / 4 :=
              add_le_add (Metric.mem_closedBall.mp hzx) (Metric.mem_closedBall.mp hzy)
          _ = δ / 2 := by ring
      linarith [hPsep x hx y hy hxy]
    have hsub : (⋃ x ∈ P, Metric.closedBall x (δ / 4)) ⊆
        Metric.closedBall (0 : L1) (1 + δ / 4) := by
      intro z hz; simp only [Set.mem_iUnion, Metric.mem_closedBall] at hz ⊢
      obtain ⟨x, hx, hzx⟩ := hz
      have hx1 : dist x 0 ≤ 1 := Metric.mem_closedBall.mp (hΔ_sub (hPΔ x hx))
      linarith [dist_triangle z x 0]
    have hmeas : (P.card : ENNReal) * μ (Metric.closedBall (0 : L1) (δ / 4)) ≤
        μ (Metric.closedBall (0 : L1) (1 + δ / 4)) := by
      calc (P.card : ENNReal) * μ (Metric.closedBall (0 : L1) (δ / 4))
          = ∑ x ∈ P, μ (Metric.closedBall x (δ / 4)) := by
            rw [Finset.sum_congr rfl fun x _ ↦
              MeasureTheory.Measure.addHaar_closedBall_center μ x (δ / 4)]; simp
        _ = μ (⋃ x ∈ P, Metric.closedBall x (δ / 4)) :=
            (MeasureTheory.measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_closedBall)).symm
        _ ≤ μ (Metric.closedBall (0 : L1) (1 + δ / 4)) := MeasureTheory.measure_mono hsub
    rw [MeasureTheory.Measure.addHaar_closedBall' μ 0 (by linarith : 0 ≤ δ / 4),
      MeasureTheory.Measure.addHaar_closedBall' μ 0 (by linarith : 0 ≤ 1 + δ / 4),
      hdim, ← mul_assoc] at hmeas
    have h1 := (ENNReal.mul_le_mul_iff_left hpos.ne' hfin).mp hmeas
    have h2 : ENNReal.ofReal ((P.card : ℝ) * (δ / 4) ^ d) ≤ ENNReal.ofReal ((1 + δ / 4) ^ d) := by
      rwa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have h3 : (P.card : ℝ) * (δ / 4) ^ d ≤ (1 + δ / 4) ^ d :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
    have h4 : (P.card : ℝ) ≤ ((1 + δ / 4) / (δ / 4)) ^ d := by
      rw [div_pow, le_div_iff₀ (pow_pos (by linarith) _)]; exact h3
    exact_mod_cast le_trans h4 (Nat.le_ceil _)
  let valid : ℕ → Prop := fun k ↦
    ∃ P : Finset L1, (∀ y ∈ P, y ∈ Δ) ∧
      (∀ y₁ ∈ P, ∀ y₂ ∈ P, y₁ ≠ y₂ → δ < dist y₁ y₂) ∧ P.card = k
  have hne : (Finset.range (M + 1)).filter (fun k ↦ valid k) |>.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos M), ∅, by simp⟩⟩
  set kMax := ((Finset.range (M + 1)).filter (fun k ↦ valid k)).max' hne
  obtain ⟨P, hPΔ, hPsep, hPcard⟩ := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
  have hcov_Δ : Δ ⊆ ⋃ y ∈ P, Metric.closedBall y δ := by
    intro y hy; simp only [Set.mem_iUnion, Metric.mem_closedBall]
    by_contra hncov; push Not at hncov
    have hy_not : y ∉ P := fun hm ↦ by have := hncov y hm; rw [dist_self] at this; linarith
    have hQ_sub : ∀ x ∈ insert y P, x ∈ Δ := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hxP
      · exact hy
      · exact hPΔ x hxP
    have hQ_sep : ∀ x₁ ∈ insert y P, ∀ x₂ ∈ insert y P, x₁ ≠ x₂ → δ < dist x₁ x₂ := by
      intro x₁ h1 x₂ h2 hne12
      rcases Finset.mem_insert.mp h1 with rfl | h1P <;>
        rcases Finset.mem_insert.mp h2 with rfl | h2P
      · exact absurd rfl hne12
      · exact hncov x₂ h2P
      · rw [dist_comm]; exact hncov x₁ h1P
      · exact hPsep x₁ h1P x₂ h2P hne12
    have hQ_card : (insert y P).card = kMax + 1 := by
      rw [Finset.card_insert_of_notMem hy_not, hPcard]
    have hQ_le : kMax + 1 ≤ M := hQ_card ▸ hbound_Δ (insert y P) hQ_sub hQ_sep
    have hQ_mem : kMax + 1 ∈ (Finset.range (M + 1)).filter (fun k ↦ valid k) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), insert y P, hQ_sub, hQ_sep, hQ_card⟩
    have hle := Finset.le_max' _ _ hQ_mem
    omega
  have hP_lb : (1 / (8 * ε)) ^ d ≤ (P.card : ℝ) := by
    have hmeas : μ (Metric.closedBall (0 : L1) 1) ≤
        ((2 ^ d : ℕ) : ENNReal) * (P.card : ENNReal) * μ (Metric.closedBall (0 : L1) δ) := by
      calc μ (Metric.closedBall (0 : L1) 1)
          ≤ ((2 ^ d : ℕ) : ENNReal) * μ Δ := hμΔ_ge
        _ ≤ ((2 ^ d : ℕ) : ENNReal) * μ (⋃ y ∈ P, Metric.closedBall y δ) := by gcongr
        _ ≤ ((2 ^ d : ℕ) : ENNReal) * ∑ y ∈ P, μ (Metric.closedBall y δ) := by
            gcongr; exact MeasureTheory.measure_biUnion_finset_le P _
        _ = ((2 ^ d : ℕ) : ENNReal) * ((P.card : ENNReal) * μ (Metric.closedBall (0 : L1) δ)) := by
            congr 1
            rw [Finset.sum_congr rfl fun y _ ↦
              MeasureTheory.Measure.addHaar_closedBall_center μ y δ]; simp
        _ = ((2 ^ d : ℕ) : ENNReal) * (P.card : ENNReal) * μ (Metric.closedBall (0 : L1) δ) := by
            rw [mul_assoc]
    rw [MeasureTheory.Measure.addHaar_closedBall' μ 0 hδ.le, hdim, ← mul_assoc] at hmeas
    have h1 : (1 : ENNReal) * μ (Metric.closedBall (0 : L1) 1) ≤
        ((2 ^ d : ℕ) : ENNReal) * (P.card : ENNReal) * ENNReal.ofReal (δ ^ d) *
          μ (Metric.closedBall (0 : L1) 1) := by simpa using hmeas
    have h2 := (ENNReal.mul_le_mul_iff_left hpos.ne' hfin).mp h1
    have h3 : ENNReal.ofReal 1 ≤ ENNReal.ofReal (((2 ^ d : ℕ) : ℝ) * (P.card : ℝ) * δ ^ d) := by
      rw [ENNReal.ofReal_one, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      exact h2
    have h4 : (1 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) * (P.card : ℝ) * δ ^ d :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h3
    have h8 : (1 / (8 * ε)) ^ d * (((2 ^ d : ℕ) : ℝ) * δ ^ d) = 1 := by
      simp only [δ, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; field_simp [hε.ne']; ring
    have hpos8 : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) * δ ^ d := by positivity
    rw [← mul_le_mul_iff_left₀ hpos8]
    calc (1 / (8 * ε)) ^ d * (((2 ^ d : ℕ) : ℝ) * δ ^ d) = 1 := h8
      _ ≤ ((2 ^ d : ℕ) : ℝ) * (P.card : ℝ) * δ ^ d := h4
      _ = (P.card : ℝ) * (((2 ^ d : ℕ) : ℝ) * δ ^ d) := by ring
  -- Embed each `y ∈ Δ` as a probability distribution `toDist y : Fin (2^n) → ℝ`.
  let toDist (y : L1) : Fin (2 ^ n) → ℝ := fun k ↦
    if h : k.1 < d then y.ofLp ⟨k.1, h⟩ else 1 - ∑ i : Fin d, y.ofLp i
  have hdist_nn : ∀ y ∈ P, ∀ k, 0 ≤ toDist y k := fun y hy k ↦ by
    simp only [toDist]; split_ifs with h
    · exact (hPΔ y hy).1 ⟨k.1, h⟩
    · linarith [(hPΔ y hy).2]
  have hdist_sum : ∀ y ∈ P, ∑ k : Fin (2 ^ n), toDist y k = 1 := fun y _ ↦ by
    set lastK : Fin (2 ^ n) := ⟨d, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastK)]
    have hl : toDist y lastK = 1 - ∑ i : Fin d, y.ofLp i := by simp [toDist, lastK]
    have hr : ∑ k ∈ Finset.univ.erase lastK, toDist y k = ∑ i : Fin d, y.ofLp i := by
      refine Finset.sum_bij (fun k hk ↦ ⟨k.1, by
          have hne := (Finset.mem_erase.mp hk).1
          have hval : k.1 ≠ d := fun h ↦ hne (Fin.ext h)
          have := k.2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
        (fun i _ ↦ ⟨⟨i.1, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ by
          have := congrArg Fin.val h; dsimp only [lastK] at this; omega, Finset.mem_univ _⟩,
          Fin.ext rfl⟩)
        (fun k hk ↦ by
          have hlt : k.1 < d := by
            have hne := (Finset.mem_erase.mp hk).1
            have hval : k.1 ≠ d := fun h ↦ hne (Fin.ext h)
            have := k.2; omega
          simp [toDist, hlt])
    rw [hl, hr]; ring
  let pick (y : L1) : LayeredCircuit q :=
    if hy : y ∈ P then (himpl (toDist y) (hdist_nn y hy) (hdist_sum y hy)).choose
    else LayeredCircuit.empty q
  have hdist_y : ∀ y₁ ∈ P, ∀ y₂ ∈ P, y₁ ≠ y₂ → ∀ α : ℂ, ‖α‖ = 1 →
      ((pick y₁).matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) ≠
        α • ((pick y₂).matrix : Matrix _ _ ℂ) := by
    intro y₁ hy₁ y₂ hy₂ hne α hα hmat
    simp only [pick, hy₁, hy₂, ↓reduceDIte] at hmat
    set C₁ := (himpl (toDist y₁) (hdist_nn y₁ hy₁) (hdist_sum y₁ hy₁)).choose
    set C₂ := (himpl (toDist y₂) (hdist_nn y₂ hy₂) (hdist_sum y₂ hy₂)).choose
    have herr₁ := (himpl (toDist y₁) (hdist_nn y₁ hy₁) (hdist_sum y₁ hy₁)).choose_spec.2
    have herr₂ := (himpl (toDist y₂) (hdist_nn y₂ hy₂) (hdist_sum y₂ hy₂)).choose_spec.2
    have hpure_eq : Cslib.Quantum.pureState (C₁.eval (ket (fun _ ↦ false))) =
        Cslib.Quantum.pureState (C₂.eval (ket (fun _ ↦ false))) := by
      have hev : C₁.eval (ket (fun _ ↦ false)) = α • C₂.eval (ket (fun _ ↦ false)) :=
        eval_eq_smul_of_matrix_eq hmat (ket (fun _ ↦ false))
      ext u v
      simp only [hev, Cslib.Quantum.pureState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        star_mul]
      have hα1 : α * star α = 1 := by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα]; norm_num
      calc α * (C₂.eval (ket fun _ ↦ false)).ofLp u *
            (star ((C₂.eval (ket fun _ ↦ false)).ofLp v) * star α)
          = (α * star α) * ((C₂.eval (ket fun _ ↦ false)).ofLp u *
              star ((C₂.eval (ket fun _ ↦ false)).ofLp v)) := by ring
        _ = _ := by rw [hα1, one_mul]
    set D₁ := Matrix.diagonal fun u : Fin n → Bool ↦
      ((toDist y₁ ⟨bitsToNat u, bitsToNat_lt u⟩ : ℝ) : ℂ)
    set D₂ := Matrix.diagonal fun u : Fin n → Bool ↦
      ((toDist y₂ ⟨bitsToNat u, bitsToNat_lt u⟩ : ℝ) : ℂ)
    have htd_le : Cslib.Quantum.traceDistance D₁ D₂ ≤ 2 * ε := by
      calc Cslib.Quantum.traceDistance D₁ D₂
          ≤ Cslib.Quantum.traceDistance D₁
              (Cslib.Quantum.partialTraceRight
                ((Cslib.Quantum.pureState (C₁.eval (ket (fun _ ↦ false)))).submatrix
                  (splitFirstEquiv hn) (splitFirstEquiv hn))) +
            Cslib.Quantum.traceDistance
              (Cslib.Quantum.partialTraceRight
                ((Cslib.Quantum.pureState (C₁.eval (ket (fun _ ↦ false)))).submatrix
                  (splitFirstEquiv hn) (splitFirstEquiv hn))) D₂ :=
            Cslib.Quantum.traceDistance_triangle _ _ _
        _ ≤ ε + ε := add_le_add
              (by rw [traceDistance_symm]; exact herr₁)
              (by rw [hpure_eq]; exact herr₂)
        _ = 2 * ε := by ring
    have htd_ge : (1 / 2 : ℝ) * dist y₁ y₂ ≤ Cslib.Quantum.traceDistance D₁ D₂ := by
      rw [traceDistance_diagonal, dist_eq_norm,
        PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
      dsimp only [L1]
      simp only [ENNReal.toReal_one, rpow_one, one_div, inv_one, Real.norm_eq_abs, WithLp.ofLp_sub,
        Pi.sub_apply]
      have hsum_ge : ∑ i : Fin d, |y₁.ofLp i - y₂.ofLp i| ≤
          ∑ u : Fin n → Bool,
            |toDist y₁ ⟨bitsToNat u, bitsToNat_lt u⟩ -
              toDist y₂ ⟨bitsToNat u, bitsToNat_lt u⟩| := by
        calc ∑ i : Fin d, |y₁.ofLp i - y₂.ofLp i|
            = ∑ i : Fin d,
                |toDist y₁ ⟨bitsToNat (spNatToBits n i.1), bitsToNat_lt _⟩ -
                  toDist y₂ ⟨bitsToNat (spNatToBits n i.1), bitsToNat_lt _⟩| := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hbi : bitsToNat (spNatToBits n i.1) = i.1 :=
                bitsToNat_spNatToBits (by have := i.2; omega)
              simp [toDist, hbi, i.2]
          _ = ∑ u ∈ Finset.univ.image (fun i : Fin d ↦ spNatToBits n i.1),
                |toDist y₁ ⟨bitsToNat u, bitsToNat_lt u⟩ -
                  toDist y₂ ⟨bitsToNat u, bitsToNat_lt u⟩| := by
              rw [Finset.sum_image]
              intro i₁ _ i₂ _ h
              dsimp only at h
              have h1 := bitsToNat_spNatToBits (b := n) (k := i₁.1) (by have := i₁.2; omega)
              have h2 := bitsToNat_spNatToBits (b := n) (k := i₂.1) (by have := i₂.2; omega)
              exact Fin.ext (by rw [← h1, ← h2, h])
          _ ≤ ∑ u : Fin n → Bool,
                |toDist y₁ ⟨bitsToNat u, bitsToNat_lt u⟩ -
                  toDist y₂ ⟨bitsToNat u, bitsToNat_lt u⟩| :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
      linarith
    have hgt := hPsep y₁ hy₁ y₂ hy₂ hne
    linarith
  have hinj : Set.InjOn pick P := fun y₁ hy₁ y₂ hy₂ h ↦ by
    by_contra hne; exact hdist_y y₁ hy₁ y₂ hy₂ hne 1 (by norm_num) (by rw [h, one_smul])
  let S : Finset (LayeredCircuit q) := P.image pick
  have hS_bound := unique_cliffordT_circuits_card_le S
    (fun c hc ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
      simp only [pick, hy, ↓reduceDIte]
      exact (himpl (toDist y) (hdist_nn y hy) (hdist_sum y hy)).choose_spec.1)
    (fun c₁ hc₁ c₂ hc₂ hne α hα ↦ by
      obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hc₁
      obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hc₂
      exact hdist_y y₁ hy₁ y₂ hy₂ (fun h ↦ hne (h ▸ rfl)) α hα)
  rw [Finset.card_image_of_injOn hinj] at hS_bound
  have hcast : (P.card : ℝ) ≤ (4 ^ (q * Γ + 2 * q ^ 2 + q) : ℝ) := by exact_mod_cast hS_bound
  exact le_trans hP_lb hcast

/-! ### 5. Case-1 Disproof #1: Literal Theorem 2 Part 1 (`main.tex:630`) -/

/-- **Case-1 Disproof of literal Theorem 2, Part 1 (`main.tex:630`)**: the literal `O(√N)` T-count
claim (omitting the `√b` factor) is false as stated for every constant `K : ℕ`. Taking `b = 2^n`
and the indicator function `f(x)_i = [bitsToNat x = i]`, arbitrary-ancilla Pauli commutation on
`cliffordT_canonical_form` shows EVERY Clifford+T circuit implementing `f` (with arbitrary
`dAnc` clean or dirty ancillas!) satisfies `2^n ≤ C.tCount + n + 1`, refuting
`C.tCount ≤ K * Nat.sqrt (2^n)` for `n = 2 * (K + 4)`. -/
theorem theorem2_part1_literal_disproof (K : ℕ) :
    ∃ (n b : ℕ) (f : (Fin n → Bool) → (Fin b → Bool)),
      1 ≤ n ∧ 1 ≤ b ∧
      ∀ (dAnc : ℕ) (C : LayeredCircuit (n + b + dAnc)),
        (∀ x : Fin (n + b + dAnc) → Bool,
          C.eval (ket x) = ket (fun w ↦
            if h : n ≤ w.1 ∧ w.1 < n + b then
              x w ^^ f (fun j : Fin n ↦ x ⟨j.1, by omega⟩) ⟨w.1 - n, by omega⟩
            else x w)) →
        K * Nat.sqrt (2 ^ n) < C.tCount := by
  classical
  set m : ℕ := K + 4
  set n : ℕ := 2 * m
  set b : ℕ := 2 ^ n
  let f : (Fin n → Bool) → (Fin b → Bool) := fun x i ↦ decide (bitsToNat x = i.1)
  have h1n : 1 ≤ n := by omega
  have h1b : 1 ≤ b := Nat.one_le_pow n 2 (by norm_num)
  refine ⟨n, b, f, h1n, h1b, fun dAnc C hC ↦ ?_⟩
  let q : ℕ := n + b + dAnc
  set Γ : ℕ := C.tCount
  obtain ⟨ph, G, ps, hph, hG, hCeq⟩ := cliffordT_canonical_form C le_rfl
  have hGU : G * Gᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hG.1
  have hUG : Gᴴ * G = 1 := Matrix.mem_unitaryGroup_iff'.mp hG.1
  -- Pull `G` past each `pauliRotPi8` to get `C.matrix = ph • (R * G)` where `R = ∏ R_j`.
  let qPair (j : Fin Γ) : Bool × (Fin q → Bool) × (Fin q → Bool) :=
    let h := hG.2 (ps j).1 (ps j).2
    (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose)
  have hqSpec : ∀ j : Fin Γ,
      G * hermPauli (ps j).1 (ps j).2 * Gᴴ =
        (if (qPair j).1 then (-1 : ℂ) else 1) • hermPauli (qPair j).2.1 (qPair j).2.2 := fun j ↦
    (hG.2 (ps j).1 (ps j).2).choose_spec.choose_spec.choose_spec
  let rotG (j : Fin Γ) : Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
    G * pauliRotPi8 (ps j).1 (ps j).2 * Gᴴ
  set R : Matrix (Fin q → Bool) (Fin q → Bool) ℂ := (List.ofFn rotG).prod
  have hCRG : (C.matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) = ph • (R * G) := by
    have hprod_conj : ∀ l : List (Matrix (Fin q → Bool) (Fin q → Bool) ℂ),
        G * l.prod = (l.map fun M ↦ G * M * Gᴴ).prod * G := by
      intro l; induction l with
      | nil => simp
      | cons M ms ih =>
        simp only [List.prod_cons, List.map_cons]
        calc G * (M * ms.prod)
            = (G * M) * (1 * ms.prod) := by rw [Matrix.one_mul, Matrix.mul_assoc]
          _ = (G * M) * ((Gᴴ * G) * ms.prod) := by rw [hUG]
          _ = (G * M * Gᴴ) * (G * ms.prod) := by simp only [Matrix.mul_assoc]
          _ = (G * M * Gᴴ) * ((ms.map fun M ↦ G * M * Gᴴ).prod * G) := by rw [ih]
          _ = (G * M * Gᴴ) * (ms.map fun M ↦ G * M * Gᴴ).prod * G := by
              simp only [Matrix.mul_assoc]
    rw [hCeq, hprod_conj]
    have hmap : (List.ofFn fun j : Fin Γ ↦ pauliRotPi8 (ps j).1 (ps j).2).map
        (fun M ↦ G * M * Gᴴ) = List.ofFn rotG := by
      rw [List.map_ofFn]; rfl
    rw [hmap]
  have hR_unitary : Rᴴ * R = 1 := by
    have hph_ne : ph ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hph; norm_num at hph
    have hph_inv : ph⁻¹ * star ph⁻¹ = 1 := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_inv, hph]; norm_num
    have hR_eq : R = ph⁻¹ • ((C.matrix : Matrix _ _ ℂ) * Gᴴ) := by
      rw [hCRG, Matrix.smul_mul, Matrix.mul_assoc, hGU, Matrix.mul_one, smul_smul,
        inv_mul_cancel₀ hph_ne, one_smul]
    have hCU : (C.matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)ᴴ *
        (C.matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp C.matrix.2
    rw [hR_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show star ph⁻¹ * ph⁻¹ = 1 by rw [mul_comm]; exact hph_inv, one_smul]
    calc G * (C.matrix : Matrix _ _ ℂ)ᴴ * ((C.matrix : Matrix _ _ ℂ) * Gᴴ)
        = G * (((C.matrix : Matrix _ _ ℂ)ᴴ * (C.matrix : Matrix _ _ ℂ)) * Gᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = G * Gᴴ := by rw [hCU, Matrix.one_mul]
      _ = 1 := hGU
  -- Define output `Z`-Pauli `Z_c` and its commutation signature `commVec c : Fin Γ → Bool`.
  let bExt (c : Fin b → Bool) : Fin q → Bool := fun w ↦
    if h : n ≤ w.1 ∧ w.1 < n + b then c ⟨w.1 - n, by omega⟩ else false
  let Zc (c : Fin b → Bool) : Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
    hermPauli (fun _ ↦ false) (bExt c)
  let commVec (c : Fin b → Bool) : Fin Γ → Bool := fun j ↦
    pauliAnticomm (fun _ ↦ false) (bExt c) (qPair j).2.1 (qPair j).2.2
  have hcomm_xor : ∀ c₁ c₂, commVec (boolXor c₁ c₂) = boolXor (commVec c₁) (commVec c₂) := by
    intro c₁ c₂; funext j
    have hbExt_xor : bExt (boolXor c₁ c₂) = boolXor (bExt c₁) (bExt c₂) := by
      funext w; simp only [bExt, boolXor_apply]; split_ifs <;> simp
    have hdot_zero : ∀ u : Fin q → Bool, boolDot (fun _ : Fin q ↦ false) u = 0 := fun u ↦ by
      exact boolDot_false_left u
    have hdot_xor : (boolDot (qPair j).2.1 (boolXor (bExt c₁) (bExt c₂))) % 2 =
        (boolDot (qPair j).2.1 (bExt c₁) + boolDot (qPair j).2.1 (bExt c₂)) % 2 := by
      have hpow : (-1 : ℂ) ^ boolDot (qPair j).2.1 (boolXor (bExt c₁) (bExt c₂)) =
          (-1 : ℂ) ^ (boolDot (qPair j).2.1 (bExt c₁) + boolDot (qPair j).2.1 (bExt c₂)) := by
        rw [neg_one_pow_boolDot_xor_right, pow_add]
      by_contra hne
      have h1 : (boolDot (qPair j).2.1 (boolXor (bExt c₁) (bExt c₂))) % 2 = 0 ∨
          (boolDot (qPair j).2.1 (boolXor (bExt c₁) (bExt c₂))) % 2 = 1 :=
        Nat.mod_two_eq_zero_or_one _
      have h2 : (boolDot (qPair j).2.1 (bExt c₁) + boolDot (qPair j).2.1 (bExt c₂)) % 2 = 0 ∨
          (boolDot (qPair j).2.1 (bExt c₁) + boolDot (qPair j).2.1 (bExt c₂)) % 2 = 1 :=
        Nat.mod_two_eq_zero_or_one _
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact hne (h1.trans h2.symm)
      · rw [(Nat.even_iff.mpr h1).neg_one_pow, (Nat.odd_iff.mpr h2).neg_one_pow] at hpow
        norm_num at hpow
      · rw [(Nat.odd_iff.mpr h1).neg_one_pow, (Nat.even_iff.mpr h2).neg_one_pow] at hpow
        norm_num at hpow
      · exact hne (h1.trans h2.symm)
    simp only [commVec, boolXor_apply, pauliAnticomm_eq_decide, hbExt_xor, hdot_zero, zero_add,
      boolDot_comm (bExt _), hdot_xor]
    rcases Nat.mod_two_eq_zero_or_one (boolDot (qPair j).2.1 (bExt c₁)) with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (boolDot (qPair j).2.1 (bExt c₂)) with h2 | h2
    · have : (boolDot (qPair j).2.1 (bExt c₁) + boolDot (qPair j).2.1 (bExt c₂)) % 2 = 0 := by omega
      simp [this, h1, h2]
    · have : (boolDot (qPair j).2.1 (bExt c₁) + boolDot (qPair j).2.1 (bExt c₂)) % 2 = 1 := by omega
      simp [this, h1, h2]
    · have : (boolDot (qPair j).2.1 (bExt c₁) + boolDot (qPair j).2.1 (bExt c₂)) % 2 = 1 := by omega
      simp [this, h1, h2]
    · have : (boolDot (qPair j).2.1 (bExt c₁) + boolDot (qPair j).2.1 (bExt c₂)) % 2 = 0 := by omega
      simp [this, h1, h2]
  -- If `commVec c = 0`, then `Zc c` commutes with `R`, forcing `c` to be affine on `{0,1}^n`!
  let isAffine (c : Fin b → Bool) : Prop :=
    ∃ (c₀ : Bool) (s : Fin n → Bool), ∀ x : Fin n → Bool,
      c ⟨bitsToNat x, bitsToNat_lt x⟩ = xor c₀ (decide (boolDot x s % 2 = 1))
  have hker_aff : ∀ c : Fin b → Bool, commVec c = (fun _ ↦ false) → isAffine c := by
    intro c hcomm0
    have hZcR : Zc c * R = R * Zc c := by
      have hstep : ∀ j : Fin Γ, Zc c * rotG j = rotG j * Zc c := fun j ↦ by
        have hc0 : pauliAnticomm (fun _ ↦ false) (bExt c) (qPair j).2.1 (qPair j).2.2 = false :=
          congrFun hcomm0 j
        have hPcomm : Zc c * hermPauli (qPair j).2.1 (qPair j).2.2 =
            hermPauli (qPair j).2.1 (qPair j).2.2 * Zc c := hermPauli_comm_of_false hc0
        have hrot : rotG j = (Real.cos (π / 8) : ℂ) • 1 -
            ((Complex.I * Real.sin (π / 8)) * (if (qPair j).1 then (-1 : ℂ) else 1)) •
              hermPauli (qPair j).2.1 (qPair j).2.2 := by
          simp only [rotG, pauliRotPi8_eq_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_one, hGU, hqSpec j, smul_smul]
        rw [hrot, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hPcomm]
      have hlist_comm : ∀ l : List (Matrix (Fin q → Bool) (Fin q → Bool) ℂ),
          (∀ M ∈ l, Zc c * M = M * Zc c) → Zc c * l.prod = l.prod * Zc c := by
        intro l hl; induction l with
        | nil => simp
        | cons M ms ih =>
          simp only [List.prod_cons]
          rw [← Matrix.mul_assoc, hl M (List.mem_cons_self ..), Matrix.mul_assoc,
            ih fun M' hM' ↦ hl M' (List.mem_cons_of_mem _ hM'), ← Matrix.mul_assoc]
      exact hlist_comm _ fun M hM ↦ by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hM; exact hstep j
    let inX (x : Fin n → Bool) : Fin q → Bool :=
      fun w ↦ if h : w.1 < n then x ⟨w.1, h⟩ else false
    let ψx (x : Fin n → Bool) : (Fin q → Bool) → ℂ := G *ᵥ (ket (inX x)).ofLp
    have hZc_eig : ∀ x : Fin n → Bool,
        Zc c *ᵥ ψx x = ((-1 : ℂ) ^ if c ⟨bitsToNat x, bitsToNat_lt x⟩ then 1 else 0) • ψx x := by
      intro x
      let outX : Fin q → Bool := fun w ↦
        if h : n ≤ w.1 ∧ w.1 < n + b then f x ⟨w.1 - n, by omega⟩
        else if h' : w.1 < n then x ⟨w.1, h'⟩ else false
      have hCx : (C.matrix : Matrix _ _ ℂ) *ᵥ (ket (inX x)).ofLp = (ket outX).ofLp := by
        have h1 := hC (inX x)
        have h2 : (fun w : Fin q ↦
            if h : n ≤ w.1 ∧ w.1 < n + b then
              inX x w ^^ f (fun j : Fin n ↦ inX x ⟨j.1, by omega⟩) ⟨w.1 - n, by omega⟩
            else inX x w) = outX := by
          funext w
          by_cases h1 : n ≤ w.1 ∧ w.1 < n + b
          · have hnl : ¬(w.1 < n) := by omega
            simp [outX, inX, h1, hnl]
          · simp [outX, inX, h1]
        rw [h2] at h1
        rw [← eval_ket_ofLp C (inX x)]
        exact congrArg WithLp.ofLp h1
      have hZc_ket : Zc c *ᵥ (ket outX).ofLp =
          ((-1 : ℂ) ^ if c ⟨bitsToNat x, bitsToNat_lt x⟩ then 1 else 0) • (ket outX).ofLp := by
        have hdot : boolDot (bExt c) outX = if c ⟨bitsToNat x, bitsToNat_lt x⟩ then 1 else 0 := by
          simp only [boolDot_eq_sum]
          set target : Fin q := ⟨n + bitsToNat x, by have := bitsToNat_lt x; omega⟩
          rw [Finset.sum_eq_single target]
          · have h1 : n ≤ target.1 ∧ target.1 < n + b := by
              simp only [target]; have := bitsToNat_lt x; omega
            have hsub : (⟨target.1 - n, by omega⟩ : Fin b) = ⟨bitsToNat x, bitsToNat_lt x⟩ :=
              Fin.ext (by dsimp only [target]; omega)
            have htn : bitsToNat x = target.1 - n := by dsimp only [target]; omega
            simp [bExt, outX, h1, hsub, f, htn]
          · intro w _ hw
            by_cases h1 : n ≤ w.1 ∧ w.1 < n + b
            · have hne : bitsToNat x ≠ w.1 - n := fun h ↦
                hw (Fin.ext (by dsimp only [target]; omega))
              simp [bExt, outX, h1, f, hne]
            · simp [bExt, h1]
          · intro h; exact (h (Finset.mem_univ _)).elim
        ext u
        simp only [Zc, Matrix.mulVec, dotProduct, hermPauli_apply, boolXor_false_right,
          Pi.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_zero, mul_one,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hd0 : boolDot (q := q) (fun _ ↦ false) (bExt c) = 0 := boolDot_false_left _
        rw [hd0, pow_zero, one_mul]
        by_cases hu : u = outX
        · subst hu; simp [hdot]
        · simp [hu, Ne.symm hu]
      have hph_ne : ph ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hph; norm_num at hph
      have hR_mul : R *ᵥ (Zc c *ᵥ ψx x) =
          R *ᵥ (((-1 : ℂ) ^ if c ⟨bitsToNat x, bitsToNat_lt x⟩ then 1 else 0) • ψx x) := by
        have h1 : ph • (R *ᵥ (Zc c *ᵥ ψx x)) =
            ph • (R *ᵥ (((-1 : ℂ) ^ if c ⟨bitsToNat x, bitsToNat_lt x⟩ then 1 else 0) • ψx x)) := by
          calc ph • (R *ᵥ (Zc c *ᵥ ψx x))
              = ph • ((R * Zc c) *ᵥ ψx x) := by rw [Matrix.mulVec_mulVec]
            _ = ph • ((Zc c * R) *ᵥ ψx x) := by rw [hZcR]
            _ = Zc c *ᵥ (ph • (R *ᵥ ψx x)) := by
                rw [← Matrix.mulVec_mulVec, Matrix.mulVec_smul]
            _ = Zc c *ᵥ ((ph • (R * G)) *ᵥ (ket (inX x)).ofLp) := by
                rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec]
            _ = Zc c *ᵥ (ket outX).ofLp := by rw [← hCRG, hCx]
            _ = ((-1 : ℂ) ^ if c ⟨bitsToNat x, bitsToNat_lt x⟩ then 1 else 0) • (ket outX).ofLp :=
                hZc_ket
            _ = ((-1 : ℂ) ^ if c ⟨bitsToNat x, bitsToNat_lt x⟩ then 1 else 0) •
                  ((ph • (R * G)) *ᵥ (ket (inX x)).ofLp) := by rw [← hCx, hCRG]
            _ = ph • (R *ᵥ (((-1 : ℂ) ^ if c ⟨bitsToNat x, bitsToNat_lt x⟩ then 1 else 0) •
                  ψx x)) := by
                rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, smul_comm]
        exact smul_right_injective _ hph_ne h1
      calc Zc c *ᵥ ψx x = (Rᴴ * R) *ᵥ (Zc c *ᵥ ψx x) := by rw [hR_unitary, Matrix.one_mulVec]
        _ = Rᴴ *ᵥ (R *ᵥ (Zc c *ᵥ ψx x)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = Rᴴ *ᵥ (R *ᵥ (((-1 : ℂ) ^ if c ⟨bitsToNat x, bitsToNat_lt x⟩ then 1 else 0) • ψx x)) :=
            by rw [hR_mul]
        _ = (Rᴴ * R) *ᵥ (((-1 : ℂ) ^ if c ⟨bitsToNat x, bitsToNat_lt x⟩ then 1 else 0) • ψx x) :=
            Matrix.mulVec_mulVec _ _ _
        _ = _ := by rw [hR_unitary, Matrix.one_mulVec]
    -- Conjugated input Pauli-X images `X'_k = G * pauliX k * Gᴴ`.
    let xPair (k : Fin n) : Bool × (Fin q → Bool) × (Fin q → Bool) :=
      let h := hG.2 (boolSingle ⟨k.1, by omega⟩) (fun _ ↦ false)
      (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose)
    let s : Fin n → Bool := fun k ↦
      pauliAnticomm (fun _ ↦ false) (bExt c) (xPair k).2.1 (xPair k).2.2
    have hstep_x : ∀ (x : Fin n → Bool) (k : Fin n),
        ((-1 : ℂ) ^ if c ⟨bitsToNat (Function.update x k (!x k)), bitsToNat_lt _⟩ then 1 else 0) =
          ((-1 : ℂ) ^ if s k then 1 else 0) *
          ((-1 : ℂ) ^ if c ⟨bitsToNat x, bitsToNat_lt x⟩ then 1 else 0) := by
      intro x k
      let Xk := G * pauliX ⟨k.1, by omega⟩ * Gᴴ
      have hXk_spec : Xk = (if (xPair k).1 then (-1 : ℂ) else 1) •
          hermPauli (xPair k).2.1 (xPair k).2.2 :=
        (hG.2 (boolSingle ⟨k.1, by omega⟩) (fun _ ↦ false)).choose_spec.choose_spec.choose_spec
      have hcomm_k : Zc c * Xk = ((-1 : ℂ) ^ if s k then 1 else 0) • (Xk * Zc c) := by
        rw [hXk_spec, Matrix.mul_smul, Matrix.smul_mul]
        cases hsk : s k
        · simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, one_smul]
          rw [hermPauli_comm_of_false hsk]
        · simp only [↓reduceIte, pow_one, neg_one_smul, ← smul_neg]
          rw [hermPauli_anticomm_of_true hsk]
      have hψ_flip : ψx (Function.update x k (!x k)) = Xk *ᵥ ψx x := by
        have hpx : pauliX ⟨k.1, by omega⟩ *ᵥ (ket (inX x)).ofLp =
            (ket (inX (Function.update x k (!x k)))).ofLp := by
          ext u
          simp only [pauliX_eq_hermPauli, Matrix.mulVec, dotProduct, hermPauli_apply, ket_apply,
            mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hd0 : boolDot (boolSingle (⟨k.1, by omega⟩ : Fin q)) (fun _ ↦ false) = 0 :=
            boolDot_false_right _
          have hd1 : boolDot (q := q) (fun _ ↦ false) u = 0 := boolDot_false_left _
          rw [hd0, hd1, pow_zero, pow_zero, mul_one]
          have hiff : (u = inX (Function.update x k (!x k))) ↔
              inX x = boolXor u (boolSingle ⟨k.1, by omega⟩) := by
            constructor
            · rintro rfl; funext w
              by_cases hw : w = ⟨k.1, by omega⟩
              · subst hw; simp [inX, boolXor_apply, boolSingle_apply, k.2]
              · have hwk : ∀ h : w.1 < n, (⟨w.1, h⟩ : Fin n) ≠ k := fun h heq ↦
                  hw (Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq))
                by_cases hlt : w.1 < n <;> simp [inX, boolXor_apply, boolSingle_apply, hw, hlt, hwk]
            · intro h; funext w
              have hw := congrFun h w
              by_cases hwk : w = ⟨k.1, by omega⟩
              · subst hwk
                simp only [inX, boolXor_apply, boolSingle_apply, k.2, ↓reduceDIte,
                  Function.update_self] at hw ⊢
                cases hu : u ⟨k.1, by omega⟩ <;> cases hx : x k <;> simp [hu, hx] at hw ⊢
              · by_cases hlt : w.1 < n
                · have hne : (⟨w.1, hlt⟩ : Fin n) ≠ k := fun he ↦
                    hwk (Fin.ext (congrArg (Fin.val : Fin n → ℕ) he))
                  simpa [inX, boolXor_apply, boolSingle_apply, hwk, hlt, hne] using hw.symm
                · simpa [inX, boolXor_apply, boolSingle_apply, hwk, hlt] using hw.symm
          rw [if_congr hiff rfl rfl]
        simp only [ψx, Xk]
        rw [← hpx, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (G * pauliX _),
          hUG, Matrix.mul_one]
      have hψ_ne : ψx (Function.update x k (!x k)) ≠ 0 := fun h0 ↦ by
        have hket : (ket (inX (Function.update x k (!x k)))).ofLp = 0 := by
          calc (ket (inX (Function.update x k (!x k)))).ofLp
              = (Gᴴ * G) *ᵥ (ket (inX (Function.update x k (!x k)))).ofLp := by
                  rw [hUG, Matrix.one_mulVec]
            _ = Gᴴ *ᵥ ψx (Function.update x k (!x k)) := (Matrix.mulVec_mulVec _ _ _).symm
            _ = 0 := by rw [h0, Matrix.mulVec_zero]
        have h1 := congrFun hket (inX (Function.update x k (!x k)))
        simp [ket_apply] at h1
      have hcomb : ((-1 : ℂ) ^ if c ⟨bitsToNat (Function.update x k (!x k)), bitsToNat_lt _⟩
            then 1 else 0) • ψx (Function.update x k (!x k)) =
          (((-1 : ℂ) ^ if s k then 1 else 0) *
            ((-1 : ℂ) ^ if c ⟨bitsToNat x, bitsToNat_lt x⟩ then 1 else 0)) •
            ψx (Function.update x k (!x k)) := by
        calc ((-1 : ℂ) ^ if c ⟨bitsToNat (Function.update x k (!x k)), bitsToNat_lt _⟩
                then 1 else 0) • ψx (Function.update x k (!x k))
            = Zc c *ᵥ ψx (Function.update x k (!x k)) := (hZc_eig _).symm
          _ = (Zc c * Xk) *ᵥ ψx x := by rw [hψ_flip, Matrix.mulVec_mulVec]
          _ = ((-1 : ℂ) ^ if s k then 1 else 0) • (Xk *ᵥ (Zc c *ᵥ ψx x)) := by
              rw [hcomm_k, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec (ψx x) Xk (Zc c)]
          _ = _ := by rw [hZc_eig x, Matrix.mulVec_smul, ← hψ_flip, smul_smul]
      exact smul_left_injective ℂ hψ_ne hcomb
    -- Induct on Hamming weight of `x` to recover `c(x) = c(0) ⊕ (x · s mod 2)`.
    refine ⟨c ⟨0, h1b⟩, s, fun x ↦ ?_⟩
    have hpow_x : ∀ (r : ℕ) (x : Fin n → Bool),
        (Finset.univ.filter fun k : Fin n ↦ x k = true).card = r →
        ((-1 : ℂ) ^ if c ⟨bitsToNat x, bitsToNat_lt x⟩ then 1 else 0) =
          ((-1 : ℂ) ^ if c ⟨0, h1b⟩ then 1 else 0) * (-1 : ℂ) ^ boolDot x s := by
      intro r; induction r with
      | zero =>
        intro x hx
        have hx0 : x = fun _ ↦ false := funext fun k ↦ by
          by_contra h; have h1 : x k = true := Bool.eq_true_of_not_eq_false h
          have : k ∈ Finset.univ.filter (fun k : Fin n ↦ x k = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
          rw [Finset.card_eq_zero.mp hx] at this; exact Finset.notMem_empty _ this
        subst hx0
        have hb0 : bitsToNat (fun _ : Fin n ↦ false) = 0 := by simp [bitsToNat_eq_sum]
        have hd0 : boolDot (fun _ : Fin n ↦ false) s = 0 := boolDot_false_left s
        simp only [hb0, hd0, pow_zero, mul_one]
      | succ r ih =>
        intro x hx
        obtain ⟨k, hk⟩ := Finset.card_pos.mp (by rw [hx]; exact Nat.succ_pos r)
        have hxk : x k = true := (Finset.mem_filter.mp hk).2
        let x' := Function.update x k false
        have hx'_card : (Finset.univ.filter fun j : Fin n ↦ x' j = true).card = r := by
          have hset : (Finset.univ.filter fun j : Fin n ↦ x' j = true) =
              (Finset.univ.filter fun j : Fin n ↦ x j = true).erase k := by
            ext j; by_cases hjk : j = k
            · subst hjk; simp [x']
            · simp [x', hjk]
          rw [hset, Finset.card_erase_of_mem hk]; omega
        have hx_eq : Function.update x' k (!x' k) = x := by
          funext j; by_cases hjk : j = k
          · subst hjk; simp [x', hxk]
          · simp [x', hjk]
        have hstep := hstep_x x' k
        rw [hx_eq] at hstep
        have hdot_step : boolDot x s = boolDot x' s + if s k then 1 else 0 := by
          simp only [boolDot_eq_sum]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          have hrest : ∑ j ∈ Finset.univ.erase k, (if x j && s j then 1 else 0) =
              ∑ j ∈ Finset.univ.erase k, (if x' j && s j then 1 else 0) :=
            Finset.sum_congr rfl fun j hj ↦ by
              simp [x', Function.update_of_ne (Finset.mem_erase.mp hj).1]
          rw [hrest]; simp [x', hxk]; omega
        rw [hstep, ih x' hx'_card, hdot_step, pow_add]; ring
    have heq := hpow_x _ x rfl
    rcases Nat.mod_two_eq_zero_or_one (boolDot x s) with hm | hm
    · rw [(Nat.even_iff.mpr hm).neg_one_pow, mul_one] at heq
      simp only [hm, zero_ne_one, decide_false, Bool.xor_false]
      cases hcx : c ⟨bitsToNat x, bitsToNat_lt x⟩ <;> cases hc0 : c ⟨0, h1b⟩
      · rfl
      · rw [hcx, hc0] at heq; norm_num at heq
      · rw [hcx, hc0] at heq; norm_num at heq
      · rfl
    · rw [(Nat.odd_iff.mpr hm).neg_one_pow] at heq
      simp only [hm, decide_true]
      cases hcx : c ⟨bitsToNat x, bitsToNat_lt x⟩ <;> cases hc0 : c ⟨0, h1b⟩
      · rw [hcx, hc0] at heq; norm_num at heq
      · rfl
      · rfl
      · rw [hcx, hc0] at heq; norm_num at heq
  -- Fiber-counting: every fiber of `commVec` has size `≤ 2^(n + 1)`, so `2^(2^n) ≤ 2^(Γ + n + 1)`.
  have haff_card : (Finset.univ.filter fun c : Fin b → Bool ↦ isAffine c).card ≤ 2 ^ (n + 1) := by
    let mkAff : Bool × (Fin n → Bool) → (Fin b → Bool) := fun p i ↦
      xor p.1 (decide (boolDot (spNatToBits n i.1) p.2 % 2 = 1))
    have hsub : Finset.univ.filter (fun c : Fin b → Bool ↦ isAffine c) ⊆
        Finset.univ.image mkAff := by
      intro c hc
      obtain ⟨c₀, s, hcs⟩ := (Finset.mem_filter.mp hc).2
      refine Finset.mem_image.mpr ⟨(c₀, s), Finset.mem_univ _, funext fun i ↦ ?_⟩
      have hbi : (⟨bitsToNat (spNatToBits n i.1), bitsToNat_lt _⟩ : Fin b) = i :=
        Fin.ext (bitsToNat_spNatToBits i.2)
      simpa only [mkAff, hbi] using (hcs (spNatToBits n i.1)).symm
    calc (Finset.univ.filter fun c : Fin b → Bool ↦ isAffine c).card
        ≤ (Finset.univ.image mkAff).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Bool × (Fin n → Bool))).card := Finset.card_image_le
      _ = 2 ^ (n + 1) := by simp [pow_succ']
  have hfib : ∀ v : Fin Γ → Bool,
      (Finset.univ.filter fun c : Fin b → Bool ↦ commVec c = v).card ≤ 2 ^ (n + 1) := by
    intro v
    by_cases hne : (Finset.univ.filter fun c : Fin b → Bool ↦ commVec c = v).Nonempty
    · obtain ⟨c₀, hc₀⟩ := hne
      have hc₀v : commVec c₀ = v := (Finset.mem_filter.mp hc₀).2
      let shift (c : Fin b → Bool) : Fin b → Bool := boolXor c c₀
      have hshift_inj : Function.Injective shift := fun c₁ c₂ h ↦ funext fun i ↦ by
        have hi := congrFun h i; simp only [shift, boolXor_apply] at hi
        cases h1 : c₁ i <;> cases h2 : c₂ i <;> cases h0 : c₀ i <;> simp [h1, h2, h0] at hi ⊢
      have hsub : (Finset.univ.filter fun c ↦ commVec c = v).image shift ⊆
          Finset.univ.filter fun c ↦ isAffine c := by
        intro d hd
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
        have hcv : commVec c = v := (Finset.mem_filter.mp hc).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hker_aff (shift c) ?_⟩
        rw [hcomm_xor, hcv, hc₀v, boolXor_self]
      calc (Finset.univ.filter fun c ↦ commVec c = v).card
          = ((Finset.univ.filter fun c ↦ commVec c = v).image shift).card :=
            (Finset.card_image_of_injective _ hshift_inj).symm
        _ ≤ (Finset.univ.filter fun c ↦ isAffine c).card := Finset.card_le_card hsub
        _ ≤ 2 ^ (n + 1) := haff_card
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  have htotal : 2 ^ b ≤ 2 ^ (Γ + n + 1) := by
    calc 2 ^ b = (Finset.univ : Finset (Fin b → Bool)).card := by simp
      _ = ∑ v : Fin Γ → Bool, (Finset.univ.filter fun c ↦ commVec c = v).card :=
          Finset.card_eq_sum_card_fiberwise (f := commVec) (s := Finset.univ)
            (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      _ ≤ ∑ _ : Fin Γ → Bool, 2 ^ (n + 1) := Finset.sum_le_sum fun v _ ↦ hfib v
      _ = 2 ^ Γ * 2 ^ (n + 1) := by simp
      _ = 2 ^ (Γ + n + 1) := by rw [← pow_add, add_assoc]
  have hΓ_lb : 2 ^ n ≤ Γ + n + 1 :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp htotal
  -- Arithmetic: at `n = 2 * (K + 4)`, `K * Nat.sqrt (2^n) + n + 1 < 2^n`.
  have hsqrt_eq : Nat.sqrt (2 ^ n) = 2 ^ m := by
    have hpow : 2 ^ n = 2 ^ m * 2 ^ m := by simp only [n]; rw [← pow_add]; congr 1; omega
    rw [hpow, Nat.sqrt_eq]
  have hpow_ge : m + 3 ≤ 2 ^ m := by
    have hgen : ∀ t : ℕ, t + 7 ≤ 2 ^ (t + 4) := fun t ↦ by
      induction t with
      | zero => norm_num
      | succ t ih => rw [show t + 1 + 4 = (t + 4) + 1 by omega, pow_succ]; omega
    exact hgen K
  have hlt : K * 2 ^ m + n + 1 < 2 ^ m * 2 ^ m := by
    have h1 : K * 2 ^ m + 2 * m + 1 < (K + 4) * 2 ^ m := by
      have : 2 * m + 1 < 4 * 2 ^ m := by omega
      have hmul : (K + 4) * 2 ^ m = K * 2 ^ m + 4 * 2 ^ m := by ring
      omega
    have h2 : (K + 4) * 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
    change K * 2 ^ m + 2 * m + 1 < 2 ^ m * 2 ^ m
    omega
  have hpow2 : 2 ^ n = 2 ^ m * 2 ^ m := by simp only [n]; rw [← pow_add]; congr 1; omega
  rw [hsqrt_eq]; omega

/-! ### 6. Case-1 Disproof #3: Literal lower bound at `main.tex:397` -/

/-- **Case-1 Disproof of literal `main.tex:397`**: the literal claim that preparing an arbitrary
`n`-qubit state to error `ε` requires `Ω(√(N log N log(1/ε)))` T-gates (with `N = 2^n`) is false as
stated. At constant error `ε = 1 / 4`, `pureStatePrep_adaptiveLam` prepares every unit `n`-qubit
state (restoring all dirty qubits identically) using `O(√(2^n log n)) = o(√(2^n · n))` T-gates,
strictly beating `c * √(2^n · n · log 4)` for every `c > 0`. -/
theorem lower_bound_main397_literal_disproof {c : ℝ} (hc : 0 < c) :
    ∃ n : ℕ, 2 ≤ n ∧
      let b := Nat.clog 2 (Nat.ceil (16 * ((n + 1 : ℕ) : ℝ) / (1 / 4))) + 1
      let lMax := min n (Nat.log 2 (max 1 (Nat.sqrt (2 ^ n / b))))
      ∀ ψ : Qubits n, ‖ψ‖ = 1 →
        ∃ C : LayeredCircuit (spTotalQubits n b lMax),
          (∀ φ : Qubits (b * 2 ^ lMax),
            ‖C.eval (spEmbedClean (ket (fun _ ↦ false)) φ) - spEmbedClean ψ φ‖ ≤
              (1 / 4 : ℝ) * ‖φ‖) ∧
          (C.tCount : ℝ) < c * Real.sqrt ((2 ^ n : ℝ) * (n : ℝ) * Real.log 4) := by
  set M : ℕ := Nat.ceil (840 ^ 2 / c ^ 2) + 1
  set k : ℕ := 2 * M + 10
  obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, n = 2 ^ k := ⟨2 ^ k, rfl⟩
  have hk_ge : 10 ≤ k := by omega
  have hn_ge : 1024 ≤ n := by
    rw [hn_eq]
    calc 1024 = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk_ge
  refine ⟨n, by omega, fun ψ hψ ↦ ?_⟩
  set b := Nat.clog 2 (Nat.ceil (16 * ((n + 1 : ℕ) : ℝ) / (1 / 4))) + 1
  set lMax := min n (Nat.log 2 (max 1 (Nat.sqrt (2 ^ n / b))))
  obtain ⟨C, hCt, hCerr⟩ := pureStatePrep_adaptiveLam ψ hψ (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨C, hCerr, ?_⟩
  -- Bound `b ≤ k + 8` and `Nat.clog 2 ⌈32 * b / (1/4)⌉ ≤ k + 8`.
  have hpow_k : k + 8 ≤ 2 ^ k := by
    have hgen' : ∀ t : ℕ, t + 18 ≤ 2 ^ (t + 10) := fun t ↦ by
      induction t with
      | zero => norm_num
      | succ t ih => rw [show t + 1 + 10 = (t + 10) + 1 by omega, pow_succ]; omega
    have := hgen' (k - 10); rw [show k - 10 + 10 = k by omega] at this; omega
  have hb_le : b ≤ k + 8 := by
    have harg : 16 * ((n + 1 : ℕ) : ℝ) / (1 / 4) = ((64 * (n + 1) : ℕ) : ℝ) := by push_cast; ring
    have hceil : Nat.ceil (16 * ((n + 1 : ℕ) : ℝ) / (1 / 4)) = 64 * (n + 1) := by
      rw [harg, Nat.ceil_natCast]
    have hle : 64 * (n + 1) ≤ 2 ^ (k + 7) := by
      have h1 : 2 ^ (k + 7) = 128 * 2 ^ k := by rw [pow_add]; ring
      rw [h1, ← hn_eq]; omega
    have hcl : Nat.clog 2 (64 * (n + 1)) ≤ k + 7 :=
      le_trans (Nat.clog_mono_right 2 hle) (by rw [Nat.clog_pow 2 _ (by norm_num)])
    simp only [b, hceil]; omega
  set cl : ℕ := Nat.clog 2 (Nat.ceil (32 * (b : ℝ) / (1 / 4)))
  have hcl_b : cl ≤ k + 8 := by
    have harg : 32 * (b : ℝ) / (1 / 4) = ((128 * b : ℕ) : ℝ) := by push_cast; ring
    have hceil : Nat.ceil (32 * (b : ℝ) / (1 / 4)) = 128 * b := by rw [harg, Nat.ceil_natCast]
    have hle : 128 * b ≤ 2 ^ (k + 8) := by
      have h1 : 2 ^ (k + 8) = 256 * 2 ^ k := by rw [pow_add]; ring
      omega
    simp only [cl, hceil]
    exact le_trans (Nat.clog_mono_right 2 hle) (by rw [Nat.clog_pow 2 _ (by norm_num)])
  -- Lower-order terms `≤ 200 * Nat.sqrt (b * 2^n)` since `n ≥ 1024 ⇒ 200 * (n + 1)^2 ≤ 2^(n/2)`.
  have hpoly_le : 40 * (n + 1) * b + 32 * (n + 1) ^ 2 +
      24 * b * cl + 72 * b + 32 * (n + 1) ≤ 200 * Nat.sqrt (b * 2 ^ n) := by
    have hbn : b ≤ n := by omega
    have hcln : cl ≤ n := by omega
    have hsub1 : 40 * (n + 1) * b + 32 * (n + 1) ^ 2 +
        24 * b * cl + 72 * b + 32 * (n + 1) ≤ 200 * (n + 1) ^ 2 := by
      have h1 : 40 * (n + 1) * b ≤ 40 * (n + 1) ^ 2 := by
        rw [sq, ← mul_assoc]; exact Nat.mul_le_mul_left (40 * (n + 1)) (by omega)
      have h2 : 24 * b * cl ≤ 24 * (n + 1) ^ 2 := by
        rw [sq, mul_assoc]; exact Nat.mul_le_mul_left 24 (Nat.mul_le_mul (by omega) (by omega))
      have hlin : n + 1 ≤ (n + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_self (n + 1)
      omega
    have hsq_le : (n + 1) ^ 2 ≤ Nat.sqrt (b * 2 ^ n) := by
      rw [Nat.le_sqrt]
      have hb1 : 1 ≤ b := by omega
      have hpow_n : (n + 1) ^ 4 ≤ 2 ^ n := by
        have hgen : ∀ t : ℕ, (t + 21) ^ 4 ≤ 2 ^ (t + 20) := fun t ↦ by
          induction t with
          | zero => norm_num
          | succ t ih =>
            rw [show t + 1 + 20 = (t + 20) + 1 by omega, pow_succ (2 : ℕ)]
            have h78 : 7 * (t + 1 + 21) ≤ 8 * (t + 21) := by omega
            have h4 : (7 * (t + 1 + 21)) ^ 4 ≤ (8 * (t + 21)) ^ 4 := Nat.pow_le_pow_left h78 4
            rw [mul_pow, mul_pow] at h4
            have h7 : (7 : ℕ) ^ 4 = 2401 := by norm_num
            have h8 : (8 : ℕ) ^ 4 = 4096 := by norm_num
            rw [h7, h8] at h4
            omega
        have := hgen (n - 20)
        rw [show n - 20 + 20 = n by omega, show n - 20 + 21 = n + 1 by omega] at this
        exact this
      have h1 : (n + 1) ^ 2 * (n + 1) ^ 2 = (n + 1) ^ 4 := by ring
      rw [h1]; exact le_trans hpow_n (Nat.le_mul_of_pos_left _ hb1)
    omega
  have hCt_clean : C.tCount ≤ 840 * Nat.sqrt (b * 2 ^ n) := by
    change C.tCount ≤ 640 * Nat.sqrt (b * 2 ^ n) + 40 * (n + 1) * b + 32 * (n + 1) ^ 2 +
      24 * b * cl + 72 * b + 32 * (n + 1) at hCt
    omega
  have hCt_real : (C.tCount : ℝ) ≤ 840 * Real.sqrt ((k + 8 : ℝ) * (2 ^ n : ℝ)) := by
    have h1 : (C.tCount : ℝ) ≤ 840 * (Nat.sqrt (b * 2 ^ n) : ℝ) := by exact_mod_cast hCt_clean
    have h2 : (Nat.sqrt (b * 2 ^ n) : ℝ) ≤ Real.sqrt ((b * 2 ^ n : ℕ) : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
      exact_mod_cast Nat.sqrt_le (b * 2 ^ n)
    have h3 : ((b * 2 ^ n : ℕ) : ℝ) ≤ (k + 8 : ℝ) * (2 ^ n : ℝ) := by
      push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb_le) (by positivity)
    exact le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 (Real.sqrt_le_sqrt h3)) (by norm_num))
  -- Compare `840 * √((k + 8) * 2^n) < c * √(2^n * 2^k * log 4)`.
  have hlog4 : (1 : ℝ) < Real.log 4 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have h4M : ∀ t : ℕ, (t + 1) ^ 2 ≤ 4 ^ t := fun t ↦ by
    induction t with
    | zero => norm_num
    | succ t ih =>
      have h2t : (t + 1 + 1) ^ 2 ≤ 4 * (t + 1) ^ 2 := by
        calc (t + 1 + 1) ^ 2 ≤ (2 * (t + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 4 * (t + 1) ^ 2 := by ring
      rw [pow_succ (4 : ℕ)]; omega
  have h2k_gt : M * (k + 8) < 2 ^ k := by
    have hpow : 2 ^ k = 1024 * 4 ^ M := by
      simp only [k]; rw [pow_add, pow_mul]; norm_num; ring
    have hpos4 : 0 < 4 ^ M := by positivity
    have hle1 : M * (k + 8) ≤ 18 * (M + 1) ^ 2 := by
      calc M * (k + 8) ≤ (M + 1) * (18 * (M + 1)) := Nat.mul_le_mul (by omega) (by omega)
        _ = 18 * (M + 1) ^ 2 := by ring
    have hle2 : 18 * (M + 1) ^ 2 ≤ 18 * 4 ^ M := Nat.mul_le_mul_left 18 (h4M M)
    rw [hpow]; omega
  have hsq_lt : (840 * Real.sqrt ((k + 8 : ℝ) * (2 ^ n : ℝ))) ^ 2 <
      (c * Real.sqrt ((2 ^ n : ℝ) * (n : ℝ) * Real.log 4)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hM_gt : 840 ^ 2 / c ^ 2 < (M : ℝ) := by
      have : 840 ^ 2 / c ^ 2 ≤ (Nat.ceil (840 ^ 2 / c ^ 2) : ℝ) := Nat.le_ceil _
      simp only [M, Nat.cast_add, Nat.cast_one]; linarith
    have hM_mul : 840 ^ 2 < c ^ 2 * (M : ℝ) := by
      rwa [div_lt_iff₀ (sq_pos_of_pos hc), mul_comm] at hM_gt
    have h2k_real : (M : ℝ) * (k + 8 : ℝ) < (n : ℝ) := by
      have hcast : ((M * (k + 8) : ℕ) : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast h2k_gt
      simpa [hn_eq] using hcast
    have hpos2n : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    calc 840 ^ 2 * ((k + 8 : ℝ) * (2 ^ n : ℝ))
        < (c ^ 2 * (M : ℝ)) * ((k + 8 : ℝ) * (2 ^ n : ℝ)) :=
          mul_lt_mul_of_pos_right hM_mul (by positivity)
      _ = c ^ 2 * ((M : ℝ) * (k + 8 : ℝ)) * (2 ^ n : ℝ) := by ring
      _ < c ^ 2 * (n : ℝ) * (2 ^ n : ℝ) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h2k_real (sq_pos_of_pos hc)) hpos2n
      _ = c ^ 2 * ((2 ^ n : ℝ) * (n : ℝ) * 1) := by ring
      _ < c ^ 2 * ((2 ^ n : ℝ) * (n : ℝ) * Real.log 4) :=
          mul_lt_mul_of_pos_left
            (mul_lt_mul_of_pos_left hlog4 (by positivity)) (sq_pos_of_pos hc)
  have hlt_main : 840 * Real.sqrt ((k + 8 : ℝ) * (2 ^ n : ℝ)) <
      c * Real.sqrt ((2 ^ n : ℝ) * (n : ℝ) * Real.log 4) :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  exact lt_of_le_of_lt hCt_real hlt_main

/-! ### 7. Joint non-vacuity witnesses for headline wire bundles and theorems -/

/-- Non-degenerate joint non-vacuity witness for `SelectSwapDirtyWires`, `PhaseMuxWires`, and
`AddWires` (`n = 2`, `l = 1`, `b = 2`). -/
theorem witness_selectSwap_phaseMux_add_nonempty :
    Nonempty (SelectSwapDirtyWires 12 2 1 2 (by omega)) ∧
    Nonempty (PhaseMuxWires 17 2 1 2 (by omega)) ∧
    Nonempty (AddWires 6 2) := by
  let sel : SelectSwapDirtyWires 12 2 1 2 (by omega) :=
    { idx := fun i ↦ ⟨i.1, by omega⟩
      anc := fun i ↦ ⟨2 + i.1, by omega⟩
      out := fun i ↦ ⟨3 + i.1, by omega⟩
      dirty := fun r i ↦ ⟨5 + 2 * r.1 + i.1, by omega⟩
      injIdx := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      injAnc := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      injOut := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      injDirty := fun r₁ i₁ r₂ i₂ h ↦ by
        have hv := congrArg Fin.val h; dsimp only at hv
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      disjIdxAnc := fun _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      disjIdxOut := fun _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      disjIdxDirty := fun _ _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      disjAncOut := fun _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      disjAncDirty := fun _ _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      disjOutDirty := fun _ _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega }
  let sel17 : SelectSwapDirtyWires 17 2 1 2 (by omega) :=
    { idx := fun i ↦ ⟨i.1, by omega⟩
      anc := fun i ↦ ⟨2 + i.1, by omega⟩
      out := fun i ↦ ⟨3 + i.1, by omega⟩
      dirty := fun r i ↦ ⟨5 + 2 * r.1 + i.1, by omega⟩
      injIdx := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      injAnc := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      injOut := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      injDirty := fun r₁ i₁ r₂ i₂ h ↦ by
        have hv := congrArg Fin.val h; dsimp only at hv
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      disjIdxAnc := fun _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      disjIdxOut := fun _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      disjIdxDirty := fun _ _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      disjAncOut := fun _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      disjAncDirty := fun _ _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      disjOutDirty := fun _ _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega }
  let pm : PhaseMuxWires 17 2 1 2 (by omega) :=
    { sel := sel17
      grad := fun i ↦ ⟨12 + i.1, by omega⟩
      carry := fun i ↦ ⟨14 + i.1, by omega⟩
      z := ⟨16, by omega⟩
      injGrad := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      injCarry := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      disjGradCarry := fun _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      disjOutGrad := fun _ _ h ↦ by
        have := congrArg Fin.val h; dsimp only [sel17] at this; omega
      disjOutCarry := fun _ _ h ↦ by
        have := congrArg Fin.val h; dsimp only [sel17] at this; omega
      disjIdxGrad := fun _ _ h ↦ by
        have := congrArg Fin.val h; dsimp only [sel17] at this; omega
      disjIdxCarry := fun _ _ h ↦ by
        have := congrArg Fin.val h; dsimp only [sel17] at this; omega
      disjAncGrad := fun _ _ h ↦ by
        have := congrArg Fin.val h; dsimp only [sel17] at this; omega
      disjAncCarry := fun _ _ h ↦ by
        have := congrArg Fin.val h; dsimp only [sel17] at this; omega
      disjDirtyGrad := fun _ _ _ h ↦ by
        have := congrArg Fin.val h; dsimp only [sel17] at this; omega
      disjDirtyCarry := fun _ _ _ h ↦ by
        have := congrArg Fin.val h; dsimp only [sel17] at this; omega
      zNeIdx := fun _ h ↦ by
        have := congrArg Fin.val h; dsimp only [sel17] at this; omega
      zNeOut := fun _ h ↦ by
        have := congrArg Fin.val h; dsimp only [sel17] at this; omega
      zNeAnc := fun _ h ↦ by
        have := congrArg Fin.val h; dsimp only [sel17] at this; omega
      zNeDirty := fun _ _ h ↦ by
        have := congrArg Fin.val h; dsimp only [sel17] at this; omega
      zNeGrad := fun _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      zNeCarry := fun _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega }
  let aw : AddWires 6 2 :=
    { xReg := fun i ↦ ⟨i.1, by omega⟩
      yReg := fun i ↦ ⟨2 + i.1, by omega⟩
      carry := fun i ↦ ⟨4 + i.1, by omega⟩
      injX := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      injY := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      injC := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      disjXY := fun _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      disjXC := fun _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      disjYC := fun _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega }
  exact ⟨⟨sel⟩, ⟨pm⟩, ⟨aw⟩⟩

/-- Non-degenerate joint non-vacuity witness for `CompWires`, `SwapNetworkWires`, and
`LinearMapWires` (`n = 2`, `b = 2`). -/
theorem witness_comp_swapNetwork_linearMap_nonempty :
    Nonempty (CompWires 13 2) ∧
    Nonempty (SwapNetworkWires 10 2 4 2) ∧
    Nonempty (LinearMapWires 12 2 2 2 2) := by
  let cw : CompWires 13 2 :=
    { aReg := fun i ↦ ⟨i.1, by omega⟩
      aTop := ⟨3, by omega⟩
      jReg := fun i ↦ ⟨4 + i.1, by omega⟩
      jTop0 := ⟨6, by omega⟩
      jTop1 := ⟨7, by omega⟩
      carry := fun i ↦ ⟨8 + i.1, by omega⟩
      flag := ⟨12, by omega⟩
      injA := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      injJ := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      injC := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      aTopNeA := fun _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      aTopNeJ := fun _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      aTopNeJ0 := fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      aTopNeJ1 := fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      aTopNeC := fun _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      aTopNeF := fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      disjAJ := fun _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      jTop0NeA := fun _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      jTop0NeJ := fun _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      jTop0NeJ1 := fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      jTop0NeC := fun _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      jTop0NeF := fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      jTop1NeA := fun _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      jTop1NeJ := fun _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      jTop1NeC := fun _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      jTop1NeF := fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      disjAC := fun _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      disjJC := fun _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      flagNeA := fun _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      flagNeJ := fun _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      flagNeC := fun _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega }
  let sw : SwapNetworkWires 10 2 4 2 :=
    { idx := fun i ↦ ⟨i.1, by omega⟩
      regs := fun r i ↦ ⟨2 + 2 * r.1 + i.1, by omega⟩
      injIdx := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      injRegs := fun r₁ i₁ r₂ i₂ h ↦ by
        have hv := congrArg Fin.val h; dsimp only at hv
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      disjIdxRegs := fun _ _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega }
  let lw : LinearMapWires 12 2 2 2 2 :=
    { u := fun j ↦ ⟨j.1, by omega⟩
      v := fun i ↦ ⟨2 + i.1, by omega⟩
      uCopy := fun s j ↦ ⟨4 + 2 * s.1 + j.1, by omega⟩
      vAcc := fun t i ↦ ⟨8 + 2 * t.1 + i.1, by omega⟩
      injU := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      injV := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      injUCopy := fun s₁ j₁ s₂ j₂ h ↦ by
        have hv := congrArg Fin.val h; dsimp only at hv
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      injVAcc := fun t₁ i₁ t₂ i₂ h ↦ by
        have hv := congrArg Fin.val h; dsimp only at hv
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      disjUV := fun _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      disjUUCopy := fun _ _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      disjUVAcc := fun _ _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      disjVUCopy := fun _ _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      disjVVAcc := fun _ _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
      disjUCopyVAcc := fun _ _ _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega }
  exact ⟨⟨cw⟩, ⟨sw⟩, ⟨lw⟩⟩

/-- Non-degenerate joint non-vacuity witness instantiating the three headline synthesis theorems
(`pureStatePrep_fixedLam`, `isometrySynth`, and `purifiedStatePrep`) on genuine `2`-qubit
Bell-state / `2`-column isometry / non-uniform distribution inputs with `l = 1`, `δ = 1 / 4`. -/
theorem witness_headline_synthesis_nonvacuous :
    (let ψ : Qubits 2 := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (fun _ : Fin 2 ↦ false) + ket (fun _ : Fin 2 ↦ true))
     let b := Nat.clog 2 (Nat.ceil (16 * ((2 + 1 : ℕ) : ℝ) / (1 / 4))) + 1
     ∃ C : LayeredCircuit (spTotalQubits 2 b 1),
       ∀ φ : Qubits (b * 2 ^ 1),
         ‖C.eval (spEmbedClean (ket (fun _ ↦ false)) φ) - spEmbedClean ψ φ‖ ≤
           (1 / 4 : ℝ) * ‖φ‖) ∧
    (let u : Fin 2 → Qubits 2 := fun j ↦ ket (spNatToBits 2 j.1)
     let b := Nat.clog 2 (Nat.ceil (64 * ((2 + 1 : ℕ) : ℝ) * ((2 + 2 : ℕ) : ℝ) / (1 / 4))) + 1
     ∃ C : LayeredCircuit (spTotalQubits 3 b 1),
       ∀ (j : Fin 2) (φ : Qubits (b * 2 ^ 1)),
         ‖C.eval (spEmbedClean (ctrlEmbed true (ket (spNatToBits 2 j.1))) φ) -
           spEmbedClean (ctrlEmbed false (u j)) φ‖ ≤ (1 / 4 : ℝ) * ‖φ‖) ∧
    (let a : Fin 4 → ℝ := fun x ↦ (x.1 : ℝ) + 1
     let b := Nat.clog 2 (Nat.ceil (1 / (1 / 4 : ℝ))) + 1
     ∃ C : LayeredCircuit (pspTotalQubits 2 b 1),
       ∀ φ : Qubits ((b + 1 + 2) * 2 ^ 1), ‖φ‖ = 1 →
         Cslib.Quantum.traceDistance
           (Cslib.Quantum.partialTraceRight
             (Cslib.Quantum.pureState (pspSplitVec (C.eval (pspEmbedClean φ)))))
           (Matrix.diagonal fun u : Fin 2 → Bool ↦
             ((a ⟨bitsToNat u, bitsToNat_lt u⟩ / ∑ y, a y : ℝ) : ℂ)) ≤ 1 / 4) := by
  refine ⟨?_, ?_, ?_⟩
  · let ψ : Qubits 2 := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (ket (fun _ : Fin 2 ↦ false) + ket (fun _ : Fin 2 ↦ true))
    have hψ : ‖ψ‖ = 1 := by
      have hsq : ‖ψ‖ ^ 2 = 1 := by
        rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_add_sq (𝕜 := ℂ),
          norm_ket, norm_ket, inner_ket_eq]
        have hne : (fun _ : Fin 2 ↦ false) ≠ (fun _ : Fin 2 ↦ true) := fun h ↦
          Bool.false_ne_true (congrFun h 0)
        simp [hne]; norm_num
      nlinarith [norm_nonneg ψ]
    obtain ⟨C, _, hCerr⟩ := pureStatePrep_fixedLam (n := 2) (l := 1) (by omega) ψ hψ
      (show (0 : ℝ) < 1 / 4 by norm_num)
    exact ⟨C, hCerr⟩
  · let u : Fin 2 → Qubits 2 := fun j ↦ ket (spNatToBits 2 j.1)
    have hu : ∀ j k : Fin 2, inner ℂ (u j) (u k) = if j = k then 1 else 0 := fun j k ↦ by
      simp only [u, inner_ket_eq]
      have hiff : spNatToBits 2 j.1 = spNatToBits 2 k.1 ↔ j = k := by
        constructor
        · intro h
          have hv := congrArg bitsToNat h
          rw [bitsToNat_spNatToBits (by omega), bitsToNat_spNatToBits (by omega)] at hv
          exact Fin.ext hv
        · rintro rfl; rfl
      rw [if_congr hiff rfl rfl]
    obtain ⟨C, _, hCerr⟩ := isometrySynth (n := 2) (K := 2) (l := 1) (by omega) (by norm_num)
      u hu (show (0 : ℝ) < 1 / 4 by norm_num)
    exact ⟨C, hCerr⟩
  · let a : Fin 4 → ℝ := fun x ↦ (x.1 : ℝ) + 1
    obtain ⟨C, _, hCerr⟩ := purifiedStatePrep (n := 2) (l := 1) (by omega) a
      (fun x ↦ by positivity) (by
        have h0 : (0 : ℝ) < a 0 := by simp [a]
        exact lt_of_lt_of_le h0
          (Finset.single_le_sum (fun x _ ↦ by positivity) (Finset.mem_univ 0)))
      (show (0 : ℝ) < 1 / 4 by norm_num)
    exact ⟨C, hCerr⟩

end Papers.arxiv_1812_00954

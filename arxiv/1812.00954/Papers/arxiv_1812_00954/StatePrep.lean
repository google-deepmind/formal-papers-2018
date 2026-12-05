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


public import Papers.arxiv_1812_00954.StatePrepCatalyst
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Arbitrary Pure Quantum State Preparation via Phase-Gradient `SelectSwap`

This module formalizes standalone arbitrary `N = 2^n`-dimensional pure quantum state preparation
from Low, Kliuchnikov, and Schaeffer (`arXiv:1812.00954`, `main.tex:295-336`, Table 1 rows 1–2,
Appendix D `main.tex:653-775`), sandwiching `statePrepCatalyst` between unconditional
`fourierState_approx_synthesis` circuits `F` and `F†`.

## Main definitions

* `spFourierEmb`: embedding of the `(b + 1)`-qubit Fourier catalyst circuit into `spTotalQubits`.

## Main results

* `spFourierEmb_approx`: lifting lemma for `F.mapWires spFourierEmb` on entangled dirty states.
* `statePrepStandalone_of_schedule`: standalone state preparation for any level schedule `ls`.
* `pureStatePrep_fixedLam`: fixed-`λ` pure state preparation (`main.tex:322-330`, Table 1
  rows 1–2) with T-count `O(N / λ + λ log²(N / δ))`.
* `pureStatePrep_adaptiveLam`: level-adaptive `λ_w = Θ(√(2^w / b))` pure state preparation with
  T-count `O(√(N log(log N / δ)) + log N · log²(log N / δ))`, giving `O(√(N log log N))` at
  constant error (used for the `main.tex:397` lower-bound disproof).
-/

public section

namespace Papers.arxiv_1812_00954

open Cslib.Quantum Matrix Finset Real Complex
open scoped BigOperators

/-! ### Standalone state preparation via `F · statePrepCatalyst · F†` -/

/-- Wire embedding of the `(b + 1)`-qubit Fourier preparation circuit (`0..b-1 ↦ spGradWire`,
`b ↦ spFlagWire`) inside `spTotalQubits n b lMax`. -/
@[expose] def spFourierEmb {n b lMax : ℕ} : Fin (b + 1) ↪ Fin (spTotalQubits n b lMax) :=
  ⟨fun i ↦ if h : i.1 < b then spGradWire ⟨i.1, h⟩ else spFlagWire,
   by
    intro a c h
    by_cases ha : a.1 < b <;> by_cases hc : c.1 < b
    · simp only [ha, hc, ↓reduceDIte] at h
      exact Fin.ext (by have := congrArg Fin.val h; simp [spGradWire_val] at this; omega)
    · simp only [ha, hc, ↓reduceDIte] at h
      have := congrArg Fin.val h; simp [spGradWire_val, spFlagWire_val] at this; omega
    · simp only [ha, hc, ↓reduceDIte] at h
      have := congrArg Fin.val h; simp [spGradWire_val, spFlagWire_val] at this; omega
    · exact Fin.ext (by omega)⟩

/-- Helper lifting `(F.mapWires spFourierEmb).eval (spEmbedClean ψ φ)` against
`ph • spEmbedFourier ψ φ`. -/
theorem spFourierEmb_approx {n b lMax : ℕ} (F : LayeredCircuit (b + 1)) (ph : ℂ)
    {εF : ℝ}
    (hFerr : ‖F.eval (ket (fun _ ↦ false)) - ph • appendZeroQubit (fourierState b)‖ ≤ εF)
    (ψ : Qubits n) (φ : Qubits (b * 2 ^ lMax)) :
    ‖(F.mapWires (spFourierEmb (n := n) (b := b) (lMax := lMax))).eval (spEmbedClean ψ φ) -
      ph • spEmbedFourier ψ φ‖ ≤ εF * ‖ψ‖ * ‖φ‖ := by
  set e : Fin (b + 1) ↪ Fin (spTotalQubits n b lMax) := spFourierEmb
  let d : Qubits (b + 1) := F.eval (ket (fun _ ↦ false)) - ph • appendZeroQubit (fourierState b)
  let mkState (xs : Fin n → Bool) (xd : Fin (b * 2 ^ lMax) → Bool)
      (v : Qubits (b + 1)) : Qubits (spTotalQubits n b lMax) :=
    WithLp.toLp 2 fun x ↦
      if (∀ j : Fin n, x (spSysWire j) = xs j) ∧
         (∀ j : Fin b, x (spAngWire j) = false) ∧
         (∀ j : Fin b, x (spCarryWire j) = false) ∧
         (∀ j : Fin n, x (spSelAncWire j) = false) ∧
         (∀ k : Fin (b * 2 ^ lMax),
            x ⟨2 * n + 3 * b + 1 + k.1, by simp only [spTotalQubits_eq]; omega⟩ = xd k) then
        v.ofLp (x ∘ e)
      else 0
  have he_val : ∀ i : Fin (b + 1), (e i).1 = if i.1 < b then n + 1 + i.1 else n := fun i ↦ by
    dsimp only [e, spFourierEmb, Function.Embedding.coeFn_mk]
    split_ifs <;> simp [spGradWire_val, spFlagWire_val]
  have hagree : ∀ (xs : Fin n → Bool) (xd : Fin (b * 2 ^ lMax) → Bool)
      (x : Fin (spTotalQubits n b lMax) → Bool),
      AgreeOff e x (spBasisState xs xd) ↔
      ((∀ j : Fin n, x (spSysWire j) = xs j) ∧
       (∀ j : Fin b, x (spAngWire j) = false) ∧
       (∀ j : Fin b, x (spCarryWire j) = false) ∧
       (∀ j : Fin n, x (spSelAncWire j) = false) ∧
       (∀ k : Fin (b * 2 ^ lMax),
          x ⟨2 * n + 3 * b + 1 + k.1, by simp only [spTotalQubits_eq]; omega⟩ = xd k)) := by
    intro xs xd x
    constructor
    · intro h
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro j
        have hn : ∀ i : Fin (b + 1), e i ≠ spSysWire j := fun i hi ↦ by
          have := congrArg Fin.val hi; rw [he_val] at this
          split_ifs at this <;> simp [spSysWire_val] at this <;> omega
        simpa [spBasisState_apply, spSysWire_val, j.2] using h (spSysWire j) hn
      · intro j
        have hn : ∀ i : Fin (b + 1), e i ≠ spAngWire j := fun i hi ↦ by
          have := congrArg Fin.val hi; rw [he_val] at this
          split_ifs at this <;> simp [spAngWire_val] at this <;> omega
        have h1 : ¬(n + 1 + b + j.1 < n) := by omega
        have h2 : ¬(2 * n + 3 * b + 1 ≤ n + 1 + b + j.1) := by omega
        simpa [spBasisState_apply, spAngWire_val, h1, h2] using h (spAngWire j) hn
      · intro j
        have hn : ∀ i : Fin (b + 1), e i ≠ spCarryWire j := fun i hi ↦ by
          have := congrArg Fin.val hi; rw [he_val] at this
          split_ifs at this <;> simp [spCarryWire_val] at this <;> omega
        have h1 : ¬(n + 1 + 2 * b + j.1 < n) := by omega
        have h2 : ¬(2 * n + 3 * b + 1 ≤ n + 1 + 2 * b + j.1) := by omega
        simpa [spBasisState_apply, spCarryWire_val, h1, h2] using h (spCarryWire j) hn
      · intro j
        have hn : ∀ i : Fin (b + 1), e i ≠ spSelAncWire j := fun i hi ↦ by
          have := congrArg Fin.val hi; rw [he_val] at this
          split_ifs at this <;> simp [spSelAncWire_val] at this <;> omega
        have h1 : ¬(n + 1 + 3 * b + j.1 < n) := by omega
        have h2 : ¬(2 * n + 3 * b + 1 ≤ n + 1 + 3 * b + j.1) := by omega
        simpa [spBasisState_apply, spSelAncWire_val, h1, h2] using h (spSelAncWire j) hn
      · intro k
        let qk : Fin (spTotalQubits n b lMax) :=
          ⟨2 * n + 3 * b + 1 + k.1, by simp only [spTotalQubits_eq]; omega⟩
        have hn : ∀ i : Fin (b + 1), e i ≠ qk := fun i hi ↦ by
          have := congrArg Fin.val hi; rw [he_val] at this
          split_ifs at this <;> simp [qk] at this <;> omega
        have h1 : ¬(qk.1 < n) := by simp [qk]; omega
        have h2 : 2 * n + 3 * b + 1 ≤ qk.1 := by simp [qk]
        have hsub : (⟨qk.1 - (2 * n + 3 * b + 1), by
            have := qk.2; simp only [spTotalQubits_eq] at this; omega⟩ : Fin (b * 2 ^ lMax)) = k :=
          Fin.ext (by simp [qk])
        simpa [spBasisState_apply, h1, h2, hsub] using h qk hn
    · rintro ⟨hs, ha, hc, hsel, hd⟩ q hq
      have hne_flag : q ≠ spFlagWire := by
        have := (hq ⟨b, Nat.lt_succ_self b⟩).symm
        simpa [e, spFourierEmb] using this
      have hne_grad : ∀ i : Fin b, q ≠ spGradWire i := fun i ↦ by
        have := (hq ⟨i.1, Nat.lt_succ_of_lt i.2⟩).symm
        simpa [e, spFourierEmb, i.2] using this
      simp only [spBasisState_apply]
      by_cases h1 : q.1 < n
      · simp only [h1, ↓reduceDIte]; exact hs ⟨q.1, h1⟩
      · by_cases h2 : 2 * n + 3 * b + 1 ≤ q.1
        · simp only [h1, h2, ↓reduceDIte]
          have hlt : q.1 - (2 * n + 3 * b + 1) < b * 2 ^ lMax := by
            have := q.2; simp only [spTotalQubits_eq] at this; omega
          have hq_eq : (⟨2 * n + 3 * b + 1 + (q.1 - (2 * n + 3 * b + 1)), by
              simp only [spTotalQubits_eq]; omega⟩ : Fin (spTotalQubits n b lMax)) = q :=
            Fin.ext (by dsimp only; omega)
          simpa [hq_eq] using hd ⟨q.1 - (2 * n + 3 * b + 1), hlt⟩
        · simp only [h1, h2, ↓reduceDIte]
          by_cases hqn : q.1 = n
          · exact absurd (Fin.ext hqn) hne_flag
          · by_cases hqb1 : q.1 < n + 1 + b
            · exact absurd (Fin.ext (by simp [spGradWire_val]; omega))
                (hne_grad ⟨q.1 - (n + 1), by omega⟩)
            · by_cases hqb2 : q.1 < n + 1 + 2 * b
              · exact (show spAngWire ⟨q.1 - (n + 1 + b), by omega⟩ = q from
                  Fin.ext (by simp [spAngWire_val]; omega)) ▸ ha _
              · by_cases hqb3 : q.1 < n + 1 + 3 * b
                · exact (show spCarryWire ⟨q.1 - (n + 1 + 2 * b), by omega⟩ = q from
                    Fin.ext (by simp [spCarryWire_val]; omega)) ▸ hc _
                · exact (show spSelAncWire ⟨q.1 - (n + 1 + 3 * b), by omega⟩ = q from
                    Fin.ext (by simp [spSelAncWire_val]; omega)) ▸ hsel _
  have hclean_sum : spEmbedClean ψ φ =
      ∑ xs : Fin n → Bool, ∑ xd : Fin (b * 2 ^ lMax) → Bool,
        (ψ.ofLp xs * φ.ofLp xd) • ket (spBasisState xs xd) := by
    ext x
    simp only [spEmbedClean_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, ket_apply]
    let xs₀ : Fin n → Bool := fun j ↦ x (spSysWire j)
    let xd₀ : Fin (b * 2 ^ lMax) → Bool :=
      fun k ↦ x ⟨2 * n + 3 * b + 1 + k.1, by simp only [spTotalQubits_eq]; omega⟩
    have hiff : ∀ xs xd, x = spBasisState xs xd ↔
        ((∀ j : Fin (spCleanAnc n b),
          x ⟨n + j.1, by simp only [spTotalQubits_eq, spCleanAnc_eq]; omega⟩ = false) ∧
         xs = xs₀ ∧ xd = xd₀) := by
      intro xs xd; constructor
      · intro h; refine ⟨?_, ?_, ?_⟩
        · intro j
          have := congrFun h ⟨n + j.1, by simp only [spTotalQubits_eq, spCleanAnc_eq]; omega⟩
          have h1 : ¬(n + j.1 < n) := by omega
          have h2 : ¬(2 * n + 3 * b + 1 ≤ n + j.1) := by
            have := j.2; simp only [spCleanAnc_eq] at this; omega
          simpa [spBasisState_apply, h1, h2] using this
        · funext j; have := congrFun h (spSysWire j)
          simpa [spBasisState_apply, spSysWire_val, j.2, xs₀] using this.symm
        · funext k
          have := congrFun h ⟨2 * n + 3 * b + 1 + k.1, by simp only [spTotalQubits_eq]; omega⟩
          have h1 : ¬(2 * n + 3 * b + 1 + k.1 < n) := by omega
          have h2 : 2 * n + 3 * b + 1 ≤ 2 * n + 3 * b + 1 + k.1 := by omega
          have hsub : (⟨2 * n + 3 * b + 1 + k.1 - (2 * n + 3 * b + 1), by omega⟩ :
              Fin (b * 2 ^ lMax)) = k := Fin.ext (by dsimp only; omega)
          simpa [spBasisState_apply, h1, h2, hsub, xd₀] using this.symm
      · rintro ⟨hcl, rfl, rfl⟩; funext q; simp only [spBasisState_apply]
        by_cases h1 : q.1 < n
        · simp only [h1, ↓reduceDIte, xs₀]
          exact congrArg x (Fin.ext (spSysWire_val (b := b) (lMax := lMax) ⟨q.1, h1⟩).symm)
        · by_cases h2 : 2 * n + 3 * b + 1 ≤ q.1
          · simp only [h1, h2, ↓reduceDIte, xd₀]; congr 1; exact Fin.ext (by dsimp only; omega)
          · simp only [h1, h2, ↓reduceDIte]
            have hlt : q.1 - n < spCleanAnc n b := by simp only [spCleanAnc_eq]; omega
            have hq_eq : (⟨n + (q.1 - n), by simp only [spTotalQubits_eq]; omega⟩ :
                Fin (spTotalQubits n b lMax)) = q := Fin.ext (by dsimp only; omega)
            simpa [hq_eq] using hcl ⟨q.1 - n, hlt⟩
    by_cases hcl : ∀ j : Fin (spCleanAnc n b),
        x ⟨n + j.1, by simp only [spTotalQubits_eq, spCleanAnc_eq]; omega⟩ = false
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcl), Finset.sum_eq_single xs₀]
      · rw [Finset.sum_eq_single xd₀]
        · rw [ite_eq_left_of_eq_true _ _ (eq_true ((hiff xs₀ xd₀).mpr ⟨hcl, rfl, rfl⟩)),
            mul_one]
        · intro xd _ hxd
          rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hxd ((hiff xs₀ xd).mp h).2.2),
            mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro xs _ hxs
        refine Finset.sum_eq_zero fun xd _ ↦ ?_
        rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hxs ((hiff xs xd).mp h).2.1), mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcl)]
      symm; refine Finset.sum_eq_zero fun xs _ ↦ Finset.sum_eq_zero fun xd _ ↦ ?_
      rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hcl ((hiff xs xd).mp h).1), mul_zero]
  have hlift : ∀ xs xd,
      (F.mapWires e).eval (ket (spBasisState xs xd)) =
        mkState xs xd (F.eval (ket (fun _ ↦ false))) := by
    intro xs xd; ext x
    rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires]
    have hbe : spBasisState (n := n) (b := b) (lMax := lMax) xs xd ∘ e = fun _ ↦ false := by
      funext i
      dsimp only [Function.comp_apply, e, spFourierEmb, Function.Embedding.coeFn_mk]
      split_ifs with hi
      · simp only [spBasisState_apply]
        rw [dite_eq_right (fun h ↦ by simp [spGradWire_val] at h; omega),
          dite_eq_right (fun h ↦ by simp [spGradWire_val] at h; omega)]
      · simp only [spBasisState_apply]
        rw [dite_eq_right (fun h ↦ by simp [spFlagWire_val] at h),
          dite_eq_right (fun h ↦ by simp [spFlagWire_val] at h; omega)]
    rw [hbe, ← LayeredCircuit.eval_ket_apply]
    simp only [mkState, hagree]
  have hdiff_eq : (F.mapWires e).eval (spEmbedClean ψ φ) - ph • spEmbedFourier ψ φ =
      WithLp.toLp 2 fun x ↦
        if (∀ j : Fin b, x (spAngWire j) = false) ∧
           (∀ j : Fin b, x (spCarryWire j) = false) ∧
           (∀ j : Fin n, x (spSelAncWire j) = false) then
          ψ.ofLp (fun j ↦ x (spSysWire j)) *
            φ.ofLp (fun k ↦
              x ⟨2 * n + 3 * b + 1 + k.1, by simp only [spTotalQubits_eq]; omega⟩) *
            d.ofLp (x ∘ e)
        else 0 := by
    rw [hclean_sum, map_sum]
    ext x
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.sub_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    have hsum_eval : (∑ xs : Fin n → Bool,
        ((F.mapWires e).eval (∑ xd : Fin (b * 2 ^ lMax) → Bool,
          (ψ.ofLp xs * φ.ofLp xd) • ket (spBasisState xs xd))).ofLp x) =
        if (∀ j : Fin b, x (spAngWire j) = false) ∧
           (∀ j : Fin b, x (spCarryWire j) = false) ∧
           (∀ j : Fin n, x (spSelAncWire j) = false) then
          ψ.ofLp (fun j ↦ x (spSysWire j)) *
            φ.ofLp (fun k ↦
              x ⟨2 * n + 3 * b + 1 + k.1, by simp only [spTotalQubits_eq]; omega⟩) *
            (F.eval (ket (fun _ ↦ false))).ofLp (x ∘ e)
        else 0 := by
      let xs₀ : Fin n → Bool := fun j ↦ x (spSysWire j)
      let xd₀ : Fin (b * 2 ^ lMax) → Bool :=
        fun k ↦ x ⟨2 * n + 3 * b + 1 + k.1, by simp only [spTotalQubits_eq]; omega⟩
      have hev_xs : ∀ xs, ((F.mapWires e).eval (∑ xd : Fin (b * 2 ^ lMax) → Bool,
          (ψ.ofLp xs * φ.ofLp xd) • ket (spBasisState xs xd))).ofLp x =
          ∑ xd : Fin (b * 2 ^ lMax) → Bool, (ψ.ofLp xs * φ.ofLp xd) *
            (mkState xs xd (F.eval (ket (fun _ ↦ false)))).ofLp x := fun xs ↦ by
        rw [map_sum]; simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, hlift,
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      simp_rw [hev_xs]
      by_cases hmid : (∀ j : Fin b, x (spAngWire j) = false) ∧
          (∀ j : Fin b, x (spCarryWire j) = false) ∧ (∀ j : Fin n, x (spSelAncWire j) = false)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hmid), Finset.sum_eq_single xs₀]
        · rw [Finset.sum_eq_single xd₀]
          · simp [mkState, xs₀, xd₀, hmid]
          · intro xd _ hxd
            have hne : ¬∀ k, x ⟨2 * n + 3 * b + 1 + k.1,
                by simp only [spTotalQubits_eq]; omega⟩ = xd k :=
              fun h ↦ hxd (funext fun k ↦ (h k).symm)
            simp [mkState, hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro xs _ hxs
          refine Finset.sum_eq_zero fun xd _ ↦ ?_
          have hne : ¬∀ j, x (spSysWire j) = xs j := fun h ↦ hxs (funext fun j ↦ (h j).symm)
          simp [mkState, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hmid)]
        refine Finset.sum_eq_zero fun xs _ ↦ Finset.sum_eq_zero fun xd _ ↦ ?_
        have hne : ¬((∀ j, x (spSysWire j) = xs j) ∧ (∀ j, x (spAngWire j) = false) ∧
            (∀ j, x (spCarryWire j) = false) ∧ (∀ j, x (spSelAncWire j) = false) ∧
            (∀ k, x ⟨2 * n + 3 * b + 1 + k.1,
              by simp only [spTotalQubits_eq]; omega⟩ = xd k)) := by
          rintro ⟨_, h1, h2, h3, _⟩; exact hmid ⟨h1, h2, h3⟩
        simp [mkState, hne]
    rw [hsum_eval]
    simp only [spEmbedFourier_apply, d, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
      Pi.smul_apply,
      smul_eq_mul, appendZeroQubit_apply]
    have hxe_b : (x ∘ e) ⟨b, Nat.lt_succ_self b⟩ = x spFlagWire := by
      simp [e, spFourierEmb]
    have hxe_g : (fun j : Fin b ↦ (x ∘ e) j.castSucc) = fun j : Fin b ↦ x (spGradWire j) := by
      funext j; simp [e, spFourierEmb, j.2]
    rw [hxe_b, hxe_g]
    by_cases hmid : (∀ j : Fin b, x (spAngWire j) = false) ∧
        (∀ j : Fin b, x (spCarryWire j) = false) ∧ (∀ j : Fin n, x (spSelAncWire j) = false)
    · cases x spFlagWire <;> simp [hmid]; ring
    · simp [hmid]
  -- Exact L² norm of `hdiff_eq`: `‖ψ‖ * ‖φ‖ * ‖d‖ ≤ εF * ‖ψ‖ * ‖φ‖`.
  rw [hdiff_eq]
  have hsq : ‖(WithLp.toLp 2 fun x : Fin (spTotalQubits n b lMax) → Bool ↦
      if (∀ j : Fin b, x (spAngWire j) = false) ∧
         (∀ j : Fin b, x (spCarryWire j) = false) ∧
         (∀ j : Fin n, x (spSelAncWire j) = false) then
        ψ.ofLp (fun j ↦ x (spSysWire j)) *
          φ.ofLp (fun k ↦
            x ⟨2 * n + 3 * b + 1 + k.1, by simp only [spTotalQubits_eq]; omega⟩) *
          d.ofLp (x ∘ e)
      else 0)‖ ^ 2 = ‖ψ‖ ^ 2 * ‖φ‖ ^ 2 * ‖d‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    set S : Finset (Fin (spTotalQubits n b lMax) → Bool) := Finset.univ.filter fun x ↦
      (∀ j : Fin b, x (spAngWire j) = false) ∧ (∀ j : Fin b, x (spCarryWire j) = false) ∧
      (∀ j : Fin n, x (spSelAncWire j) = false)
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · have hbij : ∑ x ∈ S, ‖(if (∀ j, x (spAngWire j) = false) ∧
            (∀ j, x (spCarryWire j) = false) ∧
            (∀ j, x (spSelAncWire j) = false) then
          ψ.ofLp (fun j ↦ x (spSysWire j)) *
            φ.ofLp (fun k ↦
              x ⟨2 * n + 3 * b + 1 + k.1, by simp only [spTotalQubits_eq]; omega⟩) *
            d.ofLp (x ∘ e) else 0)‖ ^ 2 =
          ∑ t : (Fin n → Bool) × (Fin (b * 2 ^ lMax) → Bool) × (Fin (b + 1) → Bool),
            ‖ψ.ofLp t.1‖ ^ 2 * ‖φ.ofLp t.2.1‖ ^ 2 * ‖d.ofLp t.2.2‖ ^ 2 := by
        refine Finset.sum_bij (fun x _ ↦
            (fun j ↦ x (spSysWire j),
             fun k ↦ x ⟨2 * n + 3 * b + 1 + k.1, by simp only [spTotalQubits_eq]; omega⟩,
             x ∘ e))
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 := (Finset.mem_filter.mp hx₁).2
          have h2 := (Finset.mem_filter.mp hx₂).2
          have hs := (Prod.mk.inj heq).1
          have hd := (Prod.mk.inj (Prod.mk.inj heq).2).1
          have he := (Prod.mk.inj (Prod.mk.inj heq).2).2
          funext q
          by_cases hqn : q.1 < n
          · exact congrFun hs ⟨q.1, hqn⟩
          · by_cases hqf : q.1 = n
            · have := congrFun he ⟨b, Nat.lt_succ_self b⟩
              have hq_eq : e ⟨b, Nat.lt_succ_self b⟩ = q :=
                Fin.ext (by simp [e, spFourierEmb, spFlagWire_val, hqf])
              simpa [hq_eq] using this
            · by_cases hqg : q.1 < n + 1 + b
              · have := congrFun he ⟨q.1 - (n + 1), by omega⟩
                have hq_eq : e ⟨q.1 - (n + 1), by omega⟩ = q :=
                  Fin.ext (by
                    simp [e, spFourierEmb, spGradWire_val, show q.1 - (n + 1) < b by omega]
                    omega)
                simpa [hq_eq] using this
              · by_cases hqa : q.1 < n + 1 + 2 * b
                · have hq_eq : spAngWire ⟨q.1 - (n + 1 + b), by omega⟩ = q :=
                    Fin.ext (by simp [spAngWire_val]; omega)
                  rw [← hq_eq, h1.1, h2.1]
                · by_cases hqc : q.1 < n + 1 + 3 * b
                  · have hq_eq : spCarryWire ⟨q.1 - (n + 1 + 2 * b), by omega⟩ = q :=
                      Fin.ext (by simp [spCarryWire_val]; omega)
                    rw [← hq_eq, h1.2.1, h2.2.1]
                  · by_cases hqs : q.1 < 2 * n + 3 * b + 1
                    · have hq_eq : spSelAncWire ⟨q.1 - (n + 1 + 3 * b), by omega⟩ = q :=
                        Fin.ext (by simp [spSelAncWire_val]; omega)
                      rw [← hq_eq, h1.2.2, h2.2.2]
                    · have hlt : q.1 - (2 * n + 3 * b + 1) < b * 2 ^ lMax := by
                        have := q.2; simp only [spTotalQubits_eq] at this; omega
                      have := congrFun hd ⟨q.1 - (2 * n + 3 * b + 1), hlt⟩
                      have hq_eq : (⟨2 * n + 3 * b + 1 + (q.1 - (2 * n + 3 * b + 1)), by
                          simp only [spTotalQubits_eq]; omega⟩ :
                            Fin (spTotalQubits n b lMax)) = q :=
                        Fin.ext (by dsimp only; omega)
                      rwa [hq_eq] at this
        · intro ⟨xs, xd, y⟩ _
          refine ⟨glue e y (spBasisState xs xd), ?_, ?_⟩
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            have hof := (hagree xs xd (glue e y (spBasisState xs xd))).mp
              (agreeOff_glue e y (spBasisState xs xd))
            exact ⟨hof.2.1, hof.2.2.1, hof.2.2.2.1⟩
          · have hof := (hagree xs xd (glue e y (spBasisState xs xd))).mp
              (agreeOff_glue e y (spBasisState xs xd))
            exact Prod.ext (funext hof.1) (Prod.ext (funext hof.2.2.2.2) (glue_comp e y _))
        · intro x hx
          have hcond := (Finset.mem_filter.mp hx).2
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), norm_mul, norm_mul, mul_pow, mul_pow]
      rw [hbij]
      simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul,
        ← EuclideanSpace.norm_sq_eq]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq]
    · intro x _ hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp [hx]
  have hnorm_eq : ‖(WithLp.toLp 2 fun x : Fin (spTotalQubits n b lMax) → Bool ↦
      if (∀ j : Fin b, x (spAngWire j) = false) ∧
         (∀ j : Fin b, x (spCarryWire j) = false) ∧
         (∀ j : Fin n, x (spSelAncWire j) = false) then
        ψ.ofLp (fun j ↦ x (spSysWire j)) *
          φ.ofLp (fun k ↦
            x ⟨2 * n + 3 * b + 1 + k.1, by simp only [spTotalQubits_eq]; omega⟩) *
          d.ofLp (x ∘ e)
      else 0)‖ = ‖ψ‖ * ‖φ‖ * ‖d‖ := by
    have hnn : 0 ≤ ‖ψ‖ * ‖φ‖ * ‖d‖ := by positivity
    nlinarith [norm_nonneg (WithLp.toLp 2 fun x : Fin (spTotalQubits n b lMax) → Bool ↦
      if (∀ j : Fin b, x (spAngWire j) = false) ∧
         (∀ j : Fin b, x (spCarryWire j) = false) ∧
         (∀ j : Fin n, x (spSelAncWire j) = false) then
        ψ.ofLp (fun j ↦ x (spSysWire j)) *
          φ.ofLp (fun k ↦
            x ⟨2 * n + 3 * b + 1 + k.1, by simp only [spTotalQubits_eq]; omega⟩) *
          d.ofLp (x ∘ e)
      else 0)]
  rw [hnorm_eq]
  have h1 : ‖ψ‖ * ‖φ‖ * ‖d‖ ≤ ‖ψ‖ * ‖φ‖ * εF :=
    mul_le_mul_of_nonneg_left hFerr (mul_nonneg (norm_nonneg ψ) (norm_nonneg φ))
  linarith

/-- Standalone `F · statePrepCatalyst · F†` wrapper: cancels global phase `ph` and restores ALL
`3b + n + 1` clean ancillas to `|0⟩` and ALL dirty qubits identically, with error
`≤ (2 * εF + (n + 1) * 2π / 2^b) * ‖φ_dirty‖`. -/
theorem statePrepStandalone_of_schedule {n b lMax : ℕ} (hb : 1 ≤ b)
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1)
    (ls : Fin (n + 1) → ℕ)
    (hls_w : ∀ w : Fin n, ls w.castSucc ≤ w.1)
    (hls_n : ls (Fin.last n) ≤ n)
    (hls_M : ∀ w : Fin (n + 1), ls w ≤ lMax)
    {εF : ℝ} (hεF : 0 < εF) :
    ∃ C : LayeredCircuit (spTotalQubits n b lMax),
      C.tCount ≤
        2 * (b * (12 * Nat.clog 2 (Nat.ceil (8 * (b : ℝ) / εF)) + 36)) +
        (∑ w : Fin n,
          (2 * (16 * (selectBlocks (2 ^ w.1) (ls w.castSucc) + (w.1 - ls w.castSucc)) +
            16 * b * (2 ^ (ls w.castSucc) - 1)) + 8 * (b - 1))) +
        (2 * (16 * (selectBlocks (2 ^ n) (ls (Fin.last n)) + (n - ls (Fin.last n))) +
          16 * b * (2 ^ (ls (Fin.last n)) - 1)) + 8 * (b - 1)) ∧
      ∀ φ : Qubits (b * 2 ^ lMax),
        ‖C.eval (spEmbedClean (ket (fun _ ↦ false)) φ) - spEmbedClean ψ φ‖ ≤
          (2 * εF + ((n + 1 : ℕ) : ℝ) * (2 * π / (2 : ℝ) ^ b)) * ‖φ‖ := by
  obtain ⟨F, ph, hph, hFt, hFerr⟩ := fourierState_approx_synthesis b hb hεF
  set Fe := F.mapWires (spFourierEmb (n := n) (b := b) (lMax := lMax))
  set P := statePrepCatalyst (b := b) (lMax := lMax) ψ ls hls_w hls_n hls_M
  refine ⟨LayeredCircuit.appendList [Fe, P, Fe.dagger], ?_, ?_⟩
  · simp only [LayeredCircuit.tCount_appendList, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, LayeredCircuit.tCount_dagger, Fe, LayeredCircuit.tCount_mapWires, add_zero]
    have hPt : P.tCount ≤
        (∑ w : Fin n,
          (2 * (16 * (selectBlocks (2 ^ w.1) (ls w.castSucc) + (w.1 - ls w.castSucc)) +
            16 * b * (2 ^ (ls w.castSucc) - 1)) + 8 * (b - 1))) +
        (2 * (16 * (selectBlocks (2 ^ n) (ls (Fin.last n)) + (n - ls (Fin.last n))) +
          16 * b * (2 ^ (ls (Fin.last n)) - 1)) + 8 * (b - 1)) :=
      statePrepCatalyst_tCount_le (b := b) (lMax := lMax) ψ ls hls_w hls_n hls_M
    omega
  · intro φ
    simp only [LayeredCircuit.eval_appendList, List.foldl_cons, List.foldl_nil]
    have h1 := spFourierEmb_approx (n := n) (lMax := lMax) F ph hFerr (ket (fun _ ↦ false)) φ
    rw [norm_ket, mul_one] at h1
    have h2 := statePrepCatalyst_error_le (b := b) (lMax := lMax) ψ hψ ls hls_w hls_n hls_M φ
    have h3 :
        ‖Fe.dagger.eval (ph • spEmbedFourier ψ φ) - spEmbedClean ψ φ‖ ≤
          εF * ‖φ‖ := by
      have h3' := spFourierEmb_approx (n := n) (lMax := lMax) F ph hFerr ψ φ
      rw [hψ, mul_one] at h3'
      have heq : Fe.eval (Fe.dagger.eval (ph • spEmbedFourier ψ φ) - spEmbedClean ψ φ) =
          ph • spEmbedFourier ψ φ - Fe.eval (spEmbedClean ψ φ) := by
        rw [map_sub, LayeredCircuit.eval_eval_dagger]
      rw [← LinearIsometryEquiv.norm_map Fe.eval, heq, norm_sub_rev]
      exact h3'
    have hsplit : Fe.dagger.eval (P.eval (Fe.eval (spEmbedClean (ket (fun _ ↦ false)) φ))) -
        spEmbedClean ψ φ =
        Fe.dagger.eval (P.eval (Fe.eval (spEmbedClean (ket (fun _ ↦ false)) φ) -
          ph • spEmbedFourier (ket (fun _ ↦ false)) φ)) +
        Fe.dagger.eval (ph • (P.eval (spEmbedFourier (ket (fun _ ↦ false)) φ) -
          spEmbedFourier ψ φ)) +
        (Fe.dagger.eval (ph • spEmbedFourier ψ φ) - spEmbedClean ψ φ) := by
      simp only [map_sub, map_smul]; module
    rw [hsplit]
    calc ‖Fe.dagger.eval (P.eval (Fe.eval (spEmbedClean (ket (fun _ ↦ false)) φ) -
            ph • spEmbedFourier (ket (fun _ ↦ false)) φ)) +
          Fe.dagger.eval (ph • (P.eval (spEmbedFourier (ket (fun _ ↦ false)) φ) -
            spEmbedFourier ψ φ)) +
          (Fe.dagger.eval (ph • spEmbedFourier ψ φ) - spEmbedClean ψ φ)‖
        ≤ ‖Fe.dagger.eval (P.eval (Fe.eval (spEmbedClean (ket (fun _ ↦ false)) φ) -
            ph • spEmbedFourier (ket (fun _ ↦ false)) φ))‖ +
          ‖Fe.dagger.eval (ph • (P.eval (spEmbedFourier (ket (fun _ ↦ false)) φ) -
            spEmbedFourier ψ φ))‖ +
          ‖Fe.dagger.eval (ph • spEmbedFourier ψ φ) - spEmbedClean ψ φ‖ :=
          le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
      _ = ‖Fe.eval (spEmbedClean (ket (fun _ ↦ false)) φ) -
            ph • spEmbedFourier (ket (fun _ ↦ false)) φ‖ +
          ‖P.eval (spEmbedFourier (ket (fun _ ↦ false)) φ) - spEmbedFourier ψ φ‖ +
          ‖Fe.dagger.eval (ph • spEmbedFourier ψ φ) - spEmbedClean ψ φ‖ := by
          rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
            LinearIsometryEquiv.norm_map, norm_smul, hph, one_mul]
      _ ≤ εF * ‖φ‖ + ((n + 1 : ℕ) : ℝ) * (2 * π / (2 : ℝ) ^ b) * ‖φ‖ +
          εF * ‖φ‖ :=
          add_le_add (add_le_add h1 h2) h3
      _ = (2 * εF + ((n + 1 : ℕ) : ℝ) * (2 * π / (2 : ℝ) ^ b)) * ‖φ‖ := by ring

/-! ### Headline pure state-preparation theorems (`main.tex:322-330`, Table 1 rows 1–2) -/

private theorem precision_bits_bound (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    let b := Nat.clog 2 (Nat.ceil (16 * ((n + 1 : ℕ) : ℝ) / δ)) + 1
    1 ≤ b ∧ ((n + 1 : ℕ) : ℝ) * (2 * π / (2 : ℝ) ^ b) ≤ δ / 2 := by
  intro b
  refine ⟨by omega, ?_⟩
  have hpi : π ≤ 4 := Real.pi_le_four
  have hpos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hceil : 16 * ((n + 1 : ℕ) : ℝ) / δ ≤
      (Nat.ceil (16 * ((n + 1 : ℕ) : ℝ) / δ) : ℝ) :=
    Nat.le_ceil _
  have hpow : (Nat.ceil (16 * ((n + 1 : ℕ) : ℝ) / δ) : ℝ) ≤
      (2 : ℝ) ^ (Nat.clog 2 (Nat.ceil (16 * ((n + 1 : ℕ) : ℝ) / δ))) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) _
  have h2b : 16 * ((n + 1 : ℕ) : ℝ) / δ ≤ (2 : ℝ) ^ b := by
    have hb1 : (2 : ℝ) ^ (Nat.clog 2 (Nat.ceil (16 * ((n + 1 : ℕ) : ℝ) / δ))) ≤
        (2 : ℝ) ^ b :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hmul : 16 * ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ b * δ := by
    rwa [div_le_iff₀ hδ] at h2b
  rw [mul_div_assoc', div_le_iff₀ hpos]
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  nlinarith

/-- **Fixed-`λ` arbitrary pure state preparation (`main.tex:322-330`, Table 1 rows 1–2)**:
for any `n`, any `l ≤ n` (`λ = 2^l`), any `δ > 0`, and any unit state `ψ : Qubits n`, with
`b = ⌈log₂⌈16(n+1)/δ⌉⌉ + 1` (`b = O(log(log N / δ))`), there is a Clifford+T circuit
using `3b + n + 1 = O(log(N/δ))` clean ancillas and `b * λ = O(λ log(log N / δ))` dirty
ancillas that prepares `|ψ⟩` to `L²` error `≤ δ * ‖φ_dirty‖` with zero global phase,
restoring all clean and dirty qubits, using at most
`96 * 2^(n-l) + 32 * (n+1) * (b * 2^l + n + 1) + 24 * b * ⌈log₂⌈32b/δ⌉⌉ + 72 * b` T-gates
(`O(N / λ + λ log²(N / δ))`). -/
theorem pureStatePrep_fixedLam {n l : ℕ} (hl : l ≤ n) (ψ : Qubits n) (hψ : ‖ψ‖ = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    let b := Nat.clog 2 (Nat.ceil (16 * ((n + 1 : ℕ) : ℝ) / δ)) + 1
    ∃ C : LayeredCircuit (spTotalQubits n b l),
      C.tCount ≤
        96 * 2 ^ (n - l) + 32 * (n + 1) * (b * 2 ^ l + n + 1) +
        24 * b * Nat.clog 2 (Nat.ceil (32 * (b : ℝ) / δ)) + 72 * b ∧
      ∀ φ : Qubits (b * 2 ^ l),
        ‖C.eval (spEmbedClean (ket (fun _ ↦ false)) φ) - spEmbedClean ψ φ‖ ≤
          δ * ‖φ‖ := by
  intro b
  obtain ⟨hb1, hberr⟩ := precision_bits_bound n hδ
  let ls : Fin (n + 1) → ℕ := fun w ↦ min w.1 l
  have hls_w : ∀ w : Fin n, ls w.castSucc ≤ w.1 := fun w ↦ Nat.min_le_left _ _
  have hls_n : ls (Fin.last n) ≤ n := Nat.min_le_left _ _
  have hls_M : ∀ w : Fin (n + 1), ls w ≤ l := fun w ↦ Nat.min_le_right _ _
  obtain ⟨C, hCt, hCerr⟩ :=
    statePrepStandalone_of_schedule (b := b) (lMax := l) hb1 ψ hψ ls hls_w hls_n hls_M
      (show 0 < δ / 4 by linarith)
  refine ⟨C, ?_, ?_⟩
  · have hdiv : 8 * (b : ℝ) / (δ / 4) = 32 * (b : ℝ) / δ := by ring
    rw [hdiv] at hCt
    have hgeom : ∑ w : Fin n, 2 ^ (w.1 - min w.1 l) ≤ 2 * 2 ^ (n - l) + n := by
      have hterm : ∀ w : Fin n, 2 ^ (w.1 - min w.1 l) ≤
          (if w.1 < l then 1 else 2 ^ (w.1 - l)) := fun w ↦ by
        by_cases hwl : w.1 < l
        · simp [hwl, min_eq_left hwl.le]
        · simp [hwl, min_eq_right (le_of_not_gt hwl)]
      have hsum1 : ∑ w : Fin n, (if w.1 < l then (1 : ℕ) else 0) ≤ n := by
        calc ∑ w : Fin n, (if w.1 < l then (1 : ℕ) else 0)
            ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
          _ = n := by simp
      have hsum2 : ∑ w : Fin n, (if l ≤ w.1 then 2 ^ (w.1 - l) else 0) ≤ 2 ^ (n - l) := by
        have haux : ∀ k : ℕ, ∑ i : Fin k, 2 ^ i.1 = 2 ^ k - 1 := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
            have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
            have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
            omega
        rw [← Finset.sum_filter]
        have hbij : ∑ w ∈ Finset.univ.filter (fun w : Fin n ↦ l ≤ w.1), 2 ^ (w.1 - l) =
            ∑ i : Fin (n - l), 2 ^ i.1 := by
          refine Finset.sum_bij (fun w hw ↦ ⟨w.1 - l, by
              have := (Finset.mem_filter.mp hw).2; omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun a ha b hb h ↦ Fin.ext (by
              have ha' := (Finset.mem_filter.mp ha).2
              have hb' := (Finset.mem_filter.mp hb).2
              have hv := congrArg Fin.val h; dsimp only at hv; omega))
            (fun i _ ↦ ⟨⟨i.1 + l, by omega⟩, by simp, Fin.ext (by dsimp only; omega)⟩)
            (fun _ _ ↦ rfl)
        rw [hbij, haux (n - l)]; exact Nat.sub_le _ _
      calc ∑ w : Fin n, 2 ^ (w.1 - min w.1 l)
          ≤ ∑ w : Fin n,
              ((if w.1 < l then 1 else 0) + (if l ≤ w.1 then 2 ^ (w.1 - l) else 0)) :=
            Finset.sum_le_sum fun w _ ↦ by
              have := hterm w
              by_cases hwl : w.1 < l
              · simpa [hwl, show ¬(l ≤ w.1) by omega] using this
              · simp [hwl, le_of_not_gt hwl]
        _ = (∑ w : Fin n, if w.1 < l then 1 else 0) +
            (∑ w : Fin n, if l ≤ w.1 then 2 ^ (w.1 - l) else 0) := Finset.sum_add_distrib
        _ ≤ 2 * 2 ^ (n - l) + n := by omega
    have hsum_step : (∑ w : Fin n,
          (2 * (16 * (selectBlocks (2 ^ w.1) (ls w.castSucc) + (w.1 - ls w.castSucc)) +
            16 * b * (2 ^ (ls w.castSucc) - 1)) + 8 * (b - 1))) ≤
        32 * (2 * 2 ^ (n - l) + n) + n * (32 * n + 32 * b * 2 ^ l) := by
      have hterm : ∀ w : Fin n,
          2 * (16 * (selectBlocks (2 ^ w.1) (ls w.castSucc) + (w.1 - ls w.castSucc)) +
            16 * b * (2 ^ (ls w.castSucc) - 1)) + 8 * (b - 1) ≤
          32 * 2 ^ (w.1 - min w.1 l) + (32 * n + 32 * b * 2 ^ l) := fun w ↦ by
        rw [selectBlocks_pow (hls_w w)]
        have hpow_le : 2 ^ (ls w.castSucc) ≤ 2 ^ l :=
          Nat.pow_le_pow_right (by norm_num) (hls_M w.castSucc)
        have h1 : 1 ≤ 2 ^ (ls w.castSucc) := Nat.one_le_pow _ 2 (by norm_num)
        have hbm : b * (2 ^ (ls w.castSucc) - 1) + b ≤ b * 2 ^ l := by
          have : b * (2 ^ (ls w.castSucc) - 1) + b = b * 2 ^ (ls w.castSucc) := by
            rw [← mul_add_one, Nat.sub_add_cancel h1]
          rw [this]; exact Nat.mul_le_mul_left b hpow_le
        have h32 : 2 * (16 * b * (2 ^ (ls w.castSucc) - 1)) =
            32 * (b * (2 ^ (ls w.castSucc) - 1)) := by ring
        have h32' : 32 * b * 2 ^ l = 32 * (b * 2 ^ l) := by ring
        have hpow_eq : 2 ^ (w.1 - ls w.castSucc) = 2 ^ (w.1 - min w.1 l) := rfl
        have hw_lt : w.1 - ls w.castSucc ≤ n := by omega
        omega
      calc ∑ w : Fin n, _
          ≤ ∑ w : Fin n, (32 * 2 ^ (w.1 - min w.1 l) + (32 * n + 32 * b * 2 ^ l)) :=
            Finset.sum_le_sum fun w _ ↦ hterm w
        _ = 32 * (∑ w : Fin n, 2 ^ (w.1 - min w.1 l)) + n * (32 * n + 32 * b * 2 ^ l) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]
        _ ≤ 32 * (2 * 2 ^ (n - l) + n) + n * (32 * n + 32 * b * 2 ^ l) :=
            Nat.add_le_add_right (Nat.mul_le_mul_left 32 hgeom) _
    have hlast : 2 * (16 * (selectBlocks (2 ^ n) (ls (Fin.last n)) + (n - ls (Fin.last n))) +
          16 * b * (2 ^ (ls (Fin.last n)) - 1)) + 8 * (b - 1) ≤
        32 * 2 ^ (n - l) + 32 * n + 32 * b * 2 ^ l := by
      have hln : ls (Fin.last n) = l := min_eq_right hl
      rw [hln, selectBlocks_pow hl]
      have h1 : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by norm_num)
      have hbm : b * (2 ^ l - 1) + b = b * 2 ^ l := by
        rw [← mul_add_one, Nat.sub_add_cancel h1]
      have h32 : 2 * (16 * b * (2 ^ l - 1)) = 32 * (b * (2 ^ l - 1)) := by ring
      have h32' : 32 * b * 2 ^ l = 32 * (b * 2 ^ l) := by ring
      omega
    have hring1 : 2 * (b * (12 * Nat.clog 2 (Nat.ceil (32 * (b : ℝ) / δ)) + 36)) =
        24 * b * Nat.clog 2 (Nat.ceil (32 * (b : ℝ) / δ)) + 72 * b := by ring
    have hring2 : 32 * (n + 1) * (b * 2 ^ l + n + 1) =
        n * (32 * n + 32 * b * 2 ^ l) + 32 * n + 32 * b * 2 ^ l + 32 * n + 32 := by ring
    omega
  · intro φ
    calc ‖C.eval (spEmbedClean (ket (fun _ ↦ false)) φ) - spEmbedClean ψ φ‖
        ≤ (2 * (δ / 4) + ((n + 1 : ℕ) : ℝ) * (2 * π / (2 : ℝ) ^ b)) * ‖φ‖ := hCerr φ
      _ ≤ δ * ‖φ‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg φ)

/-- **Level-adaptive `λ_w` pure state preparation**: choosing the optimal dirty parameter
`l_w = min w ⌊log₂ max(1, √(2^w / b))⌋` independently at each tree level `w = 0, ..., n`
yields total T-count `O(√(N * b) + n * b + n^2 + b * log(b / δ))` where `b = O(log(log N / δ))`.
At constant error `δ = 1/4`, this achieves `O(√(N log log N))` T-gates (`o(√(N log N))`),
refuting the literal `Ω(√(N log N log(1/ε)))` claim at `main.tex:397`. -/
theorem pureStatePrep_adaptiveLam {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    let b := Nat.clog 2 (Nat.ceil (16 * ((n + 1 : ℕ) : ℝ) / δ)) + 1
    let lMax := min n (Nat.log 2 (max 1 (Nat.sqrt (2 ^ n / b))))
    ∃ C : LayeredCircuit (spTotalQubits n b lMax),
      C.tCount ≤
        640 * Nat.sqrt (b * 2 ^ n) + 40 * (n + 1) * b + 32 * (n + 1) ^ 2 +
        24 * b * Nat.clog 2 (Nat.ceil (32 * (b : ℝ) / δ)) + 72 * b + 32 * (n + 1) ∧
      ∀ φ : Qubits (b * 2 ^ lMax),
        ‖C.eval (spEmbedClean (ket (fun _ ↦ false)) φ) - spEmbedClean ψ φ‖ ≤
          δ * ‖φ‖ := by
  intro b lMax
  obtain ⟨hb1, hberr⟩ := precision_bits_bound n hδ
  let ls : Fin (n + 1) → ℕ := fun w ↦ min w.1 (Nat.log 2 (max 1 (Nat.sqrt (2 ^ w.1 / b))))
  have hls_w : ∀ w : Fin n, ls w.castSucc ≤ w.1 := fun w ↦ Nat.min_le_left _ _
  have hls_n : ls (Fin.last n) ≤ n := Nat.min_le_left _ _
  have hls_M : ∀ w : Fin (n + 1), ls w ≤ lMax := fun w ↦ by
    refine le_min (le_trans (Nat.min_le_left _ _) (Nat.le_of_lt_succ w.2)) ?_
    refine le_trans (Nat.min_le_right _ _) (Nat.log_mono_right ?_)
    exact max_le_max_left 1 (Nat.sqrt_le_sqrt (Nat.div_le_div_right
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt_succ w.2))))
  obtain ⟨C, hCt, hCerr⟩ :=
    statePrepStandalone_of_schedule (b := b) (lMax := lMax) hb1 ψ hψ ls hls_w hls_n hls_M
      (show 0 < δ / 4 by linarith)
  refine ⟨C, ?_, ?_⟩
  · have hdiv : 8 * (b : ℝ) / (δ / 4) = 32 * (b : ℝ) / δ := by ring
    rw [hdiv] at hCt
    have hlevel : ∀ w : ℕ,
        let lw := min w (Nat.log 2 (max 1 (Nat.sqrt (2 ^ w / b))))
        2 * (16 * (selectBlocks (2 ^ w) lw + (w - lw)) + 16 * b * (2 ^ lw - 1)) + 8 * (b - 1) ≤
          160 * Nat.sqrt (b * 2 ^ w) + 40 * b + 32 * w + 32 := by
      intro w lw
      have hopt : 16 * (selectBlocks (2 ^ w) lw + (w - lw)) + 16 * b * (2 ^ lw - 1) ≤
          80 * Nat.sqrt (b * 2 ^ w) + 16 * b + 16 * w + 16 :=
        (selectSwapDirty_optimal_bound (k := w) (N := 2 ^ w) (b := b)
          (Nat.one_le_pow w 2 (by norm_num)) le_rfl hb1).2
      omega
    -- Geometric series bound: `∑_{w=0}^n √(b * 2^w) ≤ 4 * √(b * 2^n)`.
    have hgeom_sqrt : (∑ w : Fin n, Nat.sqrt (b * 2 ^ w.1)) + Nat.sqrt (b * 2 ^ n) ≤
        4 * Nat.sqrt (b * 2 ^ n) := by
      have hind_sq : ∀ k : ℕ,
          ∑ i : Fin (k + 1), Nat.sqrt (b * 2 ^ i.1) ≤
            2 * Nat.sqrt (b * 2 ^ k) + (if k = 0 then 0 else 2 * Nat.sqrt (b * 2 ^ (k - 1))) := by
        intro k
        induction k with
        | zero => simp; omega
        | succ k ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          cases k with
          | zero =>
            simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel] at ih ⊢
            omega
          | succ m =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel] at ih ⊢
            have h2 : 2 * Nat.sqrt (b * 2 ^ m) ≤ Nat.sqrt (b * 2 ^ (m + 1 + 1)) := by
              rw [Nat.le_sqrt]
              have hpow : 4 * 2 ^ m = 2 ^ (m + 1 + 1) := by rw [pow_add, pow_add]; ring
              calc (2 * Nat.sqrt (b * 2 ^ m)) * (2 * Nat.sqrt (b * 2 ^ m))
                  = 4 * (Nat.sqrt (b * 2 ^ m) * Nat.sqrt (b * 2 ^ m)) := by ring
                _ ≤ 4 * (b * 2 ^ m) := Nat.mul_le_mul_left 4 (Nat.sqrt_le _)
                _ = b * (4 * 2 ^ m) := by ring
                _ = b * 2 ^ (m + 1 + 1) := by rw [hpow]
            omega
      have hfull := hind_sq n
      rw [Fin.sum_univ_castSucc] at hfull
      simp only [Fin.val_castSucc, Fin.val_last] at hfull
      have hmono : Nat.sqrt (b * 2 ^ (n - 1)) ≤ Nat.sqrt (b * 2 ^ n) :=
        Nat.sqrt_le_sqrt (Nat.mul_le_mul_left b
          (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n 1)))
      split_ifs at hfull <;> omega
    have hsum_w : (∑ w : Fin n,
          (2 * (16 * (selectBlocks (2 ^ w.1) (ls w.castSucc) + (w.1 - ls w.castSucc)) +
            16 * b * (2 ^ (ls w.castSucc) - 1)) + 8 * (b - 1))) ≤
        160 * (∑ w : Fin n, Nat.sqrt (b * 2 ^ w.1)) + n * (40 * b + 32 * n + 32) := by
      calc ∑ w : Fin n, _
          ≤ ∑ w : Fin n, (160 * Nat.sqrt (b * 2 ^ w.1) + (40 * b + 32 * n + 32)) :=
            Finset.sum_le_sum fun w _ ↦ le_trans (hlevel w.1) (by omega)
        _ = 160 * (∑ w : Fin n, Nat.sqrt (b * 2 ^ w.1)) + n * (40 * b + 32 * n + 32) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]
    have hlast : 2 * (16 * (selectBlocks (2 ^ n) (ls (Fin.last n)) + (n - ls (Fin.last n))) +
          16 * b * (2 ^ (ls (Fin.last n)) - 1)) + 8 * (b - 1) ≤
        160 * Nat.sqrt (b * 2 ^ n) + 40 * b + 32 * n + 32 := hlevel n
    have hring1 : 2 * (b * (12 * Nat.clog 2 (Nat.ceil (32 * (b : ℝ) / δ)) + 36)) =
        24 * b * Nat.clog 2 (Nat.ceil (32 * (b : ℝ) / δ)) + 72 * b := by ring
    have hring2 : 40 * (n + 1) * b = n * (40 * b) + 40 * b := by ring
    have hring3 : 32 * (n + 1) ^ 2 = n * (32 * n) + 64 * n + 32 := by ring
    have hring4 : n * (40 * b + 32 * n + 32) = n * (40 * b) + n * (32 * n) + 32 * n := by ring
    omega
  · intro φ
    calc ‖C.eval (spEmbedClean (ket (fun _ ↦ false)) φ) - spEmbedClean ψ φ‖
        ≤ (2 * (δ / 4) + ((n + 1 : ℕ) : ℝ) * (2 * π / (2 : ℝ) ^ b)) * ‖φ‖ := hCerr φ
      _ ≤ δ * ‖φ‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg φ)


end Papers.arxiv_1812_00954

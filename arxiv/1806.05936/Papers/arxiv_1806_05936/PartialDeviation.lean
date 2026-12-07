module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Bienvenu, Barbara F. Csima, Matthew
   Harrison-Trainor, "Optimal bounds for single-source Kolmogorov extractors", arXiv:1806.05936v2,
   https://arxiv.org/abs/1806.05936. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_05936.PartialPeeling

import PaperLib.Computability.KolmogorovComplexity.Invariance
import PaperLib.Computability.KolmogorovComplexity.PrefixCode
import PaperLib.Computability.KolmogorovComplexity.PrefixMachine
import PaperLib.Computability.KolmogorovComplexity.Symmetry

/-!
# Square-Root Deviation Bounds and Impossibility Above Threshold (Theorem 4.2 & Corollary 4.3)

This module formalizes Theorem 4.2, Corollary 4.3, and the `k = 1` equality of Section 4 of
`arXiv:1806.05936v2`:

- `Papers.arxiv_1806_05936.thm_sqrt_deviation`: Theorem 4.2 (`prop:sqrt-deviation`), showing that
  any length function `f` witnessing `(α, β) ∈ EXTp k` for `β ≥ thresholdRatio k α` satisfies
  `(β / α) * n - O(1) ≤ f(n) ≤ (k / (1 + (k - 1) * α)) * n + √n + O(1)`.
- `Papers.arxiv_1806_05936.cor_partial_not` and
  `Papers.arxiv_1806_05936.cor_partial_not_of_gt`: Corollary 4.3 (`cor:partial-not`), ruling out
  `(α, β) ∈ EXTp k` whenever `thresholdRatio k α < β`.
- `Papers.arxiv_1806_05936.extp_one_eq_ext_one`: unconditional equality `EXTp 1 = EXT 1` for all
  real pairs `(α, β)`.

## Source correspondence

- `dimension_extractors_6.tex`, Section 4:
  equality `EXTp(1) = EXT(1)` (L888), Theorem 4.2 (L949–1008), and
  Corollary 4.3 (L1029–1037).
- Adapted from `arXiv:1806.05936v2`.

## Formalization Notes

- At L888, the paper's dovetailing proof of `EXTp(1) = EXT(1)` tests `C(σ) < α |σ| + d` c.e.-ly,
  implicitly assuming `α` is computable (or left-c.e.); `extp_one_eq_ext_one` holds unconditionally
  for all real `(α, β)` via `cor_partial_not_of_gt` and `ext_of_le`.
- Theorem 4.2 (`prop:sqrt-deviation`) requires `α ∈ (0, 1)` (made explicit as `hα0`, `hα1`).
-/

public section

namespace Papers.arxiv_1806_05936

open Computability Encodable Denumerable
open scoped Finset

section DeviationHelpers

private lemma length_wordsOfLength_dev (n : ℕ) : (wordsOfLength n).length = 2 ^ n := by
  induction n with
  | zero => simp [wordsOfLength_zero]
  | succ n ih =>
    rw [wordsOfLength_succ, List.length_append, List.length_map, List.length_map, ih]
    ring

private lemma card_wordsOfLength_toFinset_dev (n : ℕ) :
    (wordsOfLength n).toFinset.card = 2 ^ n := by
  rw [List.toFinset_card_of_nodup (nodup_wordsOfLength n), length_wordsOfLength_dev]

private lemma logb_two_natLog2_le {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have hpow : ((2 ^ Nat.log2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.log2_self_le (by omega)
  have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    mul_one] at h1
  exact h1

private lemma logb_two_le_sqrt_mul {C : ℝ} (hC : 0 < C) (B : ℝ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Real.logb 2 (n : ℝ) * B + B ≤ C * Real.sqrt (n : ℝ) := by
  let A : ℝ := max (|B| + 1) 1
  have hA : 0 < A := by positivity
  have hlin : ∀ t : ℝ, 0 < t → Real.log t ≤ t := fun t ht ↦ by
    linarith [Real.log_le_sub_one_of_pos ht]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  obtain ⟨M, hM⟩ := exists_nat_gt ((16 * A / C) ^ 4 + 1)
  refine ⟨max M 16, fun n hn ↦ ?_⟩
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right M 16).trans hn
  have hnM : (16 * A / C) ^ 4 + 1 < (n : ℝ) :=
    hM.trans_le (by exact_mod_cast (le_max_left M 16).trans hn)
  have hns : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hq : 0 < Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_pos.mpr hns
  have hq4 : (Real.sqrt (Real.sqrt (n : ℝ))) ^ 4 = (n : ℝ) := by
    calc (Real.sqrt (Real.sqrt (n : ℝ))) ^ 4
        = (Real.sqrt (Real.sqrt (n : ℝ)) ^ 2) ^ 2 := by ring
      _ = Real.sqrt (n : ℝ) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = (n : ℝ) := Real.sq_sqrt (by linarith)
  have hlog_bound : Real.log (n : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (n : ℝ)) := by
    calc Real.log (n : ℝ)
        = Real.log ((Real.sqrt (Real.sqrt (n : ℝ))) ^ 4) := congrArg Real.log hq4.symm
      _ = 4 * Real.log (Real.sqrt (Real.sqrt (n : ℝ))) := by rw [Real.log_pow]; push_cast; rfl
      _ ≤ 4 * Real.sqrt (Real.sqrt (n : ℝ)) := by linarith [hlin _ hq]
  have hlogb_bound : Real.logb 2 (n : ℝ) ≤ 8 * Real.sqrt (Real.sqrt (n : ℝ)) := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]; nlinarith [hq.le]
  have h4rt_ge : 16 * A / C < Real.sqrt (Real.sqrt (n : ℝ)) := by
    by_contra hle; push Not at hle
    have hpow := pow_le_pow_left₀ hq.le hle 4
    linarith
  have hq_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.sqrt (n : ℝ)) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
  have hlogb_nn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
  have hB_le_A : B ≤ A :=
    (le_abs_self B).trans (by dsimp only [A]; linarith [le_max_left (|B| + 1) 1])
  have hlhs : Real.logb 2 (n : ℝ) * B + B ≤ 9 * A * Real.sqrt (Real.sqrt (n : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hB_le_A hlogb_nn
    have h2 := mul_le_mul_of_nonneg_right hlogb_bound hA.le
    nlinarith
  have hrhs : 16 * A * Real.sqrt (Real.sqrt (n : ℝ)) ≤ C * Real.sqrt (n : ℝ) := by
    have hmul : 16 * A < C * Real.sqrt (Real.sqrt (n : ℝ)) := by
      have h1 := (div_lt_iff₀ hC).mp h4rt_ge
      linarith
    have hsq := Real.mul_self_sqrt (Real.sqrt_nonneg (n : ℝ))
    nlinarith [mul_lt_mul_of_pos_right hmul hq]
  nlinarith

private lemma plainComplexityPair_le_of_le :
    ∃ c : ℕ, ∀ m n : ℕ, m ≤ n →
      plainComplexityPair (natAsString m) (natAsString n) ≤ 2 * Nat.log2 n + c := by
  let M : List Bool → List Bool →. List Bool := fun p _ ↦
    let k := p.length / 2
    Part.some (pairStrings (natAsString (ofBits (p.take k))) (natAsString (ofBits (p.drop k))))
  have hM : IsPlainMachine M := by
    have hk : Primrec (fun p : List Bool ↦ p.length / 2) :=
      Primrec.nat_div.comp Primrec.list_length (Primrec.const 2)
    have h1 : Primrec (fun p : List Bool ↦ natAsString (ofBits (p.take (p.length / 2)))) :=
      primrec_natAsString.comp (primrec_ofBits.comp (Primrec.list_take.comp hk Primrec.id))
    have h2 : Primrec (fun p : List Bool ↦ natAsString (ofBits (p.drop (p.length / 2)))) :=
      primrec_natAsString.comp (primrec_ofBits.comp (Primrec.list_drop.comp hk Primrec.id))
    have hf : Primrec (fun p : List Bool ↦
        pairStrings (natAsString (ofBits (p.take (p.length / 2))))
          (natAsString (ofBits (p.drop (p.length / 2))))) :=
      primrec_pairStrings.comp (h1.pair h2)
    exact isPlainMachine_iff.mpr (hf.comp Primrec.fst).to_comp.partrec
  obtain ⟨cM, hcM⟩ := plainComplexity_le_of_isPlainMachine hM
  refine ⟨cM + 2, fun m n hmn ↦ ?_⟩
  let k := Nat.log2 n + 1
  have hn_lt : n < 2 ^ k := Nat.lt_log2_self
  have hm_lt : m < 2 ^ k := lt_of_le_of_lt hmn hn_lt
  let p : List Bool := padBits k m ++ padBits k n
  have hplen : p.length = 2 * k := by simp [p]; ring
  have hk_div : p.length / 2 = k := by rw [hplen]; omega
  have hmem : pairStrings (natAsString m) (natAsString n) ∈ M p [] := by
    simp only [M, hk_div, p, List.take_left', List.drop_left', length_padBits,
      ofBits_padBits_of_lt hm_lt, ofBits_padBits_of_lt hn_lt, Part.mem_some_iff]
  have hle := hcM p (pairStrings (natAsString m) (natAsString n)) hmem
  rw [plainComplexityPair_def]; omega

end DeviationHelpers

section SqrtDeviationAndCorollaries

/-- Square-root deviation sandwich for partial-extractor input lengths: if `k ≥ 1`, `α ∈ (0, 1)`,
`β ≥ thresholdRatio k α`, and `f, Γ, d` witness `(α, β) ∈ EXTp k`, then
`(β / α) * n - C ≤ f n ≤ (k / (1 + (k - 1) * α)) * n + √n + C` for a constant `C`. -/
theorem thm_sqrt_deviation {k : ℕ} {α β : ℝ} (hk : 1 ≤ k)
    (hα0 : 0 < α) (hα1 : α < 1) (hge : thresholdRatio k α ≤ β)
    {f : ℕ → ℕ} {Γ : Fin k → List Bool →. List Bool} {d : ℕ}
    (hf : Computable f) (hinj : Function.Injective f) (hΓ : ∀ i : Fin k, Partrec (Γ i))
    (hspec : ∀ (n : ℕ) (σ : List Bool), σ.length = f n →
      (∀ (i : Fin k) (τ : List Bool), τ ∈ Γ i σ → τ.length = n) ∧
      (α * (σ.length : ℝ) + (d : ℝ) ≤ (plainComplexity σ : ℝ) →
        ∃ (i : Fin k) (τ : List Bool), τ ∈ Γ i σ ∧
          β * (τ.length : ℝ) - (d : ℝ) ≤ (plainComplexity τ : ℝ))) :
    ∃ C : ℝ, ∀ n : ℕ,
      (β / α) * (n : ℝ) - C ≤ (f n : ℝ) ∧
        (f n : ℝ) ≤ ((k : ℝ) / (1 + ((k : ℝ) - 1) * α)) * (n : ℝ) + Real.sqrt (n : ℝ) + C := by
  obtain ⟨C₁, hC₁⟩ := rem_lb2 hα0 hα1 hinj hΓ hspec
  suffices hup : ∃ C₂ : ℝ, ∀ n : ℕ,
      (f n : ℝ) ≤ ((k : ℝ) / (1 + ((k : ℝ) - 1) * α)) * (n : ℝ) + Real.sqrt (n : ℝ) + C₂ by
    obtain ⟨C₂, hC₂⟩ := hup
    exact ⟨max C₁ C₂, fun n ↦ ⟨by linarith [hC₁ n, le_max_left C₁ C₂],
      by linarith [hC₂ n, le_max_right C₁ C₂]⟩⟩
  by_contra hnot; push Not at hnot
  let αhat : ℝ := thresholdRatio k α
  have hαhat_mem := thresholdRatio_mem_Ioo hk hα0 hα1
  have hαhat0 : 0 < αhat := hαhat_mem.1
  have hαhat1 : αhat < 1 := hαhat_mem.2
  have hden_pos : 0 < 1 + ((k : ℝ) - 1) * α := one_add_sub_one_mul_pos hk hα0.le
  have hratio : αhat / α = (k : ℝ) / (1 + ((k : ℝ) - 1) * α) := by
    dsimp only [αhat]; rw [thresholdRatio_def]; field_simp [hα0.ne', hden_pos.ne']
  have hident : (1 - αhat) * (k : ℝ) = (1 - α) * (αhat / α) := by
    rw [hratio, ← mul_div_assoc, eq_div_iff hden_pos.ne']
    dsimp only [αhat]
    rw [thresholdRatio_def]
    have h1 : (1 - (k : ℝ) * α / (1 + ((k : ℝ) - 1) * α)) * (1 + ((k : ℝ) - 1) * α) =
        1 - α := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hden_pos.ne']; ring
    calc (1 - (k : ℝ) * α / (1 + ((k : ℝ) - 1) * α)) * (k : ℝ) * (1 + ((k : ℝ) - 1) * α)
        = ((1 - (k : ℝ) * α / (1 + ((k : ℝ) - 1) * α)) * (1 + ((k : ℝ) - 1) * α)) *
            (k : ℝ) := by ring
      _ = (1 - α) * (k : ℝ) := by rw [h1]
  let D : ℕ → Finset (List Bool) := fun n ↦ (wordsOfLength (f n)).toFinset
  have hD_comp : ∃ L : ℕ → List (List Bool), Computable L ∧ ∀ n, (L n).toFinset = D n :=
    ⟨fun n ↦ wordsOfLength (f n), primrec_wordsOfLength.to_comp.comp hf, fun _ ↦ rfl⟩
  have hD_ne : ∀ n, (D n).Nonempty := fun n ↦
    Finset.card_pos.mp (by rw [card_wordsOfLength_toFinset_dev]; positivity)
  have hD_len : ∀ (n : ℕ) (i : Fin k) (x τ : List Bool), x ∈ D n → τ ∈ Γ i x → τ.length = n :=
    fun n i x τ hx hτ ↦ (hspec n x (mem_wordsOfLength.mp (List.mem_toFinset.mp hx))).1 i τ hτ
  let φ : ℕ → ℕ := fun n ↦ min n (Nat.ceil (αhat * (n : ℝ) - 5 * Real.logb 2 (n : ℝ)))
  have hφ : ∀ n, φ n ≤ n := fun n ↦ min_le_left _ _
  obtain ⟨dL, hdL⟩ := lem_negative_partial_two hD_comp hD_ne hΓ hD_len hφ
  obtain ⟨cP, hcP⟩ := plainComplexityPair_le_of_le
  let B₀ : ℝ := max (5 * (k : ℝ) + 1) ((k : ℝ) + (dL : ℝ) + (d : ℝ) + 2 * (cP : ℝ) + 3)
  obtain ⟨N₁, hN₁⟩ := logb_two_le_sqrt_mul (sub_pos.mpr hα1) B₀
  obtain ⟨N₂, hN₂⟩ := logb_two_le_sqrt_mul hαhat0 (5 : ℝ)
  let N_log : ℕ := 2 ^ (2 * cP + dL + d + 2)
  let N₀ : ℕ := max (max N₁ N₂) (max N_log 4)
  let M : ℝ := ∑ i ∈ Finset.range N₀, (f i : ℝ) + 1
  obtain ⟨n, hn_gt⟩ := hnot M
  have hn_ge : N₀ ≤ n := by
    by_contra hlt; push Not at hlt
    have hle : (f n : ℝ) ≤ ∑ i ∈ Finset.range N₀, (f i : ℝ) :=
      Finset.single_le_sum (f := fun i ↦ (f i : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
        (Finset.mem_range.mpr hlt)
    have hnn1 : 0 ≤ ((k : ℝ) / (1 + ((k : ℝ) - 1) * α)) * (n : ℝ) := by positivity
    have hnn2 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    linarith
  have hn1 : 1 ≤ n := by
    have := (le_max_right N_log 4).trans ((le_max_right _ _).trans hn_ge); omega
  have hlogb_ge : (2 * (cP : ℝ) + (dL : ℝ) + (d : ℝ) + 2) ≤ Real.logb 2 (n : ℝ) := by
    have hpow : ((2 ^ (2 * cP + dL + d + 2) : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_max_left N_log 4).trans ((le_max_right _ _).trans hn_ge)
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one] at h1
    push_cast at h1; exact h1
  have hlogb_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn1)
  have htarget_nn : 0 ≤ αhat * (n : ℝ) - 5 * Real.logb 2 (n : ℝ) := by
    have h2 := hN₂ n ((le_max_right N₁ N₂).trans ((le_max_left _ _).trans hn_ge))
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (n : ℝ)), Real.sqrt_nonneg (n : ℝ)]
    linarith [mul_le_mul_of_nonneg_left hsqrt_le hαhat0.le]
  have htarget_lt : αhat * (n : ℝ) - 5 * Real.logb 2 (n : ℝ) < (n : ℝ) := by
    have h1 : αhat * (n : ℝ) < 1 * (n : ℝ) :=
      mul_lt_mul_of_pos_right hαhat1 (by exact_mod_cast (by omega : 0 < n))
    linarith
  have hφ_eq : φ n = Nat.ceil (αhat * (n : ℝ) - 5 * Real.logb 2 (n : ℝ)) :=
    min_eq_right (Nat.ceil_le.mpr htarget_lt.le)
  have hφ_ge : αhat * (n : ℝ) - 5 * Real.logb 2 (n : ℝ) ≤ (φ n : ℝ) := by
    rw [hφ_eq]; exact Nat.le_ceil _
  have hφ_lt : (φ n : ℝ) < αhat * (n : ℝ) - 5 * Real.logb 2 (n : ℝ) + 1 := by
    rw [hφ_eq]; exact Nat.ceil_lt_add_one htarget_nn
  obtain ⟨x, hxD, hxC_gt, hx_gam⟩ := hdL n
  have hxlen : x.length = f n := mem_wordsOfLength.mp (List.mem_toFinset.mp hxD)
  have hlogD : Real.logb 2 (#(D n) : ℝ) = (f n : ℝ) := by
    rw [card_wordsOfLength_toFinset_dev, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hlogD, show ((n - φ n + 1 : ℕ) : ℝ) = (n : ℝ) - (φ n : ℝ) + 1 by
    rw [Nat.cast_add, Nat.cast_sub (hφ n), Nat.cast_one]] at hxC_gt
  have hfn_ge : (αhat / α) * (n : ℝ) + Real.sqrt (n : ℝ) ≤ (f n : ℝ) := by
    rw [hratio]
    have hM0 : 0 ≤ M := by
      dsimp only [M]; linarith [Finset.sum_nonneg (s := Finset.range N₀) (f := fun i ↦ (f i : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _)]
    linarith
  have hdom := hN₁ n ((le_max_left N₁ N₂).trans ((le_max_left _ _).trans hn_ge))
  have hC_ge : α * (x.length : ℝ) + (d : ℝ) ≤ (plainComplexity x : ℝ) := by
    rw [hxlen]
    have h2 : ((n : ℝ) - (φ n : ℝ) + 1) * (k : ℝ) ≤
        (1 - αhat) * (k : ℝ) * (n : ℝ) + 5 * (k : ℝ) * Real.logb 2 (n : ℝ) + (k : ℝ) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have h3 : (f n : ℝ) - (1 - αhat) * (k : ℝ) * (n : ℝ) =
        α * (f n : ℝ) + (1 - α) * ((f n : ℝ) - (αhat / α) * (n : ℝ)) := by rw [hident]; ring
    have h4 := mul_le_mul_of_nonneg_left
      (show Real.sqrt (n : ℝ) ≤ (f n : ℝ) - (αhat / α) * (n : ℝ) by linarith)
      (sub_nonneg.mpr hα1.le)
    have h5 : 5 * (k : ℝ) * Real.logb 2 (n : ℝ) + (k : ℝ) + (dL : ℝ) + (d : ℝ) ≤
        Real.logb 2 (n : ℝ) * B₀ + B₀ := by
      have hB1 : 5 * (k : ℝ) ≤ B₀ := by
        dsimp only [B₀]
        linarith [le_max_left (5 * (k : ℝ) + 1)
          ((k : ℝ) + (dL : ℝ) + (d : ℝ) + 2 * (cP : ℝ) + 3)]
      have hB2 : (k : ℝ) + (dL : ℝ) + (d : ℝ) ≤ B₀ := by
        dsimp only [B₀]
        have : (0 : ℝ) ≤ (cP : ℝ) := Nat.cast_nonneg cP
        linarith [le_max_right (5 * (k : ℝ) + 1)
          ((k : ℝ) + (dL : ℝ) + (d : ℝ) + 2 * (cP : ℝ) + 3)]
      linarith [mul_le_mul_of_nonneg_left hB1 hlogb_nn]
    linarith
  obtain ⟨i, τ, hτ, hτC⟩ := (hspec n x hxlen).2 hC_ge
  rw [(hspec n x hxlen).1 i τ hτ] at hτC
  have hτ_lt := hx_gam i τ hτ
  have hpair_R : (plainComplexityPair (natAsString (φ n)) (natAsString n) : ℝ) ≤
      2 * Real.logb 2 (n : ℝ) + (cP : ℝ) := by
    have h1 : (plainComplexityPair (natAsString (φ n)) (natAsString n) : ℝ) ≤
        2 * (Nat.log2 n : ℝ) + (cP : ℝ) := by exact_mod_cast hcP (φ n) n (hφ n)
    linarith [logb_two_natLog2_le hn1]
  have hβ_ge : αhat * (n : ℝ) ≤ β * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hge (Nat.cast_nonneg n)
  linarith

/-- Impossibility of partial single-source extraction above the threshold curve: for every `k ≥ 1`,
if `thresholdRatio k α < β`, then `(α, β) ∉ EXTp k`. -/
theorem cor_partial_not_of_gt {k : ℕ} {α β : ℝ} (hk : 1 ≤ k)
    (hgt : thresholdRatio k α < β) : (α, β) ∉ EXTp k := by
  intro hmem
  have hbounds := mem_EXTp_iff.mp hmem
  have hα0 : 0 ≤ α := hbounds.2.1.1
  have hβ0 : 0 ≤ β := hbounds.2.2.1.1
  have hα1 : α < 1 := by
    rcases eq_or_lt_of_le hbounds.2.1.2 with rfl | hlt
    · rw [thresholdRatio_one_right hk] at hgt
      linarith [hbounds.2.2.1.2]
    · exact hlt
  have hpos_case : ∀ {α' β' : ℝ}, 0 < α' → α' < 1 →
      thresholdRatio k α' < β' → (α', β') ∉ EXTp k := by
    intro α' β' hα'0 hα'1 hgt' hmem'
    rw [mem_EXTp_iff] at hmem'
    rcases hmem' with ⟨_, _, _, f, Γ, d, hf, hinj, hΓ, hspec⟩
    obtain ⟨C, hC⟩ := thm_sqrt_deviation hk hα'0 hα'1 hgt'.le hf hinj hΓ hspec
    have hden_pos : 0 < 1 + ((k : ℝ) - 1) * α' := one_add_sub_one_mul_pos hk hα'0.le
    let δ : ℝ := β' / α' - (k : ℝ) / (1 + ((k : ℝ) - 1) * α')
    have hgap : 0 < δ := by
      have h1 : thresholdRatio k α' / α' = (k : ℝ) / (1 + ((k : ℝ) - 1) * α') := by
        rw [thresholdRatio_def]; field_simp [hα'0.ne', hden_pos.ne']
      dsimp only [δ]; rw [← h1]; exact sub_pos.mpr (div_lt_div_of_pos_right hgt' hα'0)
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 / δ) ^ 2 + (4 * |C| + 2) / δ)
    have hN_pos : (0 : ℝ) < (N : ℝ) := (by positivity : (0 : ℝ) < _).trans hN
    have hsqrt_lt : 2 / δ < Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / δ)]
      have hnn : (0 : ℝ) ≤ (4 * |C| + 2) / δ := by positivity
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have h1 : 2 * Real.sqrt (N : ℝ) < δ * (N : ℝ) := by
      have h0 : 2 < δ * Real.sqrt (N : ℝ) := by
        have := (div_lt_iff₀ hgap).mp hsqrt_lt; linarith
      have hmul := mul_lt_mul_of_pos_right h0 (Real.sqrt_pos.mpr hN_pos)
      rwa [mul_assoc, Real.mul_self_sqrt hN_pos.le] at hmul
    have h2 : 4 * |C| + 2 < δ * (N : ℝ) := by
      have hnn : (0 : ℝ) ≤ (2 / δ) ^ 2 := by positivity
      have := (div_lt_iff₀ hgap).mp (show (4 * |C| + 2) / δ < (N : ℝ) by linarith)
      linarith
    have hcomb := hC N
    have hdiff : δ * (N : ℝ) ≤ Real.sqrt (N : ℝ) + 2 * C := by dsimp only [δ]; linarith
    linarith [le_abs_self C, Real.sqrt_nonneg (N : ℝ)]
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · simp only [thresholdRatio_zero_right] at hgt
    let α' : ℝ := min (1 / 2) (β / (2 * (k : ℝ)))
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hα'0 : 0 < α' := lt_min (by norm_num) (by positivity)
    have hα'1 : α' < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hden_ge1 : 1 ≤ 1 + ((k : ℝ) - 1) * α' := by
      have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hk); nlinarith
    have hgt' : thresholdRatio k α' < β := by
      rw [thresholdRatio_def]
      have hle1 : (k : ℝ) * α' / (1 + ((k : ℝ) - 1) * α') ≤ (k : ℝ) * α' :=
        div_le_self (by positivity) hden_ge1
      have hle3 : (k : ℝ) * α' ≤ β / 2 := by
        have := mul_le_mul_of_nonneg_left (min_le_right (1 / 2) (β / (2 * (k : ℝ)))) hk_pos.le
        have heq : (k : ℝ) * (β / (2 * (k : ℝ))) = β / 2 := by field_simp [hk_pos.ne']
        linarith
      linarith
    exact hpos_case hα'0 hα'1 hgt' (EXTp.mono hmem hα'0.le hα'1.le hβ0 le_rfl)
  · exact hpos_case hα_pos hα1 hgt hmem

/-- Impossibility of partial single-source extraction above the threshold curve for `k ≥ 2`: if
`thresholdRatio k α < β`, then `(α, β) ∉ EXTp k`. -/
theorem cor_partial_not {k : ℕ} {α β : ℝ} (hk : 2 ≤ k)
    (hgt : thresholdRatio k α < β) : (α, β) ∉ EXTp k :=
  cor_partial_not_of_gt (by omega) hgt

/-- Unconditional equality `EXTp 1 = EXT 1` between single-function partial and total extractor
dimension sets. -/
theorem extp_one_eq_ext_one : EXTp 1 = EXT 1 := by
  refine Set.Subset.antisymm ?_ (EXT_subset_EXTp 1)
  rintro ⟨α, β⟩ hmem
  have hbounds := mem_EXTp_iff.mp hmem
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := hbounds.2.1
  have hβ : β ∈ Set.Icc (0 : ℝ) 1 := hbounds.2.2.1
  by_cases hle : β ≤ α
  · exact ext_of_le le_rfl hα hβ hle
  · push Not at hle
    have hgt : thresholdRatio 1 α < β := by simpa [thresholdRatio_one] using hle
    exact False.elim (cor_partial_not_of_gt le_rfl hgt hmem)

end SqrtDeviationAndCorollaries

section ErrataCounterexamples

private lemma not_two_mul_le_add_sqrt :
    ¬∃ C : ℝ, ∀ n : ℕ, ((2 * n : ℕ) : ℝ) ≤ (n : ℝ) + Real.sqrt (n : ℝ) + C := by
  rintro ⟨C, hC⟩
  let m : ℕ := Nat.ceil (|C| + 2)
  have hm_ge : |C| + 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by linarith [abs_nonneg C]
  have h1 := hC (m * m)
  push_cast at h1
  rw [ ← sq, Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (m : ℝ))] at h1
  nlinarith [le_abs_self C]

/-- Counterexample showing nonemptiness of `D n` in `lem_negative_partial_two` is necessary: for
the computable empty family `D n = ∅`, no witness `x ∈ D n` exists. -/
theorem lem_negative_partial_two_counterexample_empty :
    ∃ (D : ℕ → Finset (List Bool)) (Γ : Fin 1 → List Bool →. List Bool) (φ : ℕ → ℕ),
      (∃ L : ℕ → List (List Bool), Computable L ∧ ∀ n, (L n).toFinset = D n) ∧
      (∀ i : Fin 1, Partrec (Γ i)) ∧
      (∀ (n : ℕ) (i : Fin 1) (x τ : List Bool), x ∈ D n → τ ∈ Γ i x → τ.length = n) ∧
      (∀ n, φ n ≤ n) ∧
      ¬∃ d : ℕ, ∀ n : ℕ, ∃ x ∈ D n,
        Real.logb 2 (#(D n) : ℝ) - ((n - φ n + 1 : ℕ) : ℝ) * (1 : ℝ) - (d : ℝ) <
          (plainComplexity x : ℝ) := by
  refine ⟨fun _ ↦ ∅, fun _ _ ↦ Part.none, fun _ ↦ 0,
    ⟨fun _ ↦ [], Computable.const [], fun _ ↦ rfl⟩,
    fun _ ↦ Partrec.none, fun _ _ _ _ hx ↦ False.elim (Finset.notMem_empty _ hx),
    fun _ ↦ Nat.zero_le _, ?_⟩
  rintro ⟨d, hd⟩
  obtain ⟨x, hx, _⟩ := hd 0
  exact Finset.notMem_empty x hx

/-- Counterexample showing `0 < α` in `thm_sqrt_deviation` is necessary: at `(α, β) = (0, 0)`,
`f n = 2 * n` witnesses `(0, 0) ∈ EXTp 1` with `thresholdRatio 1 0 ≤ 0`, yet violates
`f n ≤ n + √n + O(1)`. -/
theorem thm_sqrt_deviation_counterexample_alpha_zero :
    ∃ (f : ℕ → ℕ) (Γ : Fin 1 → List Bool →. List Bool) (d : ℕ),
      thresholdRatio 1 (0 : ℝ) ≤ (0 : ℝ) ∧
      Computable f ∧ Function.Injective f ∧ (∀ i : Fin 1, Partrec (Γ i)) ∧
      (∀ (n : ℕ) (σ : List Bool), σ.length = f n →
        (∀ (i : Fin 1) (τ : List Bool), τ ∈ Γ i σ → τ.length = n) ∧
        ((0 : ℝ) * (σ.length : ℝ) + (d : ℝ) ≤ (plainComplexity σ : ℝ) →
          ∃ (i : Fin 1) (τ : List Bool), τ ∈ Γ i σ ∧
            (0 : ℝ) * (τ.length : ℝ) - (d : ℝ) ≤ (plainComplexity τ : ℝ))) ∧
      ¬∃ C : ℝ, ∀ n : ℕ,
        (f n : ℝ) ≤ ((1 : ℝ) / (1 + ((1 : ℝ) - 1) * (0 : ℝ))) * (n : ℝ) +
          Real.sqrt (n : ℝ) + C := by
  have hΓ0 : Partrec (fun σ : List Bool ↦ Part.some (σ.take (σ.length / 2))) :=
    (Primrec.list_take.comp (Primrec.nat_div.comp Primrec.list_length (Primrec.const 2))
      Primrec.id).to_comp.partrec
  refine ⟨fun n ↦ 2 * n, fun _ σ ↦ Part.some (σ.take (σ.length / 2)), 0,
    by simp, Primrec.nat_double.to_comp,
    fun a b hab ↦ by dsimp only at hab; omega, fun _ ↦ hΓ0,
    fun n σ hlen ↦ ⟨?_, fun _ ↦ ?_⟩, ?_⟩
  · intro _ τ hτ
    rw [Part.mem_some_iff] at hτ; subst hτ; simp [hlen]; omega
  · refine ⟨0, σ.take (σ.length / 2), Part.mem_some _, ?_⟩
    simp
  · simpa using not_two_mul_le_add_sqrt

/-- Counterexample showing `α < 1` in `thm_sqrt_deviation` is necessary: at `(α, β) = (1, 1)`,
`f n = 2 * n` witnesses `(1, 1) ∈ EXTp 1` with `thresholdRatio 1 1 ≤ 1`, yet violates
`f n ≤ n + √n + O(1)`. -/
theorem thm_sqrt_deviation_counterexample_alpha_one :
    ∃ (f : ℕ → ℕ) (Γ : Fin 1 → List Bool →. List Bool) (d : ℕ),
      thresholdRatio 1 (1 : ℝ) ≤ (1 : ℝ) ∧
      Computable f ∧ Function.Injective f ∧ (∀ i : Fin 1, Partrec (Γ i)) ∧
      (∀ (n : ℕ) (σ : List Bool), σ.length = f n →
        (∀ (i : Fin 1) (τ : List Bool), τ ∈ Γ i σ → τ.length = n) ∧
        ((1 : ℝ) * (σ.length : ℝ) + (d : ℝ) ≤ (plainComplexity σ : ℝ) →
          ∃ (i : Fin 1) (τ : List Bool), τ ∈ Γ i σ ∧
            (1 : ℝ) * (τ.length : ℝ) - (d : ℝ) ≤ (plainComplexity τ : ℝ))) ∧
      ¬∃ C : ℝ, ∀ n : ℕ,
        (f n : ℝ) ≤ ((1 : ℝ) / (1 + ((1 : ℝ) - 1) * (1 : ℝ))) * (n : ℝ) +
          Real.sqrt (n : ℝ) + C := by
  obtain ⟨c_len, hc_len⟩ := plainComplexity_le_length
  have hΓ0 : Partrec (fun σ : List Bool ↦ Part.some (σ.take (σ.length / 2))) :=
    (Primrec.list_take.comp (Primrec.nat_div.comp Primrec.list_length (Primrec.const 2))
      Primrec.id).to_comp.partrec
  refine ⟨fun n ↦ 2 * n, fun _ σ ↦ Part.some (σ.take (σ.length / 2)), c_len + 1,
    by simp, Primrec.nat_double.to_comp,
    fun a b hab ↦ by dsimp only at hab; omega, fun _ ↦ hΓ0,
    fun n σ hlen ↦ ⟨?_, fun hC ↦ ?_⟩, ?_⟩
  · intro _ τ hτ
    rw [Part.mem_some_iff] at hτ; subst hτ; simp [hlen]; omega
  · exfalso
    have hle : (plainComplexity σ : ℝ) ≤ (σ.length : ℝ) + (c_len : ℝ) := by
      exact_mod_cast hc_len σ
    push_cast at hC; linarith
  · simpa using not_two_mul_le_add_sqrt

end ErrataCounterexamples

end Papers.arxiv_1806_05936

end

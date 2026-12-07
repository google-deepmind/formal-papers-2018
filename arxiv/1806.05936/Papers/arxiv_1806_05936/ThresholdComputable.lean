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

public import Papers.arxiv_1806_05936.ComputableScaling

import PaperLib.Computability.ComputableAnalysis.OracleReal
import PaperLib.Computability.KolmogorovComplexity.PrefixCode
import PaperLib.Computability.KolmogorovComplexity.PrefixMachine
import PaperLib.Computability.KolmogorovComplexity.Symmetry
import PaperLib.Computability.Primrec.NormalForm

/-!
# Computable Threshold Partial Extractors (Theorem 4.4)

This module formalizes Theorem 4.4 of `arXiv:1806.05936v2`, showing that for every `k ≥ 1` and
computable `α, β ∈ (0, 1)` on the critical curve `β = thresholdRatio k α`, there exist `k` partial
computable dimension extractors on input length `⌊(β / α) * n⌋`:

- `Papers.arxiv_1806_05936.thm_threshold_computable`: inductive construction of `Γ₁, …, Γₖ` via
  Kolmogorov padding and prefix truncation.
- `Papers.arxiv_1806_05936.mem_EXTp_of_threshold_computable`: immediate membership corollary
  `(α, β) ∈ EXTp k`.

## Source correspondence

- `dimension_extractors_6.tex`, Section 4, Theorem 4.4 (L1041–1071).
- Adapted from `arXiv:1806.05936v2`.

## Formalization Notes

- At L1063 of Theorem 4.4, recovering `x` from `x⁻` and the dropped bits on a plain machine
  requires knowing `n` (an unconditional `C(x) ≤ C(x⁻) + |suf| + O(1)` fails for plain complexity);
  we instead apply Corollary 2.3 (`cor_seq_ceC_add`) to the uniformly c.e. sets
  `U_n = {x ∈ {0, 1}^{f₂ n} | C(x⁻) < ⌈β n⌉ + e}`, directly yielding `C(x) ≤ n + e + O(1)`.
-/

public section

namespace Papers.arxiv_1806_05936

open Computability Encodable Denumerable
open scoped Finset

section ThresholdHelpers

private lemma length_wordsOfLength_thr (n : ℕ) : (wordsOfLength n).length = 2 ^ n := by
  induction n with
  | zero => simp [wordsOfLength_zero]
  | succ n ih =>
    rw [wordsOfLength_succ, List.length_append, List.length_map, List.length_map, ih]
    ring

private lemma card_wordsOfLength_toFinset_thr (n : ℕ) :
    (wordsOfLength n).toFinset.card = 2 ^ n := by
  rw [List.toFinset_card_of_nodup (nodup_wordsOfLength n), length_wordsOfLength_thr]

private lemma isComputablePoint_div_thr {x y : ℝ} (hx : cauchyRepReal.IsComputablePoint x)
    (hy : cauchyRepReal.IsComputablePoint y) (hy0 : y ≠ 0) :
    cauchyRepReal.IsComputablePoint (x / y) := by
  have hx' := isOracleComputableReal_iff_isComputablePoint_cauchyRepReal.mpr hx
  have hf : IsOracleComputableOn (fun z : ℝ ↦ x / z) {y} :=
    (isOracleComputableOn_const hx' {y}).div (isOracleComputableOn_id {y})
      fun z hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hy0
  exact hf.isComputablePoint_apply rfl hy

private lemma isComputablePoint_natCast_thr (n : ℕ) :
    cauchyRepReal.IsComputablePoint (n : ℝ) := by
  simpa using isComputablePoint_cauchyRepReal_rat (n : ℚ)

private lemma strictMono_natFloor_mul {r : ℝ} (hr : 1 ≤ r) :
    StrictMono (fun n : ℕ ↦ Nat.floor (r * (n : ℝ))) := by
  intro a b hab
  dsimp only
  have hfa : (Nat.floor (r * (a : ℝ)) : ℝ) ≤ r * (a : ℝ) :=
    Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg a))
  have habR : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
  have hstep : ((Nat.floor (r * (a : ℝ)) + 1 : ℕ) : ℝ) ≤ r * (b : ℝ) := by
    push_cast; nlinarith
  have hnat : Nat.floor (r * (a : ℝ)) + 1 ≤ Nat.floor (r * (b : ℝ)) := Nat.le_floor hstep
  omega

private lemma threshold_step_params {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (heq : β = thresholdRatio (k + 1) α) :
    let γ : ℝ := β / ((k : ℝ) - ((k : ℝ) - 1) * β)
    0 < γ ∧ γ < 1 ∧ β = thresholdRatio k γ ∧
      β / α = (k : ℝ) + 1 - (k : ℝ) * β ∧
      β / γ = (k : ℝ) - ((k : ℝ) - 1) * β := by
  intro γ
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdenγ_pos : 0 < (k : ℝ) - ((k : ℝ) - 1) * β := by nlinarith
  have hdenα_pos : 0 < 1 + (k : ℝ) * α := by positivity
  have hγ0 : 0 < γ := div_pos hβ0 hdenγ_pos
  have hγ1 : γ < 1 := (div_lt_one hdenγ_pos).mpr (by nlinarith)
  have hβ_eq : β = ((k : ℝ) + 1) * α / (1 + (k : ℝ) * α) := by
    rw [heq, thresholdRatio_def]; push_cast; ring_nf
  have hba : β / α = (k : ℝ) + 1 - (k : ℝ) * β := by
    have h1 : β * (1 + (k : ℝ) * α) = ((k : ℝ) + 1) * α := (eq_div_iff hdenα_pos.ne').mp hβ_eq
    field_simp [hα0.ne']; linarith
  have hbg : β / γ = (k : ℝ) - ((k : ℝ) - 1) * β := by
    dsimp only [γ]; field_simp [hβ0.ne', hdenγ_pos.ne']
  have hthr : β = thresholdRatio k γ := by
    rw [thresholdRatio_def]
    have hden_k : 0 < 1 + ((k : ℝ) - 1) * γ := one_add_sub_one_mul_pos hk hγ0.le
    rw [eq_div_iff hden_k.ne']
    have hmul : (1 + ((k : ℝ) - 1) * γ) * ((k : ℝ) - ((k : ℝ) - 1) * β) = (k : ℝ) := by
      dsimp only [γ]; field_simp [hdenγ_pos.ne']; ring
    have hmul2 : β * ((1 + ((k : ℝ) - 1) * γ) * ((k : ℝ) - ((k : ℝ) - 1) * β)) =
        ((k : ℝ) * γ) * ((k : ℝ) - ((k : ℝ) - 1) * β) := by
      rw [hmul]; dsimp only [γ]; rw [mul_assoc, div_mul_cancel₀ _ hdenγ_pos.ne']; ring
    exact mul_right_cancel₀ hdenγ_pos.ne' (by linarith)
  exact ⟨hγ0, hγ1, hthr, hba, hbg⟩

private lemma exists_plainComplexity_recover_prefix_const :
    ∃ c : ℕ, ∀ (p x : List Bool) (n : ℕ), x ∈ univPlainMachine p [] →
      plainComplexity x ≤ plainComplexity (p.take n) + 2 * (p.drop n).length + c := by
  have hU := isPlainMachine_iff.mp isPlainMachine_univPlainMachine
  let M : List Bool → List Bool →. List Bool := fun u _ ↦
    (Part.ofOption (unpairStrings u)).bind fun sq ↦
      (univPlainMachine sq.2 []).bind fun pre ↦ univPlainMachine (pre ++ sq.1) []
  have hM : IsPlainMachine M := by
    have hunp : Partrec (fun uy : List Bool × List Bool ↦ Part.ofOption (unpairStrings uy.1)) :=
      (primrec_unpairStrings.to_comp.comp Computable.fst).ofOption
    have hstep1 : Partrec (fun a : (List Bool × List Bool) × (List Bool × List Bool) ↦
        univPlainMachine a.2.2 []) :=
      Partrec₂.comp hU (Computable.snd.comp Computable.snd) (Computable.const [])
    have hstep2 : Partrec (fun b : ((List Bool × List Bool) × (List Bool × List Bool)) × List Bool ↦
        univPlainMachine (b.2 ++ b.1.2.1) []) :=
      Partrec₂.comp hU
        (Primrec.list_append.to_comp.comp Computable.snd
          (Computable.fst.comp (Computable.snd.comp Computable.fst)))
        (Computable.const [])
    exact isPlainMachine_iff.mpr (hunp.bind (hstep1.bind hstep2.to₂).to₂)
  obtain ⟨cM, hcM⟩ := plainComplexity_le_of_isPlainMachine hM
  refine ⟨cM + 1, fun p x n hx ↦ ?_⟩
  obtain ⟨q, hqlen, hqmem⟩ := exists_prog_plainComplexity (p.take n)
  let s : List Bool := p.drop n
  let u : List Bool := pairStrings s q
  have humem : x ∈ M u [] := by
    dsimp only [M]
    rw [unpairStrings_pairStrings, Part.mem_bind_iff]
    refine ⟨(s, q), Part.mem_ofOption.mpr rfl, Part.mem_bind_iff.mpr ⟨p.take n, hqmem, ?_⟩⟩
    simpa [s, List.take_append_drop] using hx
  have hle := hcM u x humem
  have hulen : u.length = 2 * (p.drop n).length + 1 + q.length := by
    simp [u, s, length_pairStrings]; omega
  omega

private lemma rePred_plainComplexity_lt :
    REPred (fun yB : List Bool × ℕ ↦ plainComplexity yB.1 < yB.2) := by
  obtain ⟨cU, hcU⟩ := exists_evalPlainCode_eq isPlainMachine_univPlainMachine
  have hR : PrimrecRel (fun (yB : List Bool × ℕ) (s : ℕ) ↦
      (binaryWordEquiv s.unpair.1).length < yB.2 ∧
        evalPlainStep cU (binaryWordEquiv s.unpair.1) [] s.unpair.2 = some yB.1) := by
    have hp : Primrec (fun p : (List Bool × ℕ) × ℕ ↦ binaryWordEquiv p.2.unpair.1) :=
      primrec_binaryWordEquiv.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
    have ht : Primrec (fun p : (List Bool × ℕ) × ℕ ↦ p.2.unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
    have hlt : PrimrecPred (fun p : (List Bool × ℕ) × ℕ ↦
        (binaryWordEquiv p.2.unpair.1).length < p.1.2) :=
      Primrec.nat_lt.comp (Primrec.list_length.comp hp) (Primrec.snd.comp Primrec.fst)
    have hev : PrimrecPred (fun p : (List Bool × ℕ) × ℕ ↦
        evalPlainStep cU (binaryWordEquiv p.2.unpair.1) [] p.2.unpair.2 = some p.1.1) :=
      Primrec.eq.comp
        ((primrec_evalPlainStep_code cU).comp ((hp.pair (Primrec.const [])).pair ht))
        (Primrec.option_some.comp (Primrec.fst.comp Primrec.fst))
    exact hlt.and hev
  refine rePred_iff_exists_primrecRel.mpr ⟨_, hR, fun ⟨y, B⟩ ↦ ?_⟩
  constructor
  · intro hlt
    dsimp only at hlt
    obtain ⟨p, hplen, hpmem⟩ := exists_prog_plainComplexity y
    rw [← hcU] at hpmem
    obtain ⟨t, ht⟩ := exists_mem_evalPlainStep_of_mem_evalPlainCode hpmem
    refine ⟨Nat.pair (binaryWordEquiv.symm p) t, ?_, ?_⟩
    · simp only [Nat.unpair_pair, Equiv.apply_symm_apply]; omega
    · simpa [Nat.unpair_pair, Equiv.apply_symm_apply, Option.mem_def] using ht
  · rintro ⟨s, hlen, hev⟩
    have hmem : y ∈ univPlainMachine (binaryWordEquiv s.unpair.1) [] := by
      rw [← hcU]
      exact mem_evalPlainCode_of_mem_evalPlainStep (Option.mem_def.mpr hev)
    exact (plainComplexity_le hmem).trans_lt hlen

end ThresholdHelpers

section TheoremThresholdComputable

/-- Achievability of partial single-source extraction on the threshold curve at computable
parameters: for `k ≥ 1` and computable `α, β ∈ (0, 1)` satisfying `β = thresholdRatio k α`, there
exist `k` partial computable extractors `Γ_1, ..., Γ_k` on input length `⌊(β / α) * n⌋` extracting
plain Kolmogorov dimension `β`. -/
theorem thm_threshold_computable {k : ℕ} {α β : ℝ} (hk : 1 ≤ k)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hα_comp : cauchyRepReal.IsComputablePoint α)
    (hβ_comp : cauchyRepReal.IsComputablePoint β)
    (heq : β = thresholdRatio k α) :
    ∃ (Γ : Fin k → List Bool →. List Bool) (d : ℕ),
      (∀ i : Fin k, Partrec (Γ i)) ∧
      ∀ (n : ℕ) (σ : List Bool), σ.length = Nat.floor ((β / α) * (n : ℝ)) →
        (∀ (i : Fin k) (τ : List Bool), τ ∈ Γ i σ → τ.length = n) ∧
        (α * (σ.length : ℝ) + (d : ℝ) ≤ (plainComplexity σ : ℝ) →
          ∃ (i : Fin k) (τ : List Bool), τ ∈ Γ i σ ∧
            β * (τ.length : ℝ) - (d : ℝ) ≤ (plainComplexity τ : ℝ)) := by
  induction k, hk using Nat.le_induction generalizing α β with
  | base =>
    have hβα : β = α := by simpa [thresholdRatio_one] using heq
    subst hβα
    refine ⟨fun _ ↦ Part.some, 0, fun _ ↦ Computable.id.partrec, fun n σ hlen ↦ ?_⟩
    have hlen' : σ.length = n := by
      rw [div_self hα0.ne', one_mul, Nat.floor_natCast] at hlen; exact hlen
    refine ⟨fun _ τ hτ ↦ (Part.mem_some_iff.mp hτ) ▸ hlen', fun hC ↦ ?_⟩
    refine ⟨⟨0, by decide⟩, σ, Part.mem_some _, ?_⟩
    simp only [Nat.cast_zero, add_zero, sub_zero] at hC ⊢; exact hC
  | succ k hk ih =>
    let γ : ℝ := β / ((k : ℝ) - ((k : ℝ) - 1) * β)
    obtain ⟨hγ0, hγ1, hβγ_thr, hba, hbg⟩ := threshold_step_params hk hα0 hβ0 hβ1 heq
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hdenγ_pos : 0 < (k : ℝ) - ((k : ℝ) - 1) * β := by nlinarith
    have hγ_comp : cauchyRepReal.IsComputablePoint γ := by
      have hkC : (k : ℝ) ∈ computableRealSubring :=
        mem_computableRealSubring_iff.mpr (isComputablePoint_natCast_thr k)
      have hβC : β ∈ computableRealSubring := mem_computableRealSubring_iff.mpr hβ_comp
      have hden_comp : cauchyRepReal.IsComputablePoint ((k : ℝ) - ((k : ℝ) - 1) * β) :=
        mem_computableRealSubring_iff.mp (computableRealSubring.sub_mem hkC
          (computableRealSubring.mul_mem
            (computableRealSubring.sub_mem hkC computableRealSubring.one_mem) hβC))
      exact isComputablePoint_div_thr hβ_comp hden_comp hdenγ_pos.ne'
    obtain ⟨Φ, e, hΦ, hΦspec⟩ := ih hγ0 hγ1 hβ0 hβ1 hγ_comp hβ_comp hβγ_thr
    let f₁ (n : ℕ) : ℕ := Nat.floor ((β / γ) * (n : ℝ))
    let f₂ (n : ℕ) : ℕ := Nat.floor ((β / α) * (n : ℝ))
    have hr₁_ge1 : (1 : ℝ) ≤ β / γ := by rw [hbg]; nlinarith
    have hr₂_ge_r₁ : β / γ ≤ β / α := by rw [hbg, hba]; linarith
    have hr₂_ge1 : (1 : ℝ) ≤ β / α := hr₁_ge1.trans hr₂_ge_r₁
    have hf₁_comp : Computable f₁ :=
      computable_natFloor_mul (isComputablePoint_div_thr hβ_comp hγ_comp hγ0.ne') (by linarith)
    have hf₂_comp : Computable f₂ :=
      computable_natFloor_mul (isComputablePoint_div_thr hβ_comp hα_comp hα0.ne') (by linarith)
    have hf₂_inj : Function.Injective f₂ := (strictMono_natFloor_mul hr₂_ge1).injective
    have hf₁_le_f₂ : ∀ n, f₁ n ≤ f₂ n := fun n ↦
      Nat.floor_mono (mul_le_mul_of_nonneg_right hr₂_ge_r₁ (Nat.cast_nonneg n))
    let g (n : ℕ) : ℕ := Nat.ceil (β * (n : ℝ)) + e
    have hg_comp : Computable g :=
      Primrec.nat_add.to_comp.comp (computable_natCeil_mul hβ_comp hβ0.le) (Computable.const e)
    let U : ℕ → Set (List Bool) := fun n ↦
      {x : List Bool | x.length = f₂ n ∧ plainComplexity (x.take (f₁ n)) < g n}
    have hU_RE : REPred (fun p : ℕ × List Bool ↦ p.2 ∈ U p.1) := by
      obtain ⟨rC, hrC_prim, hrC_spec⟩ :=
        rePred_iff_exists_primrec₂_bool.mp rePred_plainComplexity_lt
      let chk : (ℕ × List Bool) →. Unit := fun p ↦
        Nat.rfindOpt fun w ↦
          if p.2.length = f₂ p.1 ∧ rC (p.2.take (f₁ p.1), g p.1) w = true then some () else none
      have hchk : Partrec chk := by
        have hb1 : Computable (fun pw : (ℕ × List Bool) × ℕ ↦
            decide (pw.1.2.length = f₂ pw.1.1)) :=
          Primrec.eq.decide.to_comp.comp
            (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.fst))
            (hf₂_comp.comp (Computable.fst.comp Computable.fst))
        have hb2 : Computable (fun pw : (ℕ × List Bool) × ℕ ↦
            rC (pw.1.2.take (f₁ pw.1.1), g pw.1.1) pw.2) :=
          hrC_prim.to_comp.comp
            ((Primrec.list_take.to_comp.comp
              (hf₁_comp.comp (Computable.fst.comp Computable.fst))
              (Computable.snd.comp Computable.fst)).pair
              (hg_comp.comp (Computable.fst.comp Computable.fst)))
            Computable.snd
        have hb : Computable (fun pw : (ℕ × List Bool) × ℕ ↦
            decide (pw.1.2.length = f₂ pw.1.1) && rC (pw.1.2.take (f₁ pw.1.1), g pw.1.1) pw.2) :=
          Primrec.and.to_comp.comp hb1 hb2
        have hcond : Computable (fun pw : (ℕ × List Bool) × ℕ ↦
            cond (decide (pw.1.2.length = f₂ pw.1.1) &&
              rC (pw.1.2.take (f₁ pw.1.1), g pw.1.1) pw.2) (some ()) none) :=
          Computable.cond hb (Computable.const (some ())) (Computable.const none)
        have hopt : Computable₂ (fun (p : ℕ × List Bool) (w : ℕ) ↦
            if p.2.length = f₂ p.1 ∧ rC (p.2.take (f₁ p.1), g p.1) w = true then some ()
            else none) :=
          Computable.of_eq hcond fun pw ↦ by
            by_cases h1 : pw.1.2.length = f₂ pw.1.1 <;>
              cases h2 : rC (pw.1.2.take (f₁ pw.1.1), g pw.1.1) pw.2 <;> simp [h1, h2]
        exact Partrec.rfindOpt hopt
      refine (Partrec.dom_re hchk).of_eq fun p ↦ ?_
      change (chk p).Dom ↔ p.2.length = f₂ p.1 ∧ plainComplexity (p.2.take (f₁ p.1)) < g p.1
      rw [Nat.rfindOpt_dom, hrC_spec (p.2.take (f₁ p.1), g p.1)]
      constructor
      · rintro ⟨w, ⟨⟩, hw⟩
        split_ifs at hw with h
        · exact ⟨h.1, w, h.2⟩
        · cases hw
      · rintro ⟨hlen, w, hw⟩
        exact ⟨w, (), by simp [hlen, hw]⟩
    have hU_fin : ∀ n ≥ 1, (U n).Finite := fun n _ ↦
      ((wordsOfLength (f₂ n)).toFinset.finite_toSet).subset fun x hx ↦
        List.mem_toFinset.mpr (mem_wordsOfLength.mpr hx.1)
    have hU_card : ∀ n ≥ 1,
        (Nat.card (U n) : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) * (n : ℝ) + ((e + 2 : ℕ) : ℝ)) := by
      intro n hn; classical
      let Ufin : Finset (List Bool) :=
        (wordsOfLength (f₂ n)).toFinset.filter fun x ↦ plainComplexity (x.take (f₁ n)) < g n
      have hU_eq : (Ufin : Set (List Bool)) = U n := by ext x; simp [Ufin, U]
      have hcard_eq : Nat.card (U n) = Ufin.card := by
        rw [← hU_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      let Pref : Finset (List Bool) :=
        (wordsOfLength (f₁ n)).toFinset.filter fun y ↦ plainComplexity y < g n
      let Suf : Finset (List Bool) := (wordsOfLength (f₂ n - f₁ n)).toFinset
      let ψ : List Bool → List Bool × List Bool := fun x ↦ (x.take (f₁ n), x.drop (f₁ n))
      have hψ_inj : Set.InjOn ψ (Ufin : Set (List Bool)) := fun x₁ _ x₂ _ h ↦ by
        rw [← List.take_append_drop (f₁ n) x₁, ← List.take_append_drop (f₁ n) x₂,
          (Prod.mk.inj h).1, (Prod.mk.inj h).2]
      have hψ_maps : Set.MapsTo ψ (Ufin : Set (List Bool)) ((Pref ×ˢ Suf : Finset _) : Set _) := by
        intro x hx; rw [Finset.mem_coe] at hx ⊢
        obtain ⟨hxW, hxC⟩ := Finset.mem_filter.mp hx
        have hxlen : x.length = f₂ n := mem_wordsOfLength.mp (List.mem_toFinset.mp hxW)
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨?_, hxC⟩, ?_⟩
        · rw [List.mem_toFinset, mem_wordsOfLength, List.length_take_of_le (hxlen ▸ hf₁_le_f₂ n)]
        · rw [List.mem_toFinset, mem_wordsOfLength, List.length_drop, hxlen]
      have hcard_prod : Ufin.card ≤ Pref.card * Suf.card := by
        simpa [Finset.card_product] using Finset.card_le_card_of_injOn ψ hψ_maps hψ_inj
      have hg_pos : 1 ≤ g n := by
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have := Nat.ceil_pos.mpr (mul_pos hβ0 hnR)
        dsimp only [g]; omega
      have hPref_card : Pref.card ≤ 2 ^ (g n) := by
        have hlt := fact_measureC (A := Pref) (r := g n - 1) fun y hy ↦ by
          have := (Finset.mem_filter.mp hy).2; omega
        rw [Nat.sub_add_cancel hg_pos] at hlt; exact hlt.le
      have hSuf_card : Suf.card = 2 ^ (f₂ n - f₁ n) := card_wordsOfLength_toFinset_thr (f₂ n - f₁ n)
      have hexp_le : g n + (f₂ n - f₁ n) ≤ n + e + 2 := by
        have hceil_lt := Nat.ceil_lt_add_one (mul_nonneg hβ0.le (Nat.cast_nonneg n))
        have hf₂_le : (f₂ n : ℝ) ≤ (β / α) * (n : ℝ) :=
          Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg n))
        have hf₁_gt : (β / γ) * (n : ℝ) < (f₁ n : ℝ) + 1 := Nat.lt_floor_add_one _
        have hdiff_ratio : β / α - β / γ = 1 - β := by rw [hba, hbg]; ring
        have hR : ((g n + (f₂ n - f₁ n) : ℕ) : ℝ) < ((n + e + 2 : ℕ) : ℝ) := by
          rw [Nat.cast_add, Nat.cast_sub (hf₁_le_f₂ n)]; dsimp only [g]; push_cast
          have : (β / α) * (n : ℝ) - (β / γ) * (n : ℝ) = (1 - β) * (n : ℝ) := by
            rw [← sub_mul, hdiff_ratio]
          linarith
        exact (Nat.cast_lt (α := ℝ).mp hR).le
      have hnat_bound : Nat.card (U n) ≤ 2 ^ (n + e + 2) := by
        rw [hcard_eq]
        calc Ufin.card ≤ Pref.card * Suf.card := hcard_prod
          _ ≤ 2 ^ (g n) * 2 ^ (f₂ n - f₁ n) := by
              rw [hSuf_card]; exact Nat.mul_le_mul_right _ hPref_card
          _ = 2 ^ (g n + (f₂ n - f₁ n)) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ (n + e + 2) := Nat.pow_le_pow_right (by decide) hexp_le
      have hR : (Nat.card (U n) : ℝ) ≤ (2 : ℝ) ^ (n + e + 2) := by exact_mod_cast hnat_bound
      rw [← Real.rpow_natCast] at hR
      refine hR.trans_eq (congrArg ((2 : ℝ) ^ ·) ?_); push_cast; ring
    obtain ⟨cCE, hcCE⟩ :=
      cor_seq_ceC_add (by simpa using isComputablePoint_natCast_thr 1) zero_lt_one (e + 2)
        hU_RE hU_fin hU_card
    obtain ⟨aPad, haPad⟩ := exists_padding_const_plainComplexity
    obtain ⟨cRec, hcRec⟩ := exists_plainComplexity_recover_prefix_const
    obtain ⟨cU, hcU⟩ := exists_evalPlainCode_eq isPlainMachine_univPlainMachine
    let d₀ : ℕ := max aPad (e + 2 + cCE + plainComplexity [] + 1)
    let invF2 (m : ℕ) : Part ℕ :=
      Nat.rfindOpt fun n ↦ if f₂ n = m then some n else none
    have hinvF2_rec : Partrec invF2 := by
      have hcond : Computable (fun p : ℕ × ℕ ↦
          cond (decide (f₂ p.2 = p.1)) (some p.2) none) :=
        Computable.cond
          (Primrec.eq.decide.to_comp.comp (hf₂_comp.comp Computable.snd) Computable.fst)
          (Primrec.option_some.to_comp.comp Computable.snd)
          (Computable.const none)
      have hopt : Computable₂ (fun m n : ℕ ↦ if f₂ n = m then some n else none) :=
        Computable.of_eq hcond fun p ↦ by by_cases h : f₂ p.2 = p.1 <;> simp [h]
      exact Partrec.rfindOpt hopt
    have hinvF2_iff : ∀ n m, m ∈ invF2 (f₂ n) ↔ m = n := by
      intro n m; constructor
      · intro hm
        obtain ⟨n', hn'⟩ := Nat.rfindOpt_spec hm
        split_ifs at hn' with heq'
        · cases hn'; exact hf₂_inj heq'
        · cases hn'
      · intro hmn; subst hmn
        have hdom : (invF2 (f₂ m)).Dom := Nat.rfindOpt_dom.mpr ⟨m, m, by simp⟩
        obtain ⟨n', hn'⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
        split_ifs at hn' with heq'
        · have heq_val : n' = (invF2 (f₂ m)).get hdom := Option.mem_some_iff.mp hn'
          have hn'_eq : n' = m := hf₂_inj heq'
          have hget : (invF2 (f₂ m)).get hdom = m := heq_val.symm.trans hn'_eq
          have hmem_get := Part.get_mem hdom
          rwa [hget] at hmem_get
        · cases hn'
    let findProg (n : ℕ) (x : List Bool) : Part (List Bool) :=
      Nat.rfindOpt fun s ↦
        let p := binaryWordEquiv s.unpair.1
        let t := s.unpair.2
        if n + d₀ ≤ p.length ∧ p.length ≤ n + 2 * d₀ ∧ evalPlainStep cU p [] t = some x then
          some (p.take n)
        else none
    have hfindProg_rec : Partrec₂ findProg := by
      have hp : Primrec (fun a : (ℕ × List Bool) × ℕ ↦ binaryWordEquiv a.2.unpair.1) :=
        primrec_binaryWordEquiv.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
      have ht : Primrec (fun a : (ℕ × List Bool) × ℕ ↦ a.2.unpair.2) :=
        Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
      have hn : Primrec (fun a : (ℕ × List Bool) × ℕ ↦ a.1.1) := Primrec.fst.comp Primrec.fst
      have hx : Primrec (fun a : (ℕ × List Bool) × ℕ ↦ a.1.2) := Primrec.snd.comp Primrec.fst
      have hc1 : PrimrecPred (fun a : (ℕ × List Bool) × ℕ ↦
          a.1.1 + d₀ ≤ (binaryWordEquiv a.2.unpair.1).length) :=
        Primrec.nat_le.comp (Primrec.nat_add.comp hn (Primrec.const d₀))
          (Primrec.list_length.comp hp)
      have hc2 : PrimrecPred (fun a : (ℕ × List Bool) × ℕ ↦
          (binaryWordEquiv a.2.unpair.1).length ≤ a.1.1 + 2 * d₀) :=
        Primrec.nat_le.comp (Primrec.list_length.comp hp)
          (Primrec.nat_add.comp hn (Primrec.const (2 * d₀)))
      have hc3 : PrimrecPred (fun a : (ℕ × List Bool) × ℕ ↦
          evalPlainStep cU (binaryWordEquiv a.2.unpair.1) [] a.2.unpair.2 = some a.1.2) :=
        Primrec.eq.comp
          ((primrec_evalPlainStep_code cU).comp ((hp.pair (Primrec.const [])).pair ht))
          (Primrec.option_some.comp hx)
      have hopt : Primrec₂ (fun (nx : ℕ × List Bool) (s : ℕ) ↦
          let p := binaryWordEquiv s.unpair.1
          let t := s.unpair.2
          if nx.1 + d₀ ≤ p.length ∧ p.length ≤ nx.1 + 2 * d₀ ∧ evalPlainStep cU p [] t = some nx.2
          then some (p.take nx.1) else none) :=
        (Primrec.ite (hc1.and (hc2.and hc3))
          (Primrec.option_some.comp (Primrec.list_take.comp hn hp))
          (Primrec.const none)).to₂
      exact (Partrec.rfindOpt hopt.to_comp).to₂
    let Γlast : List Bool →. List Bool := fun x ↦ (invF2 x.length).bind fun n ↦ findProg n x
    have hΓlast_rec : Partrec Γlast :=
      (hinvF2_rec.comp Primrec.list_length.to_comp).bind
        (hfindProg_rec.comp Computable.snd Computable.fst)
    let Γinit (i : Fin k) : List Bool →. List Bool := fun x ↦
      (invF2 x.length).bind fun n ↦ Φ i (x.take (f₁ n))
    have hΓinit_rec : ∀ i : Fin k, Partrec (Γinit i) := fun i ↦
      (hinvF2_rec.comp Primrec.list_length.to_comp).bind
        ((hΦ i).comp (Primrec.list_take.to_comp.comp (hf₁_comp.comp Computable.snd) Computable.fst))
    let Γ : Fin (k + 1) → List Bool →. List Bool := Fin.lastCases Γlast Γinit
    have hΓ_rec : ∀ i : Fin (k + 1), Partrec (Γ i) := fun i ↦ by
      refine Fin.lastCases ?_ ?_ i
      · simpa only [Γ, Fin.lastCases_last] using hΓlast_rec
      · intro j; simpa only [Γ, Fin.lastCases_castSucc] using hΓinit_rec j
    let D : ℕ := max (e + 1) (4 * d₀ + cRec + 2)
    refine ⟨Γ, D, hΓ_rec, fun n σ hσlen ↦ ?_⟩
    have hlen_all : ∀ (i : Fin (k + 1)) (τ : List Bool), τ ∈ Γ i σ → τ.length = n := by
      intro i τ hτ
      refine Fin.lastCases ?_ ?_ i hτ
      · intro hτ'
        have hτ'' : τ ∈ Γlast σ := by simpa only [Γ, Fin.lastCases_last] using hτ'
        rw [Part.mem_bind_iff] at hτ''
        obtain ⟨n', hn', hfp⟩ := hτ''
        rw [hσlen] at hn'
        have hn'_eq : n' = n := (hinvF2_iff n n').mp hn'
        subst hn'_eq
        obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hfp
        dsimp only at hs
        split_ifs at hs with hcond
        · cases hs; exact List.length_take_of_le (by omega)
        · cases hs
      · intro j hτ'
        have hτ'' : τ ∈ Γinit j σ := by simpa only [Γ, Fin.lastCases_castSucc] using hτ'
        rw [Part.mem_bind_iff] at hτ''
        obtain ⟨n', hn', hΦm⟩ := hτ''
        rw [hσlen] at hn'
        have hn'_eq : n' = n := (hinvF2_iff n n').mp hn'
        rw [hn'_eq] at hΦm
        have htake_len : (σ.take (f₁ n)).length = f₁ n :=
          List.length_take_of_le (hσlen ▸ hf₁_le_f₂ n)
        exact (hΦspec n (σ.take (f₁ n)) htake_len).1 j τ hΦm
    refine ⟨hlen_all, fun hCσ ↦ ?_⟩
    by_cases hlow : plainComplexity σ ≤ n + d₀
    · obtain ⟨p, hp_lo, hp_hi, hpmem⟩ :=
        haPad σ [] (n + d₀) (by simpa [plainComplexityCond_nil] using hlow)
      rw [← hcU] at hpmem
      obtain ⟨t, ht⟩ := exists_mem_evalPlainStep_of_mem_evalPlainCode hpmem
      have hdom_fp : (findProg n σ).Dom := by
        refine Nat.rfindOpt_dom.mpr ⟨Nat.pair (binaryWordEquiv.symm p) t, p.take n, ?_⟩
        have hp_hi' : p.length ≤ n + 2 * d₀ := by dsimp only [d₀] at hp_hi ⊢; omega
        have hev : evalPlainStep cU p [] t = some σ := Option.mem_def.mp ht
        simp [Nat.unpair_pair, hp_lo, hp_hi', hev]
      let τ : List Bool := (findProg n σ).get hdom_fp
      have hτ_fp : τ ∈ findProg n σ := Part.get_mem hdom_fp
      have hτ_mem : τ ∈ Γ (Fin.last k) σ := by
        simpa only [Γ, Fin.lastCases_last] using
          Part.mem_bind_iff.mpr ⟨n, hσlen.symm ▸ (hinvF2_iff n n).mpr rfl, hτ_fp⟩
      obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hτ_fp
      dsimp only at hs
      split_ifs at hs with hcond
      · have hτ_eq : (binaryWordEquiv s.unpair.1).take n = τ := Option.mem_some_iff.mp hs
        set q := binaryWordEquiv s.unpair.1
        have hq_mem : σ ∈ univPlainMachine q [] := by
          rw [← hcU]
          exact mem_evalPlainCode_of_mem_evalPlainStep (Option.mem_def.mpr hcond.2.2)
        have hrec := hcRec q σ n hq_mem
        have hdrop_le : (q.drop n).length ≤ 2 * d₀ := by rw [List.length_drop]; omega
        have hσ_le : (plainComplexity σ : ℝ) ≤ (plainComplexity (q.take n) : ℝ) +
            4 * (d₀ : ℝ) + (cRec : ℝ) := by
          exact_mod_cast
            (show plainComplexity σ ≤ plainComplexity (q.take n) + 4 * d₀ + cRec by omega)
        have hflen_gt : (β / α) * (n : ℝ) - 1 < (σ.length : ℝ) := by
          rw [hσlen]; linarith [Nat.lt_floor_add_one ((β / α) * (n : ℝ))]
        have hα_mul : β * (n : ℝ) - 1 < α * (σ.length : ℝ) := by
          have h1 := mul_lt_mul_of_pos_left hflen_gt hα0
          have h2 : α * ((β / α) * (n : ℝ) - 1) = β * (n : ℝ) - α := by field_simp [hα0.ne']
          linarith
        refine ⟨Fin.last k, q.take n, hτ_eq.symm ▸ hτ_mem, ?_⟩
        rw [List.length_take_of_le (by omega)]
        have hD_ge : 4 * (d₀ : ℝ) + (cRec : ℝ) + 2 ≤ (D : ℝ) := by
          exact_mod_cast le_max_right (e + 1) (4 * d₀ + cRec + 2)
        linarith
      · cases hs
    · push Not at hlow
      have hn_pos : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        have hlen0 : σ.length = 0 := by simpa [f₂] using hσlen
        have hσnil : σ = [] := List.eq_nil_of_length_eq_zero hlen0
        subst hσnil; dsimp only [d₀] at hlow; omega
      have hCtake : g n ≤ plainComplexity (σ.take (f₁ n)) := by
        by_contra hlt; push Not at hlt
        have hbound := hcCE n hn_pos σ ⟨hσlen, hlt⟩
        have hlowR : (n : ℝ) + (d₀ : ℝ) < (plainComplexity σ : ℝ) := by exact_mod_cast hlow
        have hd₀_ge : (e : ℝ) + 2 + (cCE : ℝ) ≤ (d₀ : ℝ) := by
          exact_mod_cast (show e + 2 + cCE ≤ d₀ by dsimp only [d₀]; omega)
        push_cast at hbound; linarith
      have htake_len : (σ.take (f₁ n)).length = f₁ n :=
        List.length_take_of_le (hσlen ▸ hf₁_le_f₂ n)
      have hCtake_R : γ * ((σ.take (f₁ n)).length : ℝ) + (e : ℝ) ≤
          (plainComplexity (σ.take (f₁ n)) : ℝ) := by
        rw [htake_len]
        have hf₁_le : (f₁ n : ℝ) ≤ (β / γ) * (n : ℝ) :=
          Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg n))
        have hγmul : γ * (f₁ n : ℝ) ≤ β * (n : ℝ) := by
          have := mul_le_mul_of_nonneg_left hf₁_le hγ0.le
          have heq' : γ * ((β / γ) * (n : ℝ)) = β * (n : ℝ) := by
            rw [← mul_assoc, mul_div_cancel₀ _ hγ0.ne']
          linarith
        have hceil : β * (n : ℝ) ≤ (Nat.ceil (β * (n : ℝ)) : ℝ) := Nat.le_ceil _
        have hC_R : (g n : ℝ) ≤ (plainComplexity (σ.take (f₁ n)) : ℝ) := by exact_mod_cast hCtake
        dsimp only [g] at hC_R; push_cast at hC_R; linarith
      obtain ⟨j, τ, hτΦ, hτC⟩ := (hΦspec n (σ.take (f₁ n)) htake_len).2 hCtake_R
      have hτ_mem : τ ∈ Γ j.castSucc σ := by
        simpa only [Γ, Fin.lastCases_castSucc] using
          Part.mem_bind_iff.mpr ⟨n, hσlen.symm ▸ (hinvF2_iff n n).mpr rfl, hτΦ⟩
      have he_le_D : (e : ℝ) ≤ (D : ℝ) := by
        exact_mod_cast (show e ≤ D by dsimp only [D]; omega)
      exact ⟨j.castSucc, τ, hτ_mem, by linarith⟩

/-- For `k ≥ 1` and computable `α, β ∈ (0, 1)` satisfying `β = thresholdRatio k α`,
`(α, β) ∈ EXTp k`. -/
theorem mem_EXTp_of_threshold_computable {k : ℕ} {α β : ℝ} (hk : 1 ≤ k)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hα_comp : cauchyRepReal.IsComputablePoint α)
    (hβ_comp : cauchyRepReal.IsComputablePoint β)
    (heq : β = thresholdRatio k α) : (α, β) ∈ EXTp k := by
  obtain ⟨Γ, d, hΓ, hspec⟩ :=
    thm_threshold_computable hk hα0 hα1 hβ0 hβ1 hα_comp hβ_comp heq
  have hden_pos : 0 < 1 + ((k : ℝ) - 1) * α := one_add_sub_one_mul_pos hk hα0.le
  have hratio_ge1 : (1 : ℝ) ≤ β / α := by
    have hba : β / α = (k : ℝ) / (1 + ((k : ℝ) - 1) * α) := by
      rw [heq, thresholdRatio_def]; field_simp [hα0.ne', hden_pos.ne']
    rw [hba, one_le_div hden_pos]
    have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hk)
    nlinarith
  have hf_comp : Computable (fun n : ℕ ↦ Nat.floor ((β / α) * (n : ℝ))) :=
    computable_natFloor_mul (isComputablePoint_div_thr hβ_comp hα_comp hα0.ne') (by linarith)
  have hf_inj : Function.Injective (fun n : ℕ ↦ Nat.floor ((β / α) * (n : ℝ))) :=
    (strictMono_natFloor_mul hratio_ge1).injective
  rw [mem_EXTp_iff]
  exact ⟨hk, ⟨hα0.le, hα1.le⟩, ⟨hβ0.le, hβ1.le⟩,
    fun n ↦ Nat.floor ((β / α) * (n : ℝ)), Γ, d, hf_comp, hf_inj, hΓ, hspec⟩

end TheoremThresholdComputable

end Papers.arxiv_1806_05936

end

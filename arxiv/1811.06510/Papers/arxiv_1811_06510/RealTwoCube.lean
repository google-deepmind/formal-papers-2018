module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Rao, Amir Yehudayoff,
   "Anti-concentration in most directions", arXiv:1811.06510v2 (v2, 2019-03-04),
   https://arxiv.org/abs/1811.06510. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1811_06510.GeneralTwoCube
public import Papers.arxiv_1811_06510.HypercubeFourier

import PaperLib.Combinatorics.Additive.Sidon
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Three-Regime Anti-Concentration for Real Two-Cubes (Section 1 Remark)

This module formalizes the Section 1 remark (lines 423–426) of Rao and Yehudayoff,
*"Anti-concentration in most directions"* (`arXiv:1811.06510v2`, `CC BY 4.0`):

1. **Real weak Sidon sets (`IsRealWeakSidon`, `isRealWeakSidon_of_isAddSidon`)**:
   real-valued analogue of `IsWeakSidon`, showing every finite real additive Sidon set
   (`Set.IsAddSidon`) satisfies the weak Sidon collision bound `≤ 100 |S|^2`.
2. **Rational vector-space reduction and black-box application (`real_twoCube_remark`)**:
   viewing the finite set `{u j, v j}` of coordinate endpoints as spanning a finite-dimensional
   `ℚ`-subspace of `ℝ`, clearing rational denominators, and evaluating integer coordinates in a
   sufficiently large base `M` embeds any non-degenerate real two-cube `A ⊆ ℝ^n` into an integer
   two-cube `A' ⊆ ℤ^n` while preserving distinct differences, weak Sidon structure, and all
   inner-product equality fibers `{y ∈ B : ⟨x, y⟩ = r}`, yielding all three bounds of `thm_main1`
   via black-box invocation.
3. **Intended-domain non-vacuity (`real_twoCube_remark_nonvacuous_witness`)**:
   instantiates `real_twoCube_remark` on a genuinely irrational real two-cube constructed by
   scaling the shifted Erdős parabola Sidon set `Finset.erdosParabolaSidon 5` by `Real.sqrt 2`.

## Main declarations

* `Papers.arxiv_1811_06510.IsRealWeakSidon`,
  `Papers.arxiv_1811_06510.isRealWeakSidon_of_isAddSidon`:
  real weak Sidon predicate and proof that every finite `Set.IsAddSidon` set in `ℝ` is weak
  Sidon.
* `Papers.arxiv_1811_06510.real_twoCube_remark`:
  all three anti-concentration regimes of Theorem 2 extended to real two-cubes (lines 423–426).
* `Papers.arxiv_1811_06510.real_twoCube_remark_nonvacuous_witness`:
  concrete irrational non-vacuity witness using `Finset.erdosParabolaSidon 5` scaled by `√2`.

## Source correspondence

* `main.tex` (`arXiv:1811.06510v2`):
  * Section 1 `Remark` (lines 423–426): `real_twoCube_remark`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_1811_06510

section RealWeakSidon

/-- Real weak Sidon set: finite `S ⊆ ℝ` such that the equation
`ε₁ s₁ + ε₂ s₂ = ε₃ s₃ + ε₄ s₄` with `ε_i ∈ {±1}` and `s_i ∈ S` has at most `100 |S|^2`
solutions. -/
noncomputable def IsRealWeakSidon (S : Finset ℝ) : Prop := by
  classical
  exact Finset.card (((Fintype.piFinset fun _ : Fin 4 ↦ ({1, -1} : Finset ℤ)) ×ˢ
    (Fintype.piFinset fun _ : Fin 4 ↦ S)).filter
    (fun p : (Fin 4 → ℤ) × (Fin 4 → ℝ) ↦
      (p.1 0 : ℝ) * p.2 0 + (p.1 1 : ℝ) * p.2 1 =
        (p.1 2 : ℝ) * p.2 2 + (p.1 3 : ℝ) * p.2 3)) ≤
    100 * S.card ^ 2

/-- Definitional unfolding of `IsRealWeakSidon`. -/
theorem isRealWeakSidon_def (S : Finset ℝ) :
    IsRealWeakSidon S = by
      classical
      exact (Finset.card (((Fintype.piFinset fun _ : Fin 4 ↦ ({1, -1} : Finset ℤ)) ×ˢ
        (Fintype.piFinset fun _ : Fin 4 ↦ S)).filter
        (fun p : (Fin 4 → ℤ) × (Fin 4 → ℝ) ↦
          (p.1 0 : ℝ) * p.2 0 + (p.1 1 : ℝ) * p.2 1 =
            (p.1 2 : ℝ) * p.2 2 + (p.1 3 : ℝ) * p.2 3)) ≤
        100 * S.card ^ 2) := by
  classical
  rfl

private lemma card_realWeakSidon_fiber_le {S : Finset ℝ} (hS : Set.IsAddSidon (S : Set ℝ))
    {ε : Fin 4 → ℤ} (hε : ∀ i : Fin 4, ε i = 1 ∨ ε i = -1) :
    ((Fintype.piFinset fun _ : Fin 4 ↦ S).filter
      (fun s : Fin 4 → ℝ ↦
        (ε 0 : ℝ) * s 0 + (ε 1 : ℝ) * s 1 = (ε 2 : ℝ) * s 2 + (ε 3 : ℝ) * s 3)).card ≤
      2 * S.card ^ 2 := by
  classical
  let σ : Fin 4 → ℤ := fun i ↦
    if i = 0 then ε 0 else if i = 1 then ε 1 else if i = 2 then -ε 2 else -ε 3
  have hσ0 : σ 0 = ε 0 := by simp [σ]
  have hσ1 : σ 1 = ε 1 := by simp [σ]
  have hσ2 : σ 2 = -ε 2 := by simp [σ]
  have hσ3 : σ 3 = -ε 3 := by simp [σ]
  have hσ : ∀ i : Fin 4, σ i = 1 ∨ σ i = -1 := by
    intro i
    fin_cases i <;> dsimp
    · rw [hσ0]; exact hε 0
    · rw [hσ1]; exact hε 1
    · rcases hε 2 with h | h <;>
        [exact Or.inr (by rw [hσ2, h]); exact Or.inl (by rw [hσ2, h]; ring)]
    · rcases hε 3 with h | h <;>
        [exact Or.inr (by rw [hσ3, h]); exact Or.inl (by rw [hσ3, h]; ring)]
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin 4), σ (π 0) = σ (π 1) := by
    rcases eq_or_ne (σ 0) (σ 1) with h01 | h01
    · exact ⟨Equiv.refl _, h01⟩
    · rcases eq_or_ne (σ 0) (σ 2) with h02 | h02
      · refine ⟨Equiv.swap 1 2, ?_⟩
        rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), Equiv.swap_apply_left]
        exact h02
      · refine ⟨Equiv.swap 0 2, ?_⟩
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
        rcases hσ 0 with h0 | h0 <;> rcases hσ 1 with h1 | h1 <;> rcases hσ 2 with h2 | h2
        all_goals simp_all
  let a := π 0
  let b := π 1
  let c := π 2
  let d := π 3
  have habcd_sum : ∀ s : Fin 4 → ℝ,
      ∑ i : Fin 4, (σ i : ℝ) * s i =
        (σ a : ℝ) * (s a + s b) + (σ c : ℝ) * s c + (σ d : ℝ) * s d := by
    intro s
    calc
      ∑ i : Fin 4, (σ i : ℝ) * s i
        = ∑ k : Fin 4, (σ (π k) : ℝ) * s (π k) :=
            (Equiv.sum_comp π (fun i ↦ (σ i : ℝ) * s i)).symm
      _ = (σ a : ℝ) * s a + (σ b : ℝ) * s b + (σ c : ℝ) * s c + (σ d : ℝ) * s d := by
            simp [Fin.sum_univ_four, a, b, c, d, add_assoc]
      _ = (σ a : ℝ) * (s a + s b) + (σ c : ℝ) * s c + (σ d : ℝ) * s d := by
            rw [show σ b = σ a from hπ.symm]; ring
  have hσa_sq : (σ a : ℝ) * (σ a : ℝ) = 1 := by
    rcases hσ a with h | h <;> simp [h]
  have hsum_fixed : ∀ s : Fin 4 → ℝ,
      (ε 0 : ℝ) * s 0 + (ε 1 : ℝ) * s 1 = (ε 2 : ℝ) * s 2 + (ε 3 : ℝ) * s 3 →
        s a + s b = -((σ a : ℝ) * ((σ c : ℝ) * s c + (σ d : ℝ) * s d)) := by
    intro s hs
    have h0 : ∑ i : Fin 4, (σ i : ℝ) * s i = 0 := by
      rw [Fin.sum_univ_four, hσ0, hσ1, hσ2, hσ3]
      push_cast
      linarith
    rw [habcd_sum] at h0
    have h1 : (σ a : ℝ) * (s a + s b) = -((σ c : ℝ) * s c + (σ d : ℝ) * s d) := by linarith
    calc
      s a + s b = ((σ a : ℝ) * (σ a : ℝ)) * (s a + s b) := by rw [hσa_sq, one_mul]
      _ = (σ a : ℝ) * ((σ a : ℝ) * (s a + s b)) := by ring
      _ = -((σ a : ℝ) * ((σ c : ℝ) * s c + (σ d : ℝ) * s d)) := by rw [h1]; ring
  have hle : ((Fintype.piFinset fun _ : Fin 4 ↦ S).filter
        (fun s : Fin 4 → ℝ ↦
          (ε 0 : ℝ) * s 0 + (ε 1 : ℝ) * s 1 = (ε 2 : ℝ) * s 2 + (ε 3 : ℝ) * s 3)).card ≤
      ((Finset.univ : Finset Bool) ×ˢ (S ×ˢ S)).card := by
    refine Finset.card_le_card_of_injOn (fun s ↦ (decide (s a ≤ s b), s c, s d)) ?_ ?_
    · intro s hs
      rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hs
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product]
      exact ⟨Finset.mem_univ _, hs.1 c, hs.1 d⟩
    · intro s hs t ht hst
      rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hs ht
      have hb_eq : decide (s a ≤ s b) = decide (t a ≤ t b) := congrArg Prod.fst hst
      have hc_eq : s c = t c := congrArg (fun x ↦ x.2.1) hst
      have hd_eq : s d = t d := congrArg (fun x ↦ x.2.2) hst
      have hadd_eq : s a + s b = t a + t b := by
        rw [hsum_fixed s hs.2, hsum_fixed t ht.2, hc_eq, hd_eq]
      have hsa : s a ∈ (S : Set ℝ) := Finset.mem_coe.mpr (hs.1 a)
      have hsb : s b ∈ (S : Set ℝ) := Finset.mem_coe.mpr (hs.1 b)
      have hta : t a ∈ (S : Set ℝ) := Finset.mem_coe.mpr (ht.1 a)
      have htb : t b ∈ (S : Set ℝ) := Finset.mem_coe.mpr (ht.1 b)
      rcases Set.isAddSidon_iff.mp hS hsa hsb hta htb hadd_eq with ⟨ha_eq, hbb_eq⟩ | ⟨hab, hba⟩
      · ext i
        have hi : i = a ∨ i = b ∨ i = c ∨ i = d := by
          obtain ⟨k, rfl⟩ := π.surjective i
          fin_cases k <;> simp [a, b, c, d]
        rcases hi with rfl | rfl | rfl | rfl <;> assumption
      · have htab : t a = t b := by
          rw [hab, hba, decide_eq_decide] at hb_eq
          rcases le_total (t a) (t b) with hle | hle
          · exact le_antisymm hle (hb_eq.mpr hle)
          · exact le_antisymm (hb_eq.mp hle) hle
        have ha_eq : s a = t a := hab.trans htab.symm
        have hbb_eq : s b = t b := hba.trans htab
        ext i
        have hi : i = a ∨ i = b ∨ i = c ∨ i = d := by
          obtain ⟨k, rfl⟩ := π.surjective i
          fin_cases k <;> simp [a, b, c, d]
        rcases hi with rfl | rfl | rfl | rfl <;> assumption
  refine hle.trans_eq ?_
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool]
  ring

/-- Every finite real additive Sidon set (`Set.IsAddSidon`) satisfies `IsRealWeakSidon`. -/
theorem isRealWeakSidon_of_isAddSidon {S : Finset ℝ} (hS : Set.IsAddSidon (S : Set ℝ)) :
    IsRealWeakSidon S := by
  classical
  rw [isRealWeakSidon_def]
  let E : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 ↦ ({1, -1} : Finset ℤ)
  let B : Finset (Fin 4 → ℝ) := Fintype.piFinset fun _ : Fin 4 ↦ S
  have hsub : (E ×ˢ B).filter
        (fun p : (Fin 4 → ℤ) × (Fin 4 → ℝ) ↦
          (p.1 0 : ℝ) * p.2 0 + (p.1 1 : ℝ) * p.2 1 =
            (p.1 2 : ℝ) * p.2 2 + (p.1 3 : ℝ) * p.2 3) ⊆
      E.biUnion fun ε ↦ (B.filter (fun s : Fin 4 → ℝ ↦
          (ε 0 : ℝ) * s 0 + (ε 1 : ℝ) * s 1 =
            (ε 2 : ℝ) * s 2 + (ε 3 : ℝ) * s 3)).image
        fun s ↦ (ε, s) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact Finset.mem_biUnion.mpr ⟨p.1, hp.1.1,
      Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr ⟨hp.1.2, hp.2⟩, rfl⟩⟩
  have hcard :
      ((E ×ˢ B).filter
        (fun p : (Fin 4 → ℤ) × (Fin 4 → ℝ) ↦
          (p.1 0 : ℝ) * p.2 0 + (p.1 1 : ℝ) * p.2 1 =
            (p.1 2 : ℝ) * p.2 2 + (p.1 3 : ℝ) * p.2 3)).card ≤
      16 * (2 * S.card ^ 2) := by
    calc
      ((E ×ˢ B).filter
          (fun p : (Fin 4 → ℤ) × (Fin 4 → ℝ) ↦
            (p.1 0 : ℝ) * p.2 0 + (p.1 1 : ℝ) * p.2 1 =
              (p.1 2 : ℝ) * p.2 2 + (p.1 3 : ℝ) * p.2 3)).card
        ≤ (E.biUnion fun ε ↦ (B.filter (fun s : Fin 4 → ℝ ↦
              (ε 0 : ℝ) * s 0 + (ε 1 : ℝ) * s 1 =
                (ε 2 : ℝ) * s 2 + (ε 3 : ℝ) * s 3)).image
            fun s ↦ (ε, s)).card := Finset.card_le_card hsub
      _ ≤ ∑ ε ∈ E, ((B.filter (fun s : Fin 4 → ℝ ↦
              (ε 0 : ℝ) * s 0 + (ε 1 : ℝ) * s 1 =
                (ε 2 : ℝ) * s 2 + (ε 3 : ℝ) * s 3)).image
            fun s ↦ (ε, s)).card := Finset.card_biUnion_le
      _ ≤ ∑ ε ∈ E, (B.filter (fun s : Fin 4 → ℝ ↦
              (ε 0 : ℝ) * s 0 + (ε 1 : ℝ) * s 1 =
                (ε 2 : ℝ) * s 2 + (ε 3 : ℝ) * s 3)).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ ≤ ∑ _ε ∈ E, 2 * S.card ^ 2 := by
            refine Finset.sum_le_sum fun ε hε ↦ card_realWeakSidon_fiber_le hS ?_
            intro i
            have hm := Fintype.mem_piFinset.mp hε i
            rcases Finset.mem_insert.mp hm with h | h
            · exact Or.inl h
            · exact Or.inr (Finset.mem_singleton.mp h)
      _ = E.card * (2 * S.card ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ = 16 * (2 * S.card ^ 2) := by
            have hE : E.card = 16 := by
              simp [E, Fintype.card_piFinset, Finset.card_pair (by decide : (1 : ℤ) ≠ -1)]
            rw [hE]
  convert hcard.trans (by omega : 16 * (2 * S.card ^ 2) ≤ 100 * S.card ^ 2) using 1

end RealWeakSidon

section RationalVectorSpaceReduction

private lemma baseM_sum_eq_zero_imp {M : ℤ} (hM : 0 < M) :
    ∀ {m : ℕ} (a : Fin m → ℤ), (∀ i : Fin m, |a i| < M) →
      (∑ i : Fin m, a i * M ^ (i : ℕ) = 0) → ∀ i : Fin m, a i = 0
  | 0, _, _, _, i => Fin.elim0 i
  | k + 1, a, ha, hsum, i => by
    rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one] at hsum
    have hsplit : ∑ j : Fin k, a j.succ * M ^ (j.succ : ℕ) =
        M * ∑ j : Fin k, a j.succ * M ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.val_succ, pow_succ']
      ring
    rw [hsplit] at hsum
    have hdvd : M ∣ a 0 := by
      refine ⟨-(∑ j : Fin k, a j.succ * M ^ (j : ℕ)), ?_⟩
      linarith
    have ha0 : a 0 = 0 := by
      by_contra hne
      have habs_pos : 0 < |a 0| := abs_pos.mpr hne
      have hdvd_abs : M ∣ |a 0| := by
        rcases abs_choice (a 0) with h | h <;> rw [h]
        · exact hdvd
        · exact hdvd.neg_right
      have hle : M ≤ |a 0| := Int.le_of_dvd habs_pos hdvd_abs
      linarith [ha 0]
    have htail0 : M * ∑ j : Fin k, a j.succ * M ^ (j : ℕ) = 0 := by
      linarith
    have htail : ∑ j : Fin k, a j.succ * M ^ (j : ℕ) = 0 :=
      (mul_eq_zero.mp htail0).resolve_left hM.ne'
    have hrest : ∀ j : Fin k, a j.succ = 0 :=
      baseM_sum_eq_zero_imp hM (fun j ↦ a j.succ) (fun j ↦ ha j.succ) htail
    exact Fin.cases ha0 hrest i

private lemma realTwoCube_to_intTwoCube {n : ℕ} (u v : Fin n → ℝ) (huv : ∀ j : Fin n, u j ≠ v j) :
    ∃ (u' v' : Fin n → ℤ),
      (∀ j : Fin n, u' j ≠ v' j) ∧
      (∀ j₁ j₂ : Fin n,
        twoCubeDiff u' v' j₁ = twoCubeDiff u' v' j₂ ↔
          realTwoCubeDiff u v j₁ = realTwoCubeDiff u v j₂) ∧
      (∀ (ε : Fin 4 → ℤ) (_hε : ∀ r : Fin 4, ε r = 1 ∨ ε r = -1) (j : Fin 4 → Fin n),
        ε 0 * twoCubeDiff u' v' (j 0) + ε 1 * twoCubeDiff u' v' (j 1) =
            ε 2 * twoCubeDiff u' v' (j 2) + ε 3 * twoCubeDiff u' v' (j 3) →
          (ε 0 : ℝ) * realTwoCubeDiff u v (j 0) + (ε 1 : ℝ) * realTwoCubeDiff u v (j 1) =
            (ε 2 : ℝ) * realTwoCubeDiff u v (j 2) + (ε 3 : ℝ) * realTwoCubeDiff u v (j 3)) ∧
      ∃ (mapX : (Fin n → ℝ) → (Fin n → ℤ)),
        Set.InjOn mapX (realTwoCube u v) ∧
        (∀ x ∈ realTwoCube u v, mapX x ∈ twoCube u' v') ∧
        (∀ x ∈ realTwoCube u v, ∀ y₁ ∈ pmOneFinset n, ∀ y₂ ∈ pmOneFinset n,
          realIntInner x y₁ = realIntInner x y₂ →
            dotProduct (mapX x) y₁ = dotProduct (mapX x) y₂) := by
  classical
  let S_fin : Finset ℝ := Finset.univ.image u ∪ Finset.univ.image v
  let V : Submodule ℚ ℝ := Submodule.span ℚ (S_fin : Set ℝ)
  have : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ S_fin.finite_toSet
  let m : ℕ := Module.finrank ℚ V
  let b : Module.Basis (Fin m) ℚ V := Module.finBasis ℚ V
  have huV : ∀ j : Fin n, u j ∈ V := fun j ↦
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
  have hvV : ∀ j : Fin n, v j ∈ V := fun j ↦
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
  let uV : Fin n → V := fun j ↦ ⟨u j, huV j⟩
  let vV : Fin n → V := fun j ↦ ⟨v j, hvV j⟩
  let D₀ : ℕ := ∏ j : Fin n, ∏ i : Fin m, (b.repr (uV j) i).den * (b.repr (vV j) i).den
  have hD₀_pos : 0 < D₀ := Finset.prod_pos fun j _ ↦ Finset.prod_pos fun i _ ↦
    Nat.mul_pos (b.repr (uV j) i).den_pos (b.repr (vV j) i).den_pos
  have hD₀_neR : (D₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD₀_pos.ne'
  let intCoord (q : ℚ) (hd : q.den ∣ D₀) : ℤ := ((D₀ / q.den : ℕ) : ℤ) * q.num
  have hintCoord_eq : ∀ (q : ℚ) (hd : q.den ∣ D₀), ((intCoord q hd : ℤ) : ℚ) = (D₀ : ℚ) * q := by
    intro q hd
    have ⟨k, hk⟩ := hd
    have hq_pos : q.den ≠ 0 := q.den_ne_zero
    have hdiv : D₀ / q.den = k := by
      rw [hk, Nat.mul_div_cancel_left _ q.den_pos]
    have hcast : intCoord q hd = (k : ℤ) * q.num := by
      dsimp only [intCoord]
      rw [hdiv]
    rw [hcast]
    push_cast
    calc
      (k : ℚ) * (q.num : ℚ) = ((q.den : ℚ) * (k : ℚ)) * ((q.num : ℚ) / (q.den : ℚ)) := by
        field_simp [Nat.cast_ne_zero.mpr hq_pos]
      _ = (D₀ : ℚ) * q := by
        rw [q.num_div_den]
        congr 1
        exact_mod_cast hk.symm
  have hu_den_dvd : ∀ j : Fin n, ∀ i : Fin m, (b.repr (uV j) i).den ∣ D₀ := fun j i ↦ by
    have h1 : (b.repr (uV j) i).den ∣ (b.repr (uV j) i).den * (b.repr (vV j) i).den :=
      dvd_mul_right _ _
    have h2 : (b.repr (uV j) i).den * (b.repr (vV j) i).den ∣
        ∏ i' : Fin m, (b.repr (uV j) i').den * (b.repr (vV j) i').den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have h3 : (∏ i' : Fin m, (b.repr (uV j) i').den * (b.repr (vV j) i').den) ∣ D₀ :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    exact h1.trans (h2.trans h3)
  have hv_den_dvd : ∀ j : Fin n, ∀ i : Fin m, (b.repr (vV j) i).den ∣ D₀ := fun j i ↦ by
    have h1 : (b.repr (vV j) i).den ∣ (b.repr (uV j) i).den * (b.repr (vV j) i).den :=
      dvd_mul_left _ _
    have h2 : (b.repr (uV j) i).den * (b.repr (vV j) i).den ∣
        ∏ i' : Fin m, (b.repr (uV j) i').den * (b.repr (vV j) i').den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have h3 : (∏ i' : Fin m, (b.repr (uV j) i').den * (b.repr (vV j) i').den) ∣ D₀ :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    exact h1.trans (h2.trans h3)
  let zu : Fin n → Fin m → ℤ := fun j i ↦ intCoord (b.repr (uV j) i) (hu_den_dvd j i)
  let zv : Fin n → Fin m → ℤ := fun j i ↦ intCoord (b.repr (vV j) i) (hv_den_dvd j i)
  have hzu_repr : ∀ j : Fin n, ∑ i : Fin m, ((zu j i : ℤ) : ℚ) • b i = (D₀ : ℚ) • uV j := by
    intro j
    calc
      ∑ i : Fin m, ((zu j i : ℤ) : ℚ) • b i
        = ∑ i : Fin m, ((D₀ : ℚ) * b.repr (uV j) i) • b i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hintCoord_eq _ (hu_den_dvd j i)]
      _ = (D₀ : ℚ) • ∑ i : Fin m, b.repr (uV j) i • b i := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
      _ = (D₀ : ℚ) • uV j := by rw [b.sum_repr]
  have hzv_repr : ∀ j : Fin n, ∑ i : Fin m, ((zv j i : ℤ) : ℚ) • b i = (D₀ : ℚ) • vV j := by
    intro j
    calc
      ∑ i : Fin m, ((zv j i : ℤ) : ℚ) • b i
        = ∑ i : Fin m, ((D₀ : ℚ) * b.repr (vV j) i) • b i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hintCoord_eq _ (hv_den_dvd j i)]
      _ = (D₀ : ℚ) • ∑ i : Fin m, b.repr (vV j) i • b i := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
      _ = (D₀ : ℚ) • vV j := by rw [b.sum_repr]
  have hcoe_sum : ∀ a : Fin m → ℤ,
      ∑ i : Fin m, (a i : ℝ) * ((b i : V) : ℝ) =
        ((∑ i : Fin m, (a i : ℚ) • b i : V) : ℝ) := by
    intro a
    rw [AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (a i : ℝ) * ((b i : V) : ℝ) = ((a i : ℚ) • ((b i : V) : ℝ))
    rw [Rat.smul_def, Rat.cast_intCast]
  have hzu_real : ∀ j : Fin n, ∑ i : Fin m, (zu j i : ℝ) * ((b i : V) : ℝ) = (D₀ : ℝ) * u j := by
    intro j
    rw [hcoe_sum, hzu_repr j]
    change ((D₀ : ℚ) • (u j : ℝ)) = (D₀ : ℝ) * u j
    rw [Rat.smul_def, Rat.cast_natCast]
  have hzv_real : ∀ j : Fin n, ∑ i : Fin m, (zv j i : ℝ) * ((b i : V) : ℝ) = (D₀ : ℝ) * v j := by
    intro j
    rw [hcoe_sum, hzv_repr j]
    change ((D₀ : ℚ) • (v j : ℝ)) = (D₀ : ℝ) * v j
    rw [Rat.smul_def, Rat.cast_natCast]
  have hreal_zero_iff : ∀ a : Fin m → ℤ,
      ∑ i : Fin m, (a i : ℝ) * ((b i : V) : ℝ) = 0 ↔ ∀ i : Fin m, a i = 0 := by
    intro a
    constructor
    · intro h i
      rw [hcoe_sum] at h
      have hV : (∑ i' : Fin m, (a i' : ℚ) • b i' : V) = 0 := Subtype.coe_injective h
      have hq : (a i : ℚ) = 0 := (Fintype.linearIndependent_iff.mp b.linearIndependent)
        (fun i' ↦ (a i' : ℚ)) hV i
      exact Int.cast_eq_zero.mp hq
    · intro h
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [h i]
  let K : ℕ := 1 + ∑ j : Fin n, ∑ i : Fin m, ((zu j i).natAbs + (zv j i).natAbs)
  have hK_pos : 0 < K := by dsimp [K]; omega
  let M : ℤ := (9 * K : ℕ)
  have hM_pos : 0 < M := by dsimp [M]; omega
  have hbaseM_iff : ∀ a : Fin m → ℤ, (∀ i : Fin m, |a i| < M) →
      (∑ i : Fin m, a i * M ^ (i : ℕ) = 0 ↔
        ∑ i : Fin m, (a i : ℝ) * ((b i : V) : ℝ) = 0) := by
    intro a ha
    constructor
    · intro h
      exact (hreal_zero_iff a).mpr (baseM_sum_eq_zero_imp hM_pos a ha h)
    · intro h
      have hz := (hreal_zero_iff a).mp h
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [hz i]
  have hcoord_le_K : ∀ j : Fin n, ∀ i : Fin m, |zu j i| + |zv j i| ≤ (K - 1 : ℕ) := by
    intro j i
    have h1 : (zu j i).natAbs + (zv j i).natAbs ≤
        ∑ i' : Fin m, ((zu j i').natAbs + (zv j i').natAbs) :=
      Finset.single_le_sum (f := fun i' : Fin m ↦ (zu j i').natAbs + (zv j i').natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have h2 : (∑ i' : Fin m, ((zu j i').natAbs + (zv j i').natAbs)) ≤ K - 1 := by
      have hj := Finset.single_le_sum
        (f := fun j' : Fin n ↦ ∑ i' : Fin m, ((zu j' i').natAbs + (zv j' i').natAbs))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      dsimp [K]
      omega
    have hab : |zu j i| + |zv j i| = (((zu j i).natAbs + (zv j i).natAbs : ℕ) : ℤ) := by
      simp only [Nat.cast_add, Int.natCast_natAbs]
    rw [hab]
    exact_mod_cast h1.trans h2
  have hsum_j_le_K : ∀ i : Fin m,
      ∑ j : Fin n, (|zu j i| + |zv j i|) ≤ (K - 1 : ℕ) := by
    intro i
    have hnat : ∑ j : Fin n, ((zu j i).natAbs + (zv j i).natAbs) ≤ K - 1 := by
      have h1 : ∑ j : Fin n, ((zu j i).natAbs + (zv j i).natAbs) ≤
          ∑ j : Fin n, ∑ i' : Fin m, ((zu j i').natAbs + (zv j i').natAbs) :=
        Finset.sum_le_sum fun j _ ↦
          Finset.single_le_sum (f := fun i' : Fin m ↦ (zu j i').natAbs + (zv j i').natAbs)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      dsimp [K] at h1 ⊢
      omega
    have heq : ∑ j : Fin n, (|zu j i| + |zv j i|) =
        ((∑ j : Fin n, ((zu j i).natAbs + (zv j i).natAbs) : ℕ) : ℤ) := by
      simp only [Nat.cast_sum, Nat.cast_add, Int.natCast_natAbs]
    rw [heq]
    exact_mod_cast hnat
  let u' : Fin n → ℤ := fun j ↦ ∑ i : Fin m, zu j i * M ^ (i : ℕ)
  let v' : Fin n → ℤ := fun j ↦ ∑ i : Fin m, zv j i * M ^ (i : ℕ)
  refine ⟨u', v', ?_, ?_, ?_, ?_⟩
  · intro j heq
    let a : Fin m → ℤ := fun i ↦ zu j i - zv j i
    have ha : ∀ i : Fin m, |a i| < M := fun i ↦ by
      have htri : |zu j i - zv j i| ≤ |zu j i| + |zv j i| := abs_sub _ _
      have hle := hcoord_le_K j i
      dsimp [a, M]
      omega
    have hsum : ∑ i : Fin m, a i * M ^ (i : ℕ) = 0 := by
      have hsub : ∑ i : Fin m, a i * M ^ (i : ℕ) = u' j - v' j := by
        dsimp [a, u', v']
        simp_rw [sub_mul, Finset.sum_sub_distrib]
      linarith
    have hr := (hbaseM_iff a ha).mp hsum
    have hreal_eq : ∑ i : Fin m, (a i : ℝ) * ((b i : V) : ℝ) = (D₀ : ℝ) * (u j - v j) := by
      dsimp [a]
      simp_rw [Int.cast_sub, sub_mul, Finset.sum_sub_distrib, hzu_real j, hzv_real j]
      ring
    rw [hreal_eq] at hr
    have huv0 := (mul_eq_zero.mp hr).resolve_left hD₀_neR
    exact huv j (sub_eq_zero.mp huv0)
  · intro j₁ j₂
    let a : Fin m → ℤ := fun i ↦ (zu j₁ i - zv j₁ i) - (zu j₂ i - zv j₂ i)
    have ha : ∀ i : Fin m, |a i| < M := fun i ↦ by
      have htri : |(zu j₁ i - zv j₁ i) - (zu j₂ i - zv j₂ i)| ≤
          (|zu j₁ i| + |zv j₁ i|) + (|zu j₂ i| + |zv j₂ i|) := by
        calc
          |(zu j₁ i - zv j₁ i) - (zu j₂ i - zv j₂ i)|
            ≤ |zu j₁ i - zv j₁ i| + |zu j₂ i - zv j₂ i| := abs_sub _ _
          _ ≤ (|zu j₁ i| + |zv j₁ i|) + (|zu j₂ i| + |zv j₂ i|) :=
              add_le_add (abs_sub _ _) (abs_sub _ _)
      have h1 := hcoord_le_K j₁ i
      have h2 := hcoord_le_K j₂ i
      dsimp [a, M]
      omega
    have hint_eq : ∑ i : Fin m, a i * M ^ (i : ℕ) =
        twoCubeDiff u' v' j₁ - twoCubeDiff u' v' j₂ := by
      rw [twoCubeDiff_apply, twoCubeDiff_apply]
      dsimp [a, u', v']
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    have hreal_eq : ∑ i : Fin m, (a i : ℝ) * ((b i : V) : ℝ) =
        (D₀ : ℝ) * (realTwoCubeDiff u v j₁ - realTwoCubeDiff u v j₂) := by
      rw [realTwoCubeDiff_apply, realTwoCubeDiff_apply]
      dsimp [a]
      simp_rw [Int.cast_sub, sub_mul, Finset.sum_sub_distrib, hzu_real, hzv_real]
      ring
    have heqv := hbaseM_iff a ha
    rw [hint_eq, hreal_eq, sub_eq_zero, mul_eq_zero, or_iff_right hD₀_neR, sub_eq_zero] at heqv
    exact heqv
  · intro ε hε j heq
    let zd (j₀ : Fin n) (i : Fin m) : ℤ := zu j₀ i - zv j₀ i
    let a : Fin m → ℤ := fun i ↦
      ε 0 * zd (j 0) i + ε 1 * zd (j 1) i - (ε 2 * zd (j 2) i + ε 3 * zd (j 3) i)
    have hε1 : ∀ r : Fin 4, |ε r| = 1 := fun r ↦ by
      rcases hε r with h | h <;> simp [h]
    have ha : ∀ i : Fin m, |a i| < M := fun i ↦ by
      have hterm : ∀ r : Fin 4, |ε r * zd (j r) i| ≤ (K - 1 : ℕ) := fun r ↦ by
        rw [abs_mul, hε1 r, one_mul]
        exact (abs_sub _ _).trans (hcoord_le_K (j r) i)
      have htri : |a i| ≤
          |ε 0 * zd (j 0) i| + |ε 1 * zd (j 1) i| +
            (|ε 2 * zd (j 2) i| + |ε 3 * zd (j 3) i|) := by
        dsimp [a]
        exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
      have h0 := hterm 0
      have h1 := hterm 1
      have h2 := hterm 2
      have h3 := hterm 3
      dsimp [M]
      omega
    have hint_eq : ∑ i : Fin m, a i * M ^ (i : ℕ) =
        (ε 0 * twoCubeDiff u' v' (j 0) + ε 1 * twoCubeDiff u' v' (j 1)) -
          (ε 2 * twoCubeDiff u' v' (j 2) + ε 3 * twoCubeDiff u' v' (j 3)) := by
      simp_rw [twoCubeDiff_apply]
      dsimp [a, zd, u', v']
      simp only [mul_sub, sub_mul, add_mul, mul_assoc, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.mul_sum]
    have hreal_eq : ∑ i : Fin m, (a i : ℝ) * ((b i : V) : ℝ) =
        (D₀ : ℝ) * (((ε 0 : ℝ) * realTwoCubeDiff u v (j 0) +
          (ε 1 : ℝ) * realTwoCubeDiff u v (j 1)) -
          ((ε 2 : ℝ) * realTwoCubeDiff u v (j 2) +
            (ε 3 : ℝ) * realTwoCubeDiff u v (j 3))) := by
      simp_rw [realTwoCubeDiff_apply]
      dsimp [a, zd]
      push_cast
      simp only [mul_sub, sub_mul, add_mul, mul_assoc, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
      simp_rw [← Finset.mul_sum, hzu_real, hzv_real]
      ring
    have h0 : ∑ i : Fin m, a i * M ^ (i : ℕ) = 0 := by rw [hint_eq]; linarith
    have hr := (hbaseM_iff a ha).mp h0
    rw [hreal_eq, mul_eq_zero, or_iff_right hD₀_neR, sub_eq_zero] at hr
    exact hr
  · let mapX : (Fin n → ℝ) → (Fin n → ℤ) := fun x j ↦ if x j = u j then u' j else v' j
    refine ⟨mapX, ?_, ?_, ?_⟩
    · intro x₁ hx₁ x₂ hx₂ hmap
      rw [mem_realTwoCube_iff] at hx₁ hx₂
      ext j
      have hm := congrFun hmap j
      dsimp [mapX] at hm
      by_cases h1 : x₁ j = u j <;> by_cases h2 : x₂ j = u j
      · rw [h1, h2]
      · have hx₂v : x₂ j = v j := (hx₂ j).resolve_left h2
        simp only [h1, h2, ↓reduceIte] at hm
        have hsum0 : ∑ i : Fin m, (zu j i - zv j i) * M ^ (i : ℕ) = 0 := by
          dsimp [u', v'] at hm
          simp_rw [sub_mul, Finset.sum_sub_distrib, hm, sub_self]
        have ha : ∀ i : Fin m, |zu j i - zv j i| < M := fun i ↦ by
          have htri := abs_sub (zu j i) (zv j i)
          have hle := hcoord_le_K j i
          dsimp [M]
          omega
        have hr := (hbaseM_iff (fun i ↦ zu j i - zv j i) ha).mp hsum0
        have hreal : ∑ i : Fin m, ((zu j i - zv j i : ℤ) : ℝ) * ((b i : V) : ℝ) =
            (D₀ : ℝ) * (u j - v j) := by
          simp_rw [Int.cast_sub, sub_mul, Finset.sum_sub_distrib, hzu_real, hzv_real]
          ring
        rw [hreal, mul_eq_zero, or_iff_right hD₀_neR, sub_eq_zero] at hr
        exact absurd hr (huv j)
      · have hx₁v : x₁ j = v j := (hx₁ j).resolve_left h1
        simp only [h1, h2, ↓reduceIte] at hm
        have hsum0 : ∑ i : Fin m, (zv j i - zu j i) * M ^ (i : ℕ) = 0 := by
          dsimp [u', v'] at hm
          simp_rw [sub_mul, Finset.sum_sub_distrib, hm, sub_self]
        have ha : ∀ i : Fin m, |zv j i - zu j i| < M := fun i ↦ by
          have htri := abs_sub (zv j i) (zu j i)
          have hle := hcoord_le_K j i
          dsimp [M]
          omega
        have hr := (hbaseM_iff (fun i ↦ zv j i - zu j i) ha).mp hsum0
        have hreal : ∑ i : Fin m, ((zv j i - zu j i : ℤ) : ℝ) * ((b i : V) : ℝ) =
            (D₀ : ℝ) * (v j - u j) := by
          simp_rw [Int.cast_sub, sub_mul, Finset.sum_sub_distrib, hzv_real, hzu_real]
          ring
        rw [hreal, mul_eq_zero, or_iff_right hD₀_neR, sub_eq_zero] at hr
        exact absurd hr.symm (huv j)
      · have hx₁v : x₁ j = v j := (hx₁ j).resolve_left h1
        have hx₂v : x₂ j = v j := (hx₂ j).resolve_left h2
        rw [hx₁v, hx₂v]
    · intro x _
      rw [mem_twoCube_iff]
      intro j
      dsimp [mapX]
      split_ifs <;> simp
    · intro x hx y₁ hy₁ y₂ hy₂ hinner
      rw [mem_realTwoCube_iff] at hx
      rw [mem_pmOneFinset_iff] at hy₁ hy₂
      let zx : Fin n → Fin m → ℤ := fun j i ↦ if x j = u j then zu j i else zv j i
      have hzx_real : ∀ j : Fin n,
          ∑ i : Fin m, (zx j i : ℝ) * ((b i : V) : ℝ) = (D₀ : ℝ) * x j := fun j ↦ by
        dsimp [zx]
        split_ifs with hxj
        · rw [hzu_real, hxj]
        · have hxjv : x j = v j := (hx j).resolve_left hxj
          rw [hzv_real, hxjv]
      have hzx_int : ∀ j : Fin n, mapX x j = ∑ i : Fin m, zx j i * M ^ (i : ℕ) := fun j ↦ by
        dsimp [mapX, zx, u', v']
        split_ifs <;> rfl
      let a : Fin m → ℤ := fun i ↦ ∑ j : Fin n, (y₁ j - y₂ j) * zx j i
      have ha : ∀ i : Fin m, |a i| < M := fun i ↦ by
        have hterm : ∀ j : Fin n, |(y₁ j - y₂ j) * zx j i| ≤ 2 * (|zu j i| + |zv j i|) := by
          intro j
          have hy12 : |y₁ j - y₂ j| ≤ 2 := by
            rcases hy₁ j with h1 | h1 <;> rcases hy₂ j with h2 | h2 <;> simp [h1, h2]
          have hzx_le : |zx j i| ≤ |zu j i| + |zv j i| := by
            dsimp [zx]
            split_ifs
            · exact le_add_of_nonneg_right (abs_nonneg _)
            · exact le_add_of_nonneg_left (abs_nonneg _)
          rw [abs_mul]
          exact mul_le_mul hy12 hzx_le (abs_nonneg _) (by norm_num)
        have hsum_le : |a i| ≤ ∑ j : Fin n, 2 * (|zu j i| + |zv j i|) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm j)
        rw [← Finset.mul_sum] at hsum_le
        have hK := hsum_j_le_K i
        dsimp [M]
        omega
      have hreal_zero : ∑ i : Fin m, (a i : ℝ) * ((b i : V) : ℝ) = 0 := by
        have hid : ∑ i : Fin m, (a i : ℝ) * ((b i : V) : ℝ) =
            (D₀ : ℝ) * (realIntInner x y₁ - realIntInner x y₂) := by
          dsimp [a]
          simp_rw [realIntInner_def, Int.cast_sum, Int.cast_mul, Int.cast_sub, Finset.sum_mul]
          rw [Finset.sum_comm]
          calc
            ∑ j : Fin n, ∑ i : Fin m, ((y₁ j : ℝ) - (y₂ j : ℝ)) * (zx j i : ℝ) *
                ((b i : V) : ℝ)
              = ∑ j : Fin n, ((y₁ j : ℝ) - (y₂ j : ℝ)) *
                  ∑ i : Fin m, (zx j i : ℝ) * ((b i : V) : ℝ) := by
                    refine Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i _ ↦ by ring
            _ = ∑ j : Fin n, ((y₁ j : ℝ) - (y₂ j : ℝ)) * ((D₀ : ℝ) * x j) := by
                    simp_rw [hzx_real]
            _ = (D₀ : ℝ) * (∑ j : Fin n, x j * (y₁ j : ℝ) - ∑ j : Fin n, x j * (y₂ j : ℝ)) := by
                    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hid, hinner, sub_self, mul_zero]
      have hint_zero : ∑ i : Fin m, a i * M ^ (i : ℕ) = 0 := (hbaseM_iff a ha).mpr hreal_zero
      have hdiff_eq : dotProduct (mapX x) y₁ - dotProduct (mapX x) y₂ =
          ∑ i : Fin m, a i * M ^ (i : ℕ) := by
        dsimp [a, dotProduct]
        simp_rw [hzx_int, Finset.sum_mul]
        rw [← Finset.sum_sub_distrib]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      linarith

end RationalVectorSpaceReduction

section RealTwoCubeMainTheorem

/-- **Three-regime anti-concentration remark for real two-cubes (Section 1, lines 423–426)**:
applying `thm_main1` as a black box via rational vector-space reduction yields the exact same
three anti-concentration bounds for arbitrary non-degenerate real two-cubes `A ⊆ ℝ^n` (`n ≥ 2`):
1. `O(√(ln n) n^{-0.5})` for general real two-cubes;
2. `O(√(ln n) n^{-1.5})` when all differences `d_j = u_j - v_j` are distinct;
3. `O(√(ln n) n^{-2.5})` when `{d_1, ..., d_n}` is a real weak Sidon set of size `n`. -/
theorem real_twoCube_remark (β : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (u v : Fin n → ℝ), (∀ j : Fin n, u j ≠ v j) →
      ∀ (B : Finset (Fin n → ℤ)),
        B ⊆ pmOneFinset n → (2 : ℝ) ^ (β * (n : ℝ)) ≤ (B.card : ℝ) →
        (((({x ∈ realTwoCube u v | ∃ r : ℝ,
              C * Real.sqrt (Real.log n) * (n : ℝ) ^ (-(1 / 2 : ℝ)) <
                ((B.filter fun y ↦ realIntInner x y = r).card : ℝ) /
                  (B.card : ℝ)}).ncard : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - β + δ))) ∧
        (Function.Injective (realTwoCubeDiff u v) →
          (((({x ∈ realTwoCube u v | ∃ r : ℝ,
              C * Real.sqrt (Real.log n) * (n : ℝ) ^ (-(3 / 2 : ℝ)) <
                ((B.filter fun y ↦ realIntInner x y = r).card : ℝ) /
                  (B.card : ℝ)}).ncard : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - β + δ)))) ∧
        ((Finset.univ.image (realTwoCubeDiff u v)).card = n →
          IsRealWeakSidon (Finset.univ.image (realTwoCubeDiff u v)) →
          (((({x ∈ realTwoCube u v | ∃ r : ℝ,
              C * Real.sqrt (Real.log n) * (n : ℝ) ^ (-(5 / 2 : ℝ)) <
                ((B.filter fun y ↦ realIntInner x y = r).card : ℝ) /
                  (B.card : ℝ)}).ncard : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - β + δ)))) := by
  classical
  obtain ⟨C, hC_pos, hmain1⟩ := thm_main1 β hδ
  refine ⟨C, hC_pos, fun n hn u v huv B hBsub hBcard ↦ ?_⟩
  obtain ⟨u', v', hu'v', hdiff_iff, hsidon_imp, mapX, hmapX_inj, hmapX_mem, hmapX_inner⟩ :=
    realTwoCube_to_intTwoCube u v huv
  have hZ := hmain1 n hn u' v' hu'v' B hBsub hBcard
  have hlog_pos : 0 < Real.sqrt (Real.log n) := by
    refine Real.sqrt_pos.mpr (Real.log_pos ?_)
    exact_mod_cast hn
  have hn_posR : (0 : ℝ) < (n : ℝ) := by positivity
  have htransfer : ∀ {p : ℝ},
      ((({x' ∈ twoCube u' v' | ∃ k : ℤ,
            C * Real.sqrt (Real.log n) * (n : ℝ) ^ (-p) <
              ((B.filter fun y ↦ dotProduct x' y = k).card : ℝ) / (B.card : ℝ)}).ncard : ℕ) :
            ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - β + δ)) →
      ((({x ∈ realTwoCube u v | ∃ r : ℝ,
            C * Real.sqrt (Real.log n) * (n : ℝ) ^ (-p) <
              ((B.filter fun y ↦ realIntInner x y = r).card : ℝ) / (B.card : ℝ)}).ncard : ℕ) :
            ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - β + δ)) := by
    intro p hbound
    let BadR : Set (Fin n → ℝ) := {x ∈ realTwoCube u v | ∃ r : ℝ,
      C * Real.sqrt (Real.log n) * (n : ℝ) ^ (-p) <
        ((B.filter fun y ↦ realIntInner x y = r).card : ℝ) / (B.card : ℝ)}
    let BadZ : Set (Fin n → ℤ) := {x' ∈ twoCube u' v' | ∃ k : ℤ,
      C * Real.sqrt (Real.log n) * (n : ℝ) ^ (-p) <
        ((B.filter fun y ↦ dotProduct x' y = k).card : ℝ) / (B.card : ℝ)}
    have hBadZ_fin : BadZ.Finite := by
      refine Set.Finite.subset ?_ (fun _ h ↦ h.1)
      rw [← coe_twoCubeFinset u' v']
      exact Finset.finite_toSet _
    have hBadR_fin : BadR.Finite := by
      refine Set.Finite.subset ?_ (fun _ h ↦ h.1)
      rw [← coe_realTwoCubeFinset u v]
      exact Finset.finite_toSet _
    have hmaps : Set.MapsTo mapX BadR BadZ := by
      rintro x ⟨hx, r, hr⟩
      refine ⟨hmapX_mem x hx, ?_⟩
      have hthr_pos : 0 < C * Real.sqrt (Real.log n) * (n : ℝ) ^ (-p) :=
        mul_pos (mul_pos hC_pos hlog_pos) (Real.rpow_pos_of_pos hn_posR _)
      have hcard_pos : 0 < (B.filter fun y ↦ realIntInner x y = r).card := by
        by_contra h0
        have heq0 : (B.filter fun y ↦ realIntInner x y = r).card = 0 := by omega
        simp [heq0] at hr
        linarith
      obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hcard_pos
      rw [Finset.mem_filter] at hy₀
      refine ⟨dotProduct (mapX x) y₀, ?_⟩
      have hsub : (B.filter fun y ↦ realIntInner x y = r) ⊆
          B.filter fun y ↦ dotProduct (mapX x) y = dotProduct (mapX x) y₀ := by
        intro y hy
        rw [Finset.mem_filter] at hy ⊢
        refine ⟨hy.1, hmapX_inner x hx y (hBsub hy.1) y₀ (hBsub hy₀.1) (hy.2.trans hy₀.2.symm)⟩
      have hcle : ((B.filter fun y ↦ realIntInner x y = r).card : ℝ) / (B.card : ℝ) ≤
          ((B.filter fun y ↦ dotProduct (mapX x) y = dotProduct (mapX x) y₀).card : ℝ) /
            (B.card : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (Nat.cast_nonneg _)
      exact hr.trans_le hcle
    have hinjR : Set.InjOn mapX BadR := hmapX_inj.mono (fun _ h ↦ h.1)
    have hnc : BadR.ncard ≤ BadZ.ncard :=
      Set.ncard_le_ncard_of_injOn mapX hmaps hinjR hBadZ_fin
    exact (Nat.cast_le.mpr hnc).trans hbound
  refine ⟨htransfer (by simpa [neg_div] using hZ.1), fun hdiff ↦ ?_, fun hcard hweak ↦ ?_⟩
  · refine htransfer (hZ.2.1 fun j₁ j₂ h ↦ ?_)
    exact hdiff ((hdiff_iff j₁ j₂).mp h)
  · have hdiffR : Function.Injective (realTwoCubeDiff u v) := by
      have hcard_eq : (Finset.univ.image (realTwoCubeDiff u v)).card =
          (Finset.univ : Finset (Fin n)).card := by
        simpa [Fintype.card_fin] using hcard
      have hinj := Finset.card_image_iff.mp hcard_eq
      intro a b hab
      exact hinj (Finset.mem_univ a) (Finset.mem_univ b) hab
    have hdiffZ : Function.Injective (twoCubeDiff u' v') := fun j₁ j₂ h ↦
      hdiffR ((hdiff_iff j₁ j₂).mp h)
    have hcardZ : (Finset.univ.image (twoCubeDiff u' v')).card = n := by
      rw [Finset.card_image_of_injective Finset.univ hdiffZ, Finset.card_univ, Fintype.card_fin]
    have hweakZ : IsWeakSidon (Finset.univ.image (twoCubeDiff u' v')) := by
      rw [isWeakSidon_def]
      rw [isRealWeakSidon_def] at hweak
      let S' := Finset.univ.image (twoCubeDiff u' v')
      let S := Finset.univ.image (realTwoCubeDiff u v)
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      let f : ℤ → ℝ := fun s' ↦ realTwoCubeDiff u v (Function.invFun (twoCubeDiff u' v') s')
      have hf_diff : ∀ j : Fin n, f (twoCubeDiff u' v' j) = realTwoCubeDiff u v j := fun j ↦
        congrArg (realTwoCubeDiff u v) (Function.leftInverse_invFun hdiffZ j)
      have hf_inj : Set.InjOn f S' := by
        intro s₁ hs₁ s₂ hs₂ hfeq
        rcases Finset.mem_image.mp hs₁ with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp hs₂ with ⟨j₂, _, rfl⟩
        rw [hf_diff j₁, hf_diff j₂] at hfeq
        rw [hdiffR hfeq]
      have hcard_le :
          Finset.card (((Fintype.piFinset fun _ : Fin 4 ↦ ({1, -1} : Finset ℤ)) ×ˢ
            (Fintype.piFinset fun _ : Fin 4 ↦ S')).filter
            (fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) ↦
              p.1 0 * p.2 0 + p.1 1 * p.2 1 = p.1 2 * p.2 2 + p.1 3 * p.2 3)) ≤
          Finset.card (((Fintype.piFinset fun _ : Fin 4 ↦ ({1, -1} : Finset ℤ)) ×ˢ
            (Fintype.piFinset fun _ : Fin 4 ↦ S)).filter
            (fun p : (Fin 4 → ℤ) × (Fin 4 → ℝ) ↦
              (p.1 0 : ℝ) * p.2 0 + (p.1 1 : ℝ) * p.2 1 =
                (p.1 2 : ℝ) * p.2 2 + (p.1 3 : ℝ) * p.2 3)) := by
        refine Finset.card_le_card_of_injOn
          (fun p ↦ (p.1, fun r : Fin 4 ↦ f (p.2 r))) ?_ ?_
        · intro p hp
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
          have hp2 : ∀ r : Fin 4, p.2 r ∈ S' := (Fintype.mem_piFinset.mp hp.1.2)
          have hmemS : (fun r : Fin 4 ↦ f (p.2 r)) ∈ Fintype.piFinset fun _ : Fin 4 ↦ S := by
            rw [Fintype.mem_piFinset]
            intro r
            rcases Finset.mem_image.mp (hp2 r) with ⟨jr, _, hjr⟩
            rw [← hjr, hf_diff jr]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ jr)
          refine ⟨⟨hp.1.1, hmemS⟩, ?_⟩
          choose j hj using fun r : Fin 4 ↦ Finset.mem_image.mp (hp2 r)
          have hε : ∀ r : Fin 4, p.1 r = 1 ∨ p.1 r = -1 := fun r ↦ by
            have hm := Fintype.mem_piFinset.mp hp.1.1 r
            rcases Finset.mem_insert.mp hm with h | h
            · exact Or.inl h
            · exact Or.inr (Finset.mem_singleton.mp h)
          have hZ_eq : p.1 0 * twoCubeDiff u' v' (j 0) + p.1 1 * twoCubeDiff u' v' (j 1) =
              p.1 2 * twoCubeDiff u' v' (j 2) + p.1 3 * twoCubeDiff u' v' (j 3) := by
            simpa only [fun r ↦ (hj r).2] using hp.2
          have hR_eq := hsidon_imp p.1 hε j hZ_eq
          have hfr : ∀ r : Fin 4, f (p.2 r) = realTwoCubeDiff u v (j r) := fun r ↦ by
            rw [← (hj r).2, hf_diff (j r)]
          simpa only [hfr] using hR_eq
        · intro p hp q hq hpq
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
          have h1 : p.1 = q.1 := (Prod.mk.inj hpq).1
          have h2 : p.2 = q.2 := by
            ext r
            have hr := congrFun (Prod.mk.inj hpq).2 r
            exact hf_inj (Fintype.mem_piFinset.mp hp.1.2 r)
              (Fintype.mem_piFinset.mp hq.1.2 r) hr
          exact Prod.ext h1 h2
      refine hcard_le.trans (hweak.trans_eq ?_)
      rw [show S'.card = n from hcardZ, hcard]
    exact htransfer (hZ.2.2 hcardZ hweakZ)

end RealTwoCubeMainTheorem

section NonVacuityWitness

/-- **Joint intended-domain non-vacuity witness for `real_twoCube_remark`**: constructs a concrete
irrational 5-dimensional real two-cube (`n = 5 ≥ 2`) whose coordinate differences are the shifted
Erdős parabola Sidon set scaled by `Real.sqrt 2` (`Set.IsAddSidon` hence `IsRealWeakSidon` of size
`5`), together with a half-cube `B ⊆ pmOneFinset 5` of size `16 ≥ 2^{5/2}`, yielding an explicit
good direction `x ∈ realTwoCube u v`. -/
theorem real_twoCube_remark_nonvacuous_witness :
    ∃ C : ℝ, 0 < C ∧ ∃ (u v : Fin 5 → ℝ), (∀ j : Fin 5, u j ≠ v j) ∧
      (Finset.univ.image (realTwoCubeDiff u v)).card = 5 ∧
      IsRealWeakSidon (Finset.univ.image (realTwoCubeDiff u v)) ∧
      ∃ B : Finset (Fin 5 → ℤ), B ⊆ pmOneFinset 5 ∧ B.card = 16 ∧
        (2 : ℝ) ^ ((1 / 2 : ℝ) * 5) ≤ (B.card : ℝ) ∧
        ∃ x ∈ realTwoCube u v, ∀ r : ℝ,
          ((B.filter fun y ↦ realIntInner x y = r).card : ℝ) / (B.card : ℝ) ≤
            C * Real.sqrt (Real.log 5) * (5 : ℝ) ^ (-(5 / 2 : ℝ)) := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let S_nat : Finset ℕ := Finset.erdosParabolaSidon 5
  have hS_card : S_nat.card = 5 := Finset.card_erdosParabolaSidon 5
  let e : Fin 5 ≃ S_nat := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
  let u : Fin 5 → ℝ := fun j ↦ ((e j).1 : ℝ) * Real.sqrt 2
  let v : Fin 5 → ℝ := fun _ ↦ -Real.sqrt 2
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have huv : ∀ j : Fin 5, u j ≠ v j := fun j h ↦ by
    dsimp [u, v] at h
    have hnonneg : 0 ≤ ((e j).1 : ℝ) * Real.sqrt 2 := mul_nonneg (Nat.cast_nonneg _) hsq2_pos.le
    linarith
  have hdiff_eq : ∀ j : Fin 5, realTwoCubeDiff u v j = (((e j).1 + 1 : ℕ) : ℝ) * Real.sqrt 2 := by
    intro j
    rw [realTwoCubeDiff_apply]
    dsimp [u, v]
    push_cast
    ring
  have hdiff_inj : Function.Injective (realTwoCubeDiff u v) := by
    intro j₁ j₂ h
    rw [hdiff_eq j₁, hdiff_eq j₂] at h
    have hR : (((e j₁).1 + 1 : ℕ) : ℝ) = (((e j₂).1 + 1 : ℕ) : ℝ) :=
      mul_right_cancel₀ hsq2_pos.ne' h
    have hnat : (e j₁).1 = (e j₂).1 := by
      have : (e j₁).1 + 1 = (e j₂).1 + 1 := by exact_mod_cast hR
      omega
    exact e.injective (Subtype.ext hnat)
  have hcard5 : (Finset.univ.image (realTwoCubeDiff u v)).card = 5 := by
    rw [Finset.card_image_of_injective Finset.univ hdiff_inj, Finset.card_univ, Fintype.card_fin]
  have hSidon : Set.IsAddSidon ((Finset.univ.image (realTwoCubeDiff u v) : Finset ℝ) : Set ℝ) := by
    rw [Set.isAddSidon_iff]
    rintro a ha b hb c hc d hd habcd
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb hc hd
    rcases ha with ⟨ja, rfl⟩
    rcases hb with ⟨jb, rfl⟩
    rcases hc with ⟨jc, rfl⟩
    rcases hd with ⟨jd, rfl⟩
    rw [hdiff_eq ja, hdiff_eq jb, hdiff_eq jc, hdiff_eq jd] at habcd ⊢
    have hmul_eq : ((((e ja).1 + 1 + ((e jb).1 + 1) : ℕ) : ℝ)) * Real.sqrt 2 =
        ((((e jc).1 + 1 + ((e jd).1 + 1) : ℕ) : ℝ)) * Real.sqrt 2 := by
      push_cast at habcd ⊢
      linarith
    have hnatR := mul_right_cancel₀ hsq2_pos.ne' hmul_eq
    have hnat : (e ja).1 + (e jb).1 = (e jc).1 + (e jd).1 := by
      have : (e ja).1 + 1 + ((e jb).1 + 1) = (e jc).1 + 1 + ((e jd).1 + 1) := by
        exact_mod_cast hnatR
      omega
    have hS_sidon := Set.isAddSidon_iff.mp
      (Finset.isAddSidon_erdosParabolaSidon (p := 5) (by decide))
    have hmem : ∀ j : Fin 5, (e j).1 ∈ (S_nat : Set ℕ) := fun j ↦ Finset.mem_coe.mpr (e j).2
    rcases hS_sidon (hmem ja) (hmem jb) (hmem jc) (hmem jd) hnat with ⟨hac, hbd⟩ | ⟨had, hbc⟩
    · refine Or.inl ⟨?_, ?_⟩ <;> simp [hac, hbd]
    · refine Or.inr ⟨?_, ?_⟩ <;> simp [had, hbc]
  have hweak : IsRealWeakSidon (Finset.univ.image (realTwoCubeDiff u v)) :=
    isRealWeakSidon_of_isAddSidon hSidon
  let B : Finset (Fin 5 → ℤ) := (pmOneFinset 5).filter fun y ↦ y 0 = 1
  have hBsub : B ⊆ pmOneFinset 5 := Finset.filter_subset _ _
  have hBcard : B.card = 16 := by
    have hbij : B.card = (pmOneFinset 4).card := by
      refine (Finset.card_bij (fun z _ ↦ Fin.cons (1 : ℤ) z) ?_ ?_ ?_).symm
      · intro z hz
        rw [mem_pmOneFinset_iff] at hz
        rw [Finset.mem_filter, mem_pmOneFinset_iff]
        exact ⟨fun i ↦ Fin.cases (Or.inl rfl) hz i, rfl⟩
      · intro z₁ _ z₂ _ hz
        ext i
        simpa using congrFun hz i.succ
      · intro y hy
        rw [Finset.mem_filter, mem_pmOneFinset_iff] at hy
        refine ⟨Fin.tail y, mem_pmOneFinset_iff.mpr fun j ↦ hy.1 j.succ, ?_⟩
        ext i
        exact Fin.cases hy.2.symm (fun _ ↦ rfl) i
    rw [hbij, card_pmOneFinset]
    norm_num
  have hBge : (2 : ℝ) ^ ((1 / 2 : ℝ) * 5) ≤ (B.card : ℝ) := by
    rw [hBcard]
    have hpow : (2 : ℝ) ^ ((1 / 2 : ℝ) * 5) ≤ (2 : ℝ) ^ (4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h16 : (2 : ℝ) ^ (4 : ℝ) = (16 : ℕ) := by norm_num
    exact hpow.trans_eq h16
  obtain ⟨C, hC_pos, hrem⟩ := real_twoCube_remark (1 / 2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)
  have hbad := (hrem 5 (by decide) u v huv B hBsub hBge).2.2 hcard5 hweak
  let BadSet : Set (Fin 5 → ℝ) := {x ∈ realTwoCube u v | ∃ r : ℝ,
    C * Real.sqrt (Real.log 5) * (5 : ℝ) ^ (-(5 / 2 : ℝ)) <
      ((B.filter fun y ↦ realIntInner x y = r).card : ℝ) / (B.card : ℝ)}
  let Bad : Finset (Fin 5 → ℝ) := (realTwoCubeFinset u v).filter fun x ↦
    ∃ r : ℝ, C * Real.sqrt (Real.log 5) * (5 : ℝ) ^ (-(5 / 2 : ℝ)) <
      ((B.filter fun y ↦ realIntInner x y = r).card : ℝ) / (B.card : ℝ)
  have hBad_eq : BadSet = (Bad : Set (Fin 5 → ℝ)) := by
    ext x
    simp [BadSet, Bad]
  have hBad_lt : Bad.card < (realTwoCubeFinset u v).card := by
    have hnc : (BadSet.ncard : ℝ) ≤ (2 : ℝ) ^ ((5 : ℕ) * (1 - 1 / 2 + 1 / 4 : ℝ)) := by
      simpa [BadSet] using hbad
    rw [hBad_eq, Set.ncard_coe_finset] at hnc
    have hpow : (2 : ℝ) ^ ((5 : ℕ) * (1 - 1 / 2 + 1 / 4 : ℝ)) < (2 : ℝ) ^ (4 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    have h16 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
    have hcard_lt : Bad.card < 32 := by
      have hreal : (Bad.card : ℝ) < 32 := by linarith
      exact_mod_cast hreal
    rw [card_realTwoCubeFinset_of_ne huv]
    omega
  have hdiff : ((realTwoCubeFinset u v) \ Bad).Nonempty :=
    Finset.nonempty_of_ne_empty fun hemp ↦ by
      have hsub : realTwoCubeFinset u v ⊆ Bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := Finset.card_le_card hsub
      omega
  obtain ⟨x, hx⟩ := hdiff
  rw [Finset.mem_sdiff, Finset.mem_filter] at hx
  refine ⟨C, hC_pos, u, v, huv, hcard5, hweak, B, hBsub, hBcard, hBge, x, ?_, fun r ↦ ?_⟩
  · exact (coe_realTwoCubeFinset u v) ▸ Finset.mem_coe.mpr hx.1
  · by_contra hlt
    push Not at hlt
    exact hx.2 ⟨hx.1, r, hlt⟩

end NonVacuityWitness

end Papers.arxiv_1811_06510

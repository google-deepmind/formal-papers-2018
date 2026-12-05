module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Watson, "Communication Complexity
   with Small Advantage", lipics-ccc-2018-9, DOI: https://doi.org/10.4230/LIPIcs.CCC.2018.9.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2018_9.Defs
public import Papers.lipics_ccc_2018_9.SetIntersectionIC

import all Papers.lipics_ccc_2018_9.Defs
import Papers.lipics_ccc_2018_9.InfoCostBasics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $\mathrm{WHICH}_\ell$ Information-Cost Direct-Sum Reduction (Lemma 9, §4.1–4.2)

This module proves Lemma 9 of Thomas Watson's *Communication Complexity with Small Advantage*
(LIPIcs CCC 2018):

- `lemma_9`: internal information-cost reduction from
  $(1 / 2 + \varepsilon / 2, (D_0 + D_1)/2)$-correct internal information cost of $F$ under $D_0$
  to $(1 / \ell + \varepsilon)$-correct randomized communication complexity of
  $\mathrm{WHICH}_\ell \circ F^\ell$ (§4.1–4.2).
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open CommunicationComplexity InformationTheory

namespace Papers.lipics_ccc_2018_9

/-! ### Private `PMF`, `CommTree`, and information-theory helpers -/

private lemma sum_pmf_coe_one {α : Type*} [Fintype α] (P : PMF α) : ∑ a : α, P a = 1 := by
  have hts : (∑' a : α, P a) = ∑ a : α, P a :=
    tsum_eq_sum fun a ha ↦ absurd (Finset.mem_univ a) ha
  rw [← hts, PMF.tsum_coe]

private lemma nonempty_of_pmf {α : Type*} (D : PMF α) : Nonempty α := by
  by_contra h
  have : IsEmpty α := not_nonempty_iff.mp h
  exact zero_ne_one ((tsum_empty (f := D)) ▸ D.tsum_coe)

private def pmfUnifFin (n : ℕ) (hn : 0 < n) : PMF (Fin n) :=
  PMF.ofFintype (fun _ : Fin n ↦ (n : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n))

@[simp]
private lemma pmfUnifFin_apply (n : ℕ) (hn : 0 < n) (i : Fin n) :
    pmfUnifFin n hn i = (n : ℝ≥0∞)⁻¹ := by
  simp [pmfUnifFin]

private def pmfPiFun {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (Q : ι → PMF α) : PMF (ι → α) :=
  PMF.ofFintype (fun f ↦ ∏ i : ι, Q i (f i)) (by
    rw [(Fintype.prod_sum (fun i a ↦ Q i a)).symm]; simp [sum_pmf_coe_one])

@[simp]
private lemma pmfPiFun_apply {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (Q : ι → PMF α) (f : ι → α) : pmfPiFun Q f = ∏ i : ι, Q i (f i) := by
  simp [pmfPiFun]

private lemma sum_pmfPiFun_ite {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (Q : ι → PMF α) (P : ι → Prop) [DecidablePred P] (v : ι → α) :
    ∑ f : ι → α, (if ∀ k, P k → f k = v k then ∏ k : ι, Q k (f k) else 0) =
      ∏ k : ι, if P k then Q k (v k) else 1 := by
  have hterm : ∀ f : ι → α,
      (if ∀ k, P k → f k = v k then ∏ k : ι, Q k (f k) else 0) =
        ∏ k : ι, if P k then (if f k = v k then Q k (f k) else 0) else Q k (f k) := fun f ↦ by
    by_cases hf : ∀ k, P k → f k = v k
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hf h)]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      by_cases hk : P k
      · simp [hk, hf k hk]
      · simp only [hk, ↓reduceIte]
    · simp only [hf, ↓reduceIte]; push Not at hf; obtain ⟨k₀, hk₀, hne⟩ := hf
      exact (Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀, hne])).symm
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun k a ↦ if P k then (if a = v k then Q k a else 0) else Q k a)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hk : P k <;> simp [hk, sum_pmf_coe_one]

private lemma sum_pmfPiFun_ite_mul {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (c : ℝ≥0∞) (A : Prop) (Q : ι → PMF α) (P : ι → Prop) (v : ι → α)
    [Decidable A] [DecidablePred P]
    [dAP : ∀ f : ι → α, Decidable (A ∧ ∀ k, P k → f k = v k)] :
    (∑ f : ι → α, @ite ℝ≥0∞ (A ∧ ∀ k, P k → f k = v k) (dAP f) (c * ∏ k : ι, Q k (f k)) 0) =
      if A then c * ∏ k : ι, if P k then Q k (v k) else 1 else 0 := by
  classical
  by_cases hA : A
  · simp only [hA, ↓reduceIte, true_and]
    rw [← sum_pmfPiFun_ite Q P v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    split_ifs <;> simp
  · simp only [hA, ↓reduceIte, false_and, Finset.sum_const_zero]

private lemma pmf_map_equiv_apply {α β : Type*} (P : PMF α) (e : α ≃ β) (b : β) :
    (P.map e) b = P (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a ha; simp [show b ≠ e a from fun h ↦ ha (by simp [h])]

private lemma bind_map_pair_apply {ι Ω : Type*} (μ : PMF ι) (Q : ι → PMF Ω) (i : ι) (ω : Ω) :
    (μ.bind fun j ↦ (Q j).map fun ω' ↦ (j, ω')) (i, ω) = μ i * Q i ω := by
  classical
  simp only [PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single i]
  · congr 1; rw [tsum_eq_single ω]; · simp
    · intro ω' hω'; simp [Ne.symm hω']
  · intro j hj; rw [mul_eq_zero]; right; rw [tsum_eq_zero_iff]; intro ω'; simp [Ne.symm hj]

private lemma pmfProd_map_pair_apply {Ω₁ Ω₂ α β : Type*}
    (P₁ : PMF Ω₁) (P₂ : PMF Ω₂) (f : Ω₁ → α) (g : Ω₂ → β) (a : α) (b : β) :
    ((pmfProd P₁ P₂).map fun ω ↦ (f ω.1, g ω.2)) (a, b) = (P₁.map f) a * (P₂.map g) b := by
  classical
  simp only [PMF.map_apply]; rw [tsum_prod']; simp_rw [pmfProd_apply]
  have hsplit : ∀ ω₁ ω₂,
      (if (a, b) = (f ω₁, g ω₂) then P₁ ω₁ * P₂ ω₂ else 0) =
        (if a = f ω₁ then P₁ ω₁ else 0) * (if b = g ω₂ then P₂ ω₂ else 0) := fun ω₁ ω₂ ↦ by
    by_cases ha : a = f ω₁ <;> by_cases hb : b = g ω₂ <;> simp [ha, hb]
  simp_rw [hsplit, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

private lemma condMutualInfoRVBits_map {Ω Ω' α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : PMF Ω) (φ : Ω → Ω') (U : Ω' → α) (V : Ω' → β) (W : Ω' → γ) :
    condMutualInfoRVBits (P.map φ) U V W = condMutualInfoRVBits P (U ∘ φ) (V ∘ φ) (W ∘ φ) := by
  simp only [condMutualInfoRVBits_def, condEntropyRVBits_def, PMF.map_comp]; rfl

private lemma condEntropyRVBits_comp_dep_inj_left {Ω α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω) (f : α → β → γ)
    (hf : ∀ b : β, Function.Injective (fun a ↦ f a b)) (U : Ω → α) (V : Ω → β) :
    condEntropyRVBits P (fun ω ↦ f (U ω) (V ω)) V = condEntropyRVBits P U V := by
  classical
  rw [condEntropyRVBits_def, condEntropyRVBits_def]; congr 1
  let q : PMF (α × β) := P.map fun ω ↦ (U ω, V ω)
  let φ : α × β → γ × β := fun p ↦ (f p.1 p.2, p.2)
  have hφ_inj : Function.Injective φ := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    rcases Prod.mk.inj h with ⟨ha, hb⟩; subst hb; exact Prod.ext (hf b₁ ha) rfl
  have hq' : (P.map fun ω ↦ (f (U ω) (V ω), V ω)) = q.map φ :=
    (PMF.map_comp (fun ω ↦ (U ω, V ω)) P φ).symm
  have hsnd : (q.map φ).map Prod.snd = q.map Prod.snd := PMF.map_comp φ q Prod.snd
  rw [hq', pmfCondEntropyReal_def, pmfCondEntropyReal_def, hsnd]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hzero : ∀ c ∈ (Finset.univ : Finset γ), c ∉ Finset.univ.image (fun a ↦ f a b) →
      ((q.map φ) (c, b)).toReal *
        Real.log (((q.map Prod.snd) b).toReal / ((q.map φ) (c, b)).toReal) = 0 := by
    intro c _ hc
    have hq0 : (q.map φ) (c, b) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]; rintro ⟨a, b'⟩
      simp only [ite_eq_right_iff, φ, Prod.mk.injEq]; rintro ⟨h1, rfl⟩
      exact False.elim (hc (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h1.symm⟩))
    simp [hq0]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun a ↦ f a b)) hzero,
    Finset.sum_image (fun _ _ _ _ hxy ↦ hf b hxy)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hval : (q.map φ) (f a b, b) = q (a, b) := by
    rw [PMF.map_apply, tsum_eq_single (a, b)]; · simp [φ]
    · rintro ⟨a₁, b₁⟩ hne
      have hneq : (f a b, b) ≠ φ (a₁, b₁) := fun h ↦ hne (hφ_inj (by simpa [φ] using h.symm))
      simp [hneq]
  rw [hval]

private lemma condMutualInfoRVBits_comp_dep_inj_left {Ω α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (P : PMF Ω) (f : α → γ → δ)
    (hf : ∀ w : γ, Function.Injective (fun a ↦ f a w)) (T : Ω → α) (U : Ω → β) (W : Ω → γ) :
    condMutualInfoRVBits P (fun ω ↦ f (T ω) (W ω)) U W = condMutualInfoRVBits P T U W := by
  rw [condMutualInfoRVBits_def, condMutualInfoRVBits_def,
    condEntropyRVBits_comp_dep_inj_left P f hf T W]
  have hpair : condEntropyRVBits P (fun ω ↦ (f (T ω) (W ω), U ω)) W =
      condEntropyRVBits P (fun ω ↦ (T ω, U ω)) W :=
    condEntropyRVBits_comp_dep_inj_left P (fun p w ↦ (f p.1 w, p.2))
      (fun w ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
        rcases Prod.mk.inj h with ⟨ha, hb⟩; exact Prod.ext (hf w ha) hb)
      (fun ω ↦ (T ω, U ω)) W
  rw [hpair]

private lemma condMutualInfoRVBits_bind_right_dep {ι Ω α β γ : Type*}
    [Fintype ι] [Fintype α] [Fintype β] [Fintype γ] (μ : PMF ι) (Q : ι → PMF Ω)
    (U : ι → Ω → α) (V : ι → Ω → β) (W : ι → Ω → γ) :
    condMutualInfoRVBits (μ.bind fun i ↦ (Q i).map fun ω ↦ (i, ω))
      (fun p ↦ U p.1 p.2) (fun p ↦ V p.1 p.2) (fun p ↦ (p.1, W p.1 p.2)) =
      ∑ i : ι, (μ i).toReal * condMutualInfoRVBits (Q i) (U i) (V i) (W i) := by
  let M : PMF (ι × Ω) := μ.bind fun i ↦ (Q i).map fun ω ↦ (i, ω)
  let Q' : ι → PMF (ι × Ω) := fun i ↦ (Q i).map fun ω ↦ (i, ω)
  have hM : M.map (fun p ↦ (p.1, p)) = μ.bind fun i ↦ (Q' i).map fun p ↦ (i, p) := by
    classical
    ext ⟨i, j, ω⟩; rw [bind_map_pair_apply, PMF.map_apply]
    by_cases hij : i = j
    · subst hij; rw [tsum_eq_single (i, ω)]
      · simp only [↓reduceIte, M, Q', bind_map_pair_apply, PMF.map_apply]
        congr 1; rw [tsum_eq_single ω]; · simp
        · intro ω' hω'; simp [Ne.symm hω']
      · rintro ⟨j', ω'⟩ hne
        simp [show (i, i, ω) ≠ (j', j', ω') from fun h ↦ hne (Prod.mk.inj h).2.symm]
    · have hR : Q' i (j, ω) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]; intro ω'; simp [Ne.symm hij]
      rw [hR, mul_zero, tsum_eq_zero_iff]; rintro ⟨j', ω'⟩
      have hneq : (i, j, ω) ≠ (j', j', ω') := fun h ↦ by
        rcases Prod.mk.inj h with ⟨h1, h2⟩; exact hij (h1.trans (Prod.mk.inj h2).1.symm)
      simp [hneq]
  have h := condMutualInfoRVBits_bind_right μ Q'
    (fun p ↦ U p.1 p.2) (fun p ↦ V p.1 p.2) (fun p ↦ W p.1 p.2)
  rw [← hM, condMutualInfoRVBits_map] at h
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ congrArg ((μ i).toReal * ·) ?_)
  exact condMutualInfoRVBits_map (Q i) (fun ω ↦ (i, ω))
    (fun p ↦ U p.1 p.2) (fun p ↦ V p.1 p.2) (fun p ↦ W p.1 p.2)

private lemma condMutualInfoRVBits_pmfProd_indep_snd {Ω₁ Ω₂ α γ δ : Type*}
    [Fintype α] [Fintype γ] [Fintype δ] (P₁ : PMF Ω₁) (P₂ : PMF Ω₂)
    (A : Ω₁ → α) (B : Ω₁ → γ) (Z : Ω₂ → δ) :
    condMutualInfoRVBits (pmfProd P₁ P₂) (fun ω ↦ A ω.1) (fun ω ↦ Z ω.2) (fun ω ↦ B ω.1) = 0 := by
  let P := pmfProd P₁ P₂
  rw [condMutualInfoRVBits_eq_zero_iff]; intro a z b
  let e12 : (α × γ) × δ ≃ α × δ × γ :=
    { toFun := fun p ↦ (p.1.1, p.2, p.1.2), invFun := fun p ↦ ((p.1, p.2.2), p.2.1),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let e23 : γ × δ ≃ δ × γ := Equiv.prodComm γ δ
  have h12 : (P.map fun ω ↦ (A ω.1, Z ω.2, B ω.1)) (a, z, b) =
      (P₁.map fun ω₁ ↦ (A ω₁, B ω₁)) (a, b) * (P₂.map Z) z := by
    have he := pmf_map_equiv_apply (P.map fun ω ↦ ((A ω.1, B ω.1), Z ω.2)) e12 (a, z, b)
    rw [PMF.map_comp] at he
    change (P.map fun ω ↦ (A ω.1, Z ω.2, B ω.1)) (a, z, b) = _ at he
    rw [he, show e12.symm (a, z, b) = ((a, b), z) from rfl,
      pmfProd_map_pair_apply P₁ P₂ (fun ω₁ ↦ (A ω₁, B ω₁)) Z (a, b) z]
  have hB : (P.map fun ω ↦ B ω.1) b = (P₁.map B) b := by
    change (P.map (B ∘ Prod.fst)) b = _; rw [← PMF.map_comp, pmfProd_map_fst]
  have hAB : (P.map fun ω ↦ (A ω.1, B ω.1)) (a, b) = (P₁.map fun ω₁ ↦ (A ω₁, B ω₁)) (a, b) := by
    change (P.map ((fun ω₁ ↦ (A ω₁, B ω₁)) ∘ Prod.fst)) (a, b) = _
    rw [← PMF.map_comp, pmfProd_map_fst]
  have hZB : (P.map fun ω ↦ (Z ω.2, B ω.1)) (z, b) = (P₁.map B) b * (P₂.map Z) z := by
    have he := pmf_map_equiv_apply (P.map fun ω ↦ (B ω.1, Z ω.2)) e23 (z, b)
    rw [PMF.map_comp] at he
    change (P.map fun ω ↦ (Z ω.2, B ω.1)) (z, b) = _ at he
    rw [he, show e23.symm (z, b) = (b, z) from rfl, pmfProd_map_pair_apply P₁ P₂ B Z b z]
  rw [h12, hB, hAB, hZB]; ring

private lemma condMutualInfoRVBits_pmfProd_cond_indep {Ω₁ Ω₂ α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (P₁ : PMF Ω₁) (P₂ : PMF Ω₂)
    (T : Ω₁ → α) (U : Ω₁ → β) (W : Ω₁ → γ) (Z : Ω₂ → δ) :
    condMutualInfoRVBits (pmfProd P₁ P₂) (fun ω ↦ T ω.1) (fun ω ↦ U ω.1)
      (fun ω ↦ (W ω.1, Z ω.2)) = condMutualInfoRVBits P₁ T U W := by
  let P := pmfProd P₁ P₂
  have h1 := condMutualInfoRVBits_prod_right P (fun ω ↦ T ω.1) (fun ω ↦ U ω.1) (fun ω ↦ Z ω.2)
    (fun ω ↦ W ω.1)
  have h2 := condMutualInfoRVBits_prod_right P (fun ω ↦ T ω.1) (fun ω ↦ Z ω.2) (fun ω ↦ U ω.1)
    (fun ω ↦ W ω.1)
  have hswap : condMutualInfoRVBits P (fun ω ↦ T ω.1) (fun ω ↦ (U ω.1, Z ω.2)) (fun ω ↦ W ω.1) =
      condMutualInfoRVBits P (fun ω ↦ T ω.1) (fun ω ↦ (Z ω.2, U ω.1)) (fun ω ↦ W ω.1) :=
    (condMutualInfoRVBits_comp_equiv_snd P (Equiv.prodComm β δ) (fun ω ↦ T ω.1)
      (fun ω ↦ (U ω.1, Z ω.2)) (fun ω ↦ W ω.1)).symm
  have hz1 : condMutualInfoRVBits P (fun ω ↦ T ω.1) (fun ω ↦ Z ω.2) (fun ω ↦ W ω.1) = 0 :=
    condMutualInfoRVBits_pmfProd_indep_snd P₁ P₂ T W Z
  have hz2 : condMutualInfoRVBits P (fun ω ↦ T ω.1) (fun ω ↦ Z ω.2)
      (fun ω ↦ (U ω.1, W ω.1)) = 0 :=
    condMutualInfoRVBits_pmfProd_indep_snd P₁ P₂ T (fun ω₁ ↦ (U ω₁, W ω₁)) Z
  have hcommW : condMutualInfoRVBits P (fun ω ↦ T ω.1) (fun ω ↦ U ω.1)
      (fun ω ↦ (Z ω.2, W ω.1)) =
      condMutualInfoRVBits P (fun ω ↦ T ω.1) (fun ω ↦ U ω.1) (fun ω ↦ (W ω.1, Z ω.2)) :=
    (condMutualInfoRVBits_comp_equiv_right P (Equiv.prodComm δ γ)
      (fun ω ↦ T ω.1) (fun ω ↦ U ω.1) (fun ω ↦ (Z ω.2, W ω.1))).symm
  have hfst : condMutualInfoRVBits P (fun ω ↦ T ω.1) (fun ω ↦ U ω.1) (fun ω ↦ W ω.1) =
      condMutualInfoRVBits P₁ T U W := by
    have hmap := condMutualInfoRVBits_map P Prod.fst T U W
    rw [show P.map Prod.fst = P₁ from pmfProd_map_fst P₁ P₂] at hmap; exact hmap.symm
  linarith

private lemma commTree_leafIndex_restrict_val {X Y X' Y' Λ : Type*}
    (T : CommTree X Y Λ) (ιX : X' → X) (ιY : Y' → Y) (x' : X') (y' : Y') :
    ((T.restrict ιX ιY).leafIndex x' y').1 = (T.leafIndex (ιX x') (ιY y')).1 := by
  induction T with
  | leaf _ => rfl
  | alice d _ _ ihz iho =>
    simp only [CommTree.restrict_alice, CommTree.leafIndex_alice, Function.comp_apply]
    by_cases h : d (ιX x') = true <;> simp [h, ihz, iho]
  | bob d _ _ ihz iho =>
    simp only [CommTree.restrict_bob, CommTree.leafIndex_bob, Function.comp_apply]
    by_cases h : d (ιY y') = true <;> simp [h, ihz, iho]

private lemma commTree_leafIndex_mapLeaves_val {X Y Λ Λ' : Type*}
    (T : CommTree X Y Λ) (φ : Λ → Λ') (x : X) (y : Y) :
    ((T.mapLeaves φ).leafIndex x y).1 = (T.leafIndex x y).1 := by
  induction T with
  | leaf _ => rfl
  | alice d _ _ ihz iho =>
    simp only [CommTree.mapLeaves_alice, CommTree.leafIndex_alice]
    by_cases h : d x = true <;> simp [h, ihz, iho]
  | bob d _ _ ihz iho =>
    simp only [CommTree.mapLeaves_bob, CommTree.leafIndex_bob]
    by_cases h : d y = true <;> simp [h, ihz, iho]

private lemma composeFun_whichFn_unambigThreeEq_eq (ℓ m : ℕ) (hℓ : 0 < ℓ) :
    composeFun (whichFn ℓ hℓ) (unambigThreeEq m) = whichUnambigThreeEq ℓ m hℓ :=
  PartialCommFun.ext (whichUnambigThreeEq_dom ℓ m hℓ).symm
    (funext fun p ↦ (whichUnambigThreeEq_eval ℓ m hℓ p.1 p.2).symm)

private lemma whichUnambigInter_eq (ℓ m : ℕ) (hℓ : 0 < ℓ) :
    whichUnambigInter ℓ m hℓ = composeFun (whichFn ℓ hℓ) (unambigInter m) :=
  PartialCommFun.ext (whichUnambigInter_dom ℓ m hℓ)
    (funext fun p ↦ whichUnambigInter_eval ℓ m hℓ p.1 p.2)

/-! ### 1. Lemma 9 (§4.1–4.2) -/

private def condXGivenY {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (D0 : PMF (X × Y)) (y : Y) : PMF X :=
  let qy := (D0.map Prod.snd) y
  if hq : qy = 0 then PMF.pure (Classical.arbitrary X)
  else PMF.ofFintype (fun x ↦ D0 (x, y) / qy) (by
    classical
    have hsum : ∑ x : X, D0 (x, y) = qy := by
      dsimp only [qy]; rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single y (fun y' _ hy' ↦ by simp [Ne.symm hy'])
        (fun hy ↦ absurd (Finset.mem_univ y) hy)]; simp
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hsum, ← div_eq_mul_inv]
    exact ENNReal.div_self hq (PMF.apply_ne_top _ y))

private lemma mul_condXGivenY {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (D0 : PMF (X × Y)) (x : X) (y : Y) :
    (D0.map Prod.snd) y * condXGivenY D0 y x = D0 (x, y) := by
  classical
  dsimp only [condXGivenY]
  by_cases hq : (D0.map Prod.snd) y = 0
  · have hsum : ∑ x' : X, D0 (x', y) = 0 := by
      have hmap : (D0.map Prod.snd) y = ∑ x' : X, D0 (x', y) := by
        rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        rw [Finset.sum_eq_single y (fun y' _ hy' ↦ by simp [Ne.symm hy'])
          (fun hy ↦ absurd (Finset.mem_univ y) hy)]; simp
      rwa [← hmap]
    have hle : D0 (x, y) ≤ ∑ x' : X, D0 (x', y) :=
      Finset.single_le_sum (f := fun x' : X ↦ D0 (x', y)) (fun _ _ ↦ bot_le) (Finset.mem_univ x)
    simp [hq, le_antisymm (hle.trans (le_of_eq hsum)) bot_le]
  · simp only [hq, ↓reduceDIte, PMF.ofFintype_apply]
    exact ENNReal.mul_div_cancel hq (PMF.apply_ne_top _ y)

private def condYGivenX {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (D0 : PMF (X × Y)) (x : X) : PMF Y :=
  let qx := (D0.map Prod.fst) x
  if hq : qx = 0 then PMF.pure (Classical.arbitrary Y)
  else PMF.ofFintype (fun y ↦ D0 (x, y) / qx) (by
    classical
    have hsum : ∑ y : Y, D0 (x, y) = qx := by
      dsimp only [qx]; rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type,
        Finset.sum_eq_single x (fun x' _ hx' ↦ by simp [Ne.symm hx'])
          (fun hx ↦ absurd (Finset.mem_univ x) hx)]; simp
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hsum, ← div_eq_mul_inv]
    exact ENNReal.div_self hq (PMF.apply_ne_top _ x))

private lemma mul_condYGivenX {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (D0 : PMF (X × Y)) (x : X) (y : Y) :
    (D0.map Prod.fst) x * condYGivenX D0 x y = D0 (x, y) := by
  classical
  dsimp only [condYGivenX]
  by_cases hq : (D0.map Prod.fst) x = 0
  · have hsum : ∑ y' : Y, D0 (x, y') = 0 := by
      have hmap : (D0.map Prod.fst) x = ∑ y' : Y, D0 (x, y') := by
        rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type,
          Finset.sum_eq_single x (fun x' _ hx' ↦ by simp [Ne.symm hx'])
            (fun hx ↦ absurd (Finset.mem_univ x) hx)]; simp
      rwa [← hmap]
    have hle : D0 (x, y) ≤ ∑ y' : Y, D0 (x, y') :=
      Finset.single_le_sum (f := fun y' : Y ↦ D0 (x, y')) (fun _ _ ↦ bot_le) (Finset.mem_univ y)
    simp [hq, le_antisymm (hle.trans (le_of_eq hsum)) bot_le]
  · simp only [hq, ↓reduceDIte, PMF.ofFintype_apply]
    exact ENNReal.mul_div_cancel hq (PMF.apply_ne_top _ x)

private def l9EmbX {ℓ : ℕ} {X Y : Type*} (i : Fin ℓ) (xPref : Fin ℓ → X) (ySuff : Fin ℓ → Y)
    (x : X) (fA : Fin ℓ × Y → X) : Fin ℓ → X :=
  fun k ↦ if k < i then xPref k else if k = i then x else fA (k, ySuff k)

private def l9EmbY {ℓ : ℕ} {X Y : Type*} (i : Fin ℓ) (xPref : Fin ℓ → X) (ySuff : Fin ℓ → Y)
    (y : Y) (fB : Fin ℓ × X → Y) : Fin ℓ → Y :=
  fun k ↦ if k < i then fB (k, xPref k) else if k = i then y else ySuff k

private abbrev L9Pub (ℓ : ℕ) (X Y : Type*) (nPub : ℕ) :=
  Fin ℓ × (Fin ℓ → X) × (Fin ℓ → Y) × Fin nPub

private abbrev L9Alice (ℓ : ℕ) (X Y : Type*) (nAlice : ℕ) :=
  Fin nAlice × (Fin ℓ × Y → X)

private abbrev L9Bob (ℓ : ℕ) (X Y : Type*) (nBob : ℕ) :=
  Fin nBob × (Fin ℓ × X → Y)

private abbrev L9Slice {ℓ : ℕ} (X Y : Type*)
    (P : RandCommProtocol (Fin ℓ → X) (Fin ℓ → Y) (Fin ℓ)) :=
  ((Fin ℓ → X) × (Fin ℓ → Y) × Fin P.nPub) ×
    ((X × Y) × L9Alice ℓ X Y P.nAlice × L9Bob ℓ X Y P.nBob)

private def l9SlicePMF {ℓ : ℕ} {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Nonempty X] [Nonempty Y] (P : RandCommProtocol (Fin ℓ → X) (Fin ℓ → Y) (Fin ℓ))
    (D0 D' : PMF (X × Y)) : PMF (L9Slice X Y P) :=
  pmfProd
    (pmfProd (pmfPiFun fun _ : Fin ℓ ↦ D0.map Prod.fst)
      (pmfProd (pmfPiFun fun _ : Fin ℓ ↦ D0.map Prod.snd) P.pubDist))
    (pmfProd D'
      (pmfProd (pmfProd P.aliceDist (pmfPiFun fun p : Fin ℓ × Y ↦ condXGivenY D0 p.2))
        (pmfProd P.bobDist (pmfPiFun fun p : Fin ℓ × X ↦ condYGivenX D0 p.2))))

private def l9SliceToJoint {ℓ : ℕ} {X Y : Type*}
    (P : RandCommProtocol (Fin ℓ → X) (Fin ℓ → Y) (Fin ℓ)) (i : Fin ℓ) :
    L9Slice X Y P → ((Fin ℓ → X) × (Fin ℓ → Y)) × (Fin P.nPub × Fin P.nAlice × Fin P.nBob) :=
  fun s ↦ ((l9EmbX i s.1.1 s.1.2.1 s.2.1.1 s.2.2.1.2,
    l9EmbY i s.1.1 s.1.2.1 s.2.1.2 s.2.2.2.2), (s.1.2.2, s.2.2.1.1, s.2.2.2.1))

private lemma l9SliceToJoint_map_eq {ℓ : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (P : RandCommProtocol (Fin ℓ → X) (Fin ℓ → Y) (Fin ℓ))
    (D0 D' : PMF (X × Y)) (i : Fin ℓ) :
    let Dprod := (pmfPi fun k : Fin ℓ ↦ if k = i then D' else D0).map
      fun f ↦ (fun k ↦ (f k).1, fun k ↦ (f k).2)
    (l9SlicePMF P D0 D').map (l9SliceToJoint P i) = P.jointPMF Dprod := by
  intro Dprod
  ext ⟨⟨Xvec, Yvec⟩, rPub, rA, rB⟩
  have hDprod : Dprod (Xvec, Yvec) =
      ∏ k : Fin ℓ, (if k = i then D' else D0) (Xvec k, Yvec k) := by
    dsimp only [Dprod]; rw [PMF.map_apply, tsum_eq_single (fun k ↦ (Xvec k, Yvec k))]
    · simp [pmfPi_apply]
    · intro f hf
      have hne : (Xvec, Yvec) ≠ (fun k ↦ (f k).1, fun k ↦ (f k).2) := fun h ↦ hf <| by
        ext k; exacts [(congrFun (congrArg Prod.fst h) k).symm,
          (congrFun (congrArg Prod.snd h) k).symm]
      simp [hne]
  rw [P.jointPMF_apply, hDprod, PMF.map_apply, tsum_fintype]
  have hiff : ∀ (xPref : Fin ℓ → X) (ySuff : Fin ℓ → Y) (rPub' : Fin P.nPub)
      (x : X) (y : Y) (rA' : Fin P.nAlice) (fA : Fin ℓ × Y → X)
      (rB' : Fin P.nBob) (fB : Fin ℓ × X → Y),
      ((Xvec, Yvec), rPub, rA, rB) =
        l9SliceToJoint P i ((xPref, ySuff, rPub'), ((x, y), (rA', fA), (rB', fB))) ↔
      (rPub' = rPub ∧ rA' = rA ∧ rB' = rB ∧ x = Xvec i ∧ y = Yvec i ∧
        (∀ k : Fin ℓ, k < i → xPref k = Xvec k) ∧
        (∀ k : Fin ℓ, i < k → ySuff k = Yvec k) ∧
        (∀ p : Fin ℓ × Y, (i < p.1 ∧ p.2 = Yvec p.1) → fA p = Xvec p.1) ∧
        (∀ p : Fin ℓ × X, (p.1 < i ∧ p.2 = Xvec p.1) → fB p = Yvec p.1)) := by
    intro xPref ySuff rPub' x y rA' fA rB' fB
    constructor
    · intro h
      rcases Prod.mk.inj h with ⟨hXY, hr⟩; rcases Prod.mk.inj hXY with ⟨hX, hY⟩
      rcases Prod.mk.inj hr with ⟨hrPub, hrAB⟩; rcases Prod.mk.inj hrAB with ⟨hrA, hrB⟩
      refine ⟨hrPub.symm, hrA.symm, hrB.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [l9SliceToJoint, l9EmbX] using (congrFun hX i).symm
      · simpa [l9SliceToJoint, l9EmbY] using (congrFun hY i).symm
      · intro k hki; simpa [l9SliceToJoint, l9EmbX, hki] using (congrFun hX k).symm
      · intro k hik
        have h1 : ¬ k < i := not_lt_of_gt hik; have h2 : k ≠ i := ne_of_gt hik
        simpa [l9SliceToJoint, l9EmbY, h1, h2] using (congrFun hY k).symm
      · rintro ⟨k, y'⟩ ⟨hik, hy'⟩; dsimp only at hik hy'; rw [hy']
        have h1 : ¬ k < i := not_lt_of_gt hik; have h2 : k ≠ i := ne_of_gt hik
        have hXk := (congrFun hX k).symm; have hYk := (congrFun hY k).symm
        simp only [l9EmbY, h1, h2, ↓reduceIte] at hYk
        simp only [l9EmbX, h1, h2, ↓reduceIte, hYk] at hXk; exact hXk
      · rintro ⟨k, x'⟩ ⟨hki, hx'⟩; dsimp only at hki hx'; rw [hx']
        have hXk := (congrFun hX k).symm; have hYk := (congrFun hY k).symm
        simp only [l9EmbX, hki, ↓reduceIte] at hXk
        simp only [l9EmbY, hki, ↓reduceIte, hXk] at hYk; exact hYk
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, hxP, hyS, hfA, hfB⟩
      refine Prod.ext (Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)) rfl
      · dsimp only [l9SliceToJoint, l9EmbX]
        rcases lt_trichotomy k i with hlt | rfl | hgt
        · simp [hlt, hxP k hlt]
        · simp
        · have h1 : ¬ k < i := not_lt_of_gt hgt; have h2 : k ≠ i := ne_of_gt hgt
          simp only [h1, h2, ↓reduceIte, hyS k hgt]; exact (hfA (k, Yvec k) ⟨hgt, rfl⟩).symm
      · dsimp only [l9SliceToJoint, l9EmbY]
        rcases lt_trichotomy k i with hlt | rfl | hgt
        · simp only [hlt, ↓reduceIte, hxP k hlt]; exact (hfB (k, Xvec k) ⟨hlt, rfl⟩).symm
        · simp
        · have h1 : ¬ k < i := not_lt_of_gt hgt; have h2 : k ≠ i := ne_of_gt hgt
          simp [h1, h2, hyS k hgt]
  trans (∑ p : L9Slice X Y P,
      if ((Xvec, Yvec), rPub, rA, rB) = l9SliceToJoint P i p then
        l9SlicePMF P D0 D' p
      else 0)
  · exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> rfl
  calc (∑ p : L9Slice X Y P,
        if ((Xvec, Yvec), rPub, rA, rB) = l9SliceToJoint P i p then
          l9SlicePMF P D0 D' p
        else 0)
      = ∑ xPref : Fin ℓ → X, ∑ ySuff : Fin ℓ → Y, ∑ fA : Fin ℓ × Y → X, ∑ fB : Fin ℓ × X → Y,
          if (∀ k : Fin ℓ, k < i → xPref k = Xvec k) ∧ (∀ k : Fin ℓ, i < k → ySuff k = Yvec k) ∧
              (∀ p : Fin ℓ × Y, (i < p.1 ∧ p.2 = Yvec p.1) → fA p = Xvec p.1) ∧
              (∀ p : Fin ℓ × X, (p.1 < i ∧ p.2 = Xvec p.1) → fB p = Yvec p.1) then
            (P.pubDist rPub * (P.aliceDist rA * P.bobDist rB)) * D' (Xvec i, Yvec i) *
              (∏ k : Fin ℓ, (D0.map Prod.fst) (xPref k)) *
              (∏ k : Fin ℓ, (D0.map Prod.snd) (ySuff k)) *
              (∏ p : Fin ℓ × Y, condXGivenY D0 p.2 (fA p)) *
              (∏ p : Fin ℓ × X, condYGivenX D0 p.2 (fB p))
          else 0 := by
        simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun xPref _ ↦ Finset.sum_congr rfl fun ySuff _ ↦ ?_
        calc (∑ rPub' : Fin P.nPub, ∑ x : X, ∑ y : Y, ∑ rA' : Fin P.nAlice,
                ∑ fA : Fin ℓ × Y → X, ∑ rB' : Fin P.nBob, ∑ fB : Fin ℓ × X → Y,
                  if ((Xvec, Yvec), rPub, rA, rB) =
                      l9SliceToJoint P i ((xPref, ySuff, rPub'), ((x, y), (rA', fA), (rB', fB)))
                  then l9SlicePMF P D0 D' ((xPref, ySuff, rPub'), ((x, y), (rA', fA), (rB', fB)))
                  else 0)
            = ∑ rPub' : Fin P.nPub, ∑ x : X, ∑ y : Y, ∑ rA' : Fin P.nAlice,
                ∑ fA : Fin ℓ × Y → X, ∑ rB' : Fin P.nBob, ∑ fB : Fin ℓ × X → Y,
                  if rPub' = rPub ∧ rA' = rA ∧ rB' = rB ∧ x = Xvec i ∧ y = Yvec i ∧
                      (∀ k : Fin ℓ, k < i → xPref k = Xvec k) ∧
                      (∀ k : Fin ℓ, i < k → ySuff k = Yvec k) ∧
                      (∀ p : Fin ℓ × Y, (i < p.1 ∧ p.2 = Yvec p.1) → fA p = Xvec p.1) ∧
                      (∀ p : Fin ℓ × X, (p.1 < i ∧ p.2 = Xvec p.1) → fB p = Yvec p.1) then
                    l9SlicePMF P D0 D' ((xPref, ySuff, rPub'), ((x, y), (rA', fA), (rB', fB)))
                  else 0 := by
              refine Finset.sum_congr rfl fun rPub' _ ↦ Finset.sum_congr rfl fun x _ ↦
                Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun rA' _ ↦
                Finset.sum_congr rfl fun fA _ ↦ Finset.sum_congr rfl fun rB' _ ↦
                Finset.sum_congr rfl fun fB _ ↦ ?_
              exact if_congr (hiff xPref ySuff rPub' x y rA' fA rB' fB) rfl rfl
          _ = ∑ fA : Fin ℓ × Y → X, ∑ fB : Fin ℓ × X → Y,
                if (∀ k : Fin ℓ, k < i → xPref k = Xvec k) ∧
                    (∀ k : Fin ℓ, i < k → ySuff k = Yvec k) ∧
                    (∀ p : Fin ℓ × Y, (i < p.1 ∧ p.2 = Yvec p.1) → fA p = Xvec p.1) ∧
                    (∀ p : Fin ℓ × X, (p.1 < i ∧ p.2 = Xvec p.1) → fB p = Yvec p.1) then
                  (P.pubDist rPub * (P.aliceDist rA * P.bobDist rB)) * D' (Xvec i, Yvec i) *
                    (∏ k : Fin ℓ, (D0.map Prod.fst) (xPref k)) *
                    (∏ k : Fin ℓ, (D0.map Prod.snd) (ySuff k)) *
                    (∏ p : Fin ℓ × Y, condXGivenY D0 p.2 (fA p)) *
                    (∏ p : Fin ℓ × X, condYGivenX D0 p.2 (fB p))
                else 0 := by
              rw [Finset.sum_eq_single rPub (fun _ _ h ↦ by simp [h])
                (fun h ↦ absurd (Finset.mem_univ _) h)]
              rw [Finset.sum_eq_single (Xvec i) (fun _ _ h ↦ by simp [h])
                (fun h ↦ absurd (Finset.mem_univ _) h)]
              rw [Finset.sum_eq_single (Yvec i) (fun _ _ h ↦ by simp [h])
                (fun h ↦ absurd (Finset.mem_univ _) h)]
              rw [Finset.sum_eq_single rA (fun _ _ h ↦ by simp [h])
                (fun h ↦ absurd (Finset.mem_univ _) h)]
              refine Finset.sum_congr rfl fun fA _ ↦ ?_
              rw [Finset.sum_eq_single rB (fun _ _ h ↦ by simp [h])
                (fun h ↦ absurd (Finset.mem_univ _) h)]
              refine Finset.sum_congr rfl fun fB _ ↦ ?_
              simp only [true_and, l9SlicePMF, pmfProd_apply, pmfPiFun_apply]
              split_ifs <;> [ring; rfl]
    _ = (∏ k : Fin ℓ, (if k = i then D' else D0) (Xvec k, Yvec k)) *
          (P.pubDist rPub * (P.aliceDist rA * P.bobDist rB)) := by
        let pA : ℝ≥0∞ := ∏ p : Fin ℓ × Y,
          if i < p.1 ∧ p.2 = Yvec p.1 then condXGivenY D0 p.2 (Xvec p.1) else 1
        let pB : ℝ≥0∞ := ∏ p : Fin ℓ × X,
          if p.1 < i ∧ p.2 = Xvec p.1 then condYGivenX D0 p.2 (Yvec p.1) else 1
        let c0 : ℝ≥0∞ := (P.pubDist rPub * (P.aliceDist rA * P.bobDist rB)) * D' (Xvec i, Yvec i)
        let pS : ℝ≥0∞ := ∏ k : Fin ℓ, if i < k then (D0.map Prod.snd) (Yvec k) else 1
        have hswapB : ∀ (xPref : Fin ℓ → X) (ySuff : Fin ℓ → Y) (fA : Fin ℓ × Y → X),
            (∑ fB : Fin ℓ × X → Y,
              if (∀ k < i, xPref k = Xvec k) ∧ (∀ k : Fin ℓ, i < k → ySuff k = Yvec k) ∧
                  (∀ p : Fin ℓ × Y, i < p.1 ∧ p.2 = Yvec p.1 → fA p = Xvec p.1) ∧
                  ∀ p : Fin ℓ × X, p.1 < i ∧ p.2 = Xvec p.1 → fB p = Yvec p.1 then
                c0 * (∏ k, (D0.map Prod.fst) (xPref k)) * (∏ k, (D0.map Prod.snd) (ySuff k)) *
                  (∏ p : Fin ℓ × Y, condXGivenY D0 p.2 (fA p)) *
                  ∏ p : Fin ℓ × X, condYGivenX D0 p.2 (fB p)
              else 0) =
            if (∀ k < i, xPref k = Xvec k) ∧ (∀ k : Fin ℓ, i < k → ySuff k = Yvec k) ∧
                ∀ p : Fin ℓ × Y, i < p.1 ∧ p.2 = Yvec p.1 → fA p = Xvec p.1 then
              (c0 * (∏ k, (D0.map Prod.fst) (xPref k)) * (∏ k, (D0.map Prod.snd) (ySuff k)) *
                ∏ p : Fin ℓ × Y, condXGivenY D0 p.2 (fA p)) * pB
            else 0 := fun xPref ySuff fA ↦ by
          calc _ = ∑ fB : Fin ℓ × X → Y,
                if ((∀ k < i, xPref k = Xvec k) ∧ (∀ k : Fin ℓ, i < k → ySuff k = Yvec k) ∧
                    ∀ p : Fin ℓ × Y, i < p.1 ∧ p.2 = Yvec p.1 → fA p = Xvec p.1) ∧
                    ∀ p : Fin ℓ × X, p.1 < i ∧ p.2 = Xvec p.1 → fB p = Yvec p.1 then
                  (c0 * (∏ k, (D0.map Prod.fst) (xPref k)) * (∏ k, (D0.map Prod.snd) (ySuff k)) *
                    ∏ p : Fin ℓ × Y, condXGivenY D0 p.2 (fA p)) *
                    ∏ p : Fin ℓ × X, condYGivenX D0 p.2 (fB p)
                else 0 := Finset.sum_congr rfl fun _ _ ↦ by simp only [and_assoc]
            _ = _ := sum_pmfPiFun_ite_mul _ _ (fun p : Fin ℓ × X ↦ condYGivenX D0 p.2)
              (fun p : Fin ℓ × X ↦ p.1 < i ∧ p.2 = Xvec p.1) (fun p ↦ Yvec p.1)
        have hswapA : ∀ (xPref : Fin ℓ → X) (ySuff : Fin ℓ → Y),
            (∑ fA : Fin ℓ × Y → X,
              if (∀ k < i, xPref k = Xvec k) ∧ (∀ k : Fin ℓ, i < k → ySuff k = Yvec k) ∧
                  ∀ p : Fin ℓ × Y, i < p.1 ∧ p.2 = Yvec p.1 → fA p = Xvec p.1 then
                (c0 * (∏ k, (D0.map Prod.fst) (xPref k)) * (∏ k, (D0.map Prod.snd) (ySuff k)) *
                  ∏ p : Fin ℓ × Y, condXGivenY D0 p.2 (fA p)) * pB
              else 0) =
            if (∀ k < i, xPref k = Xvec k) ∧ ∀ k : Fin ℓ, i < k → ySuff k = Yvec k then
              (c0 * (∏ k, (D0.map Prod.fst) (xPref k)) * (∏ k, (D0.map Prod.snd) (ySuff k)) *
                pB) * pA
            else 0 := fun xPref ySuff ↦ by
          calc _ = ∑ fA : Fin ℓ × Y → X,
                if ((∀ k < i, xPref k = Xvec k) ∧ ∀ k : Fin ℓ, i < k → ySuff k = Yvec k) ∧
                    ∀ p : Fin ℓ × Y, i < p.1 ∧ p.2 = Yvec p.1 → fA p = Xvec p.1 then
                  (c0 * (∏ k, (D0.map Prod.fst) (xPref k)) * (∏ k, (D0.map Prod.snd) (ySuff k)) *
                    pB) * ∏ p : Fin ℓ × Y, condXGivenY D0 p.2 (fA p)
                else 0 := Finset.sum_congr rfl fun _ _ ↦ by
                  simp only [and_assoc]; split_ifs <;> [ring; rfl]
            _ = _ := sum_pmfPiFun_ite_mul _ _ (fun p : Fin ℓ × Y ↦ condXGivenY D0 p.2)
              (fun p : Fin ℓ × Y ↦ i < p.1 ∧ p.2 = Yvec p.1) (fun p ↦ Xvec p.1)
        have hswapY : ∀ xPref : Fin ℓ → X,
            (∑ ySuff : Fin ℓ → Y,
              if (∀ k < i, xPref k = Xvec k) ∧ ∀ k : Fin ℓ, i < k → ySuff k = Yvec k then
                (c0 * (∏ k, (D0.map Prod.fst) (xPref k)) * (∏ k, (D0.map Prod.snd) (ySuff k)) *
                  pB) * pA
              else 0) =
            if ∀ k < i, xPref k = Xvec k then
              (c0 * (∏ k, (D0.map Prod.fst) (xPref k)) * pB * pA) * pS
            else 0 := fun xPref ↦ by
          calc _ = ∑ ySuff : Fin ℓ → Y,
                if (∀ k < i, xPref k = Xvec k) ∧ ∀ k : Fin ℓ, i < k → ySuff k = Yvec k then
                  (c0 * (∏ k, (D0.map Prod.fst) (xPref k)) * pB * pA) *
                    ∏ k : Fin ℓ, (D0.map Prod.snd) (ySuff k)
                else 0 := Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> [ring; rfl]
            _ = _ := sum_pmfPiFun_ite_mul _ _ (fun _ : Fin ℓ ↦ D0.map Prod.snd)
              (fun k : Fin ℓ ↦ i < k) Yvec
        have hmul_xPref : (∑ xPref : Fin ℓ → X,
            if ∀ k < i, xPref k = Xvec k then
              (c0 * (∏ k, (D0.map Prod.fst) (xPref k)) * pB * pA) * pS
            else 0) =
            (c0 * pB * pA * pS) * ∏ k : Fin ℓ, if k < i then (D0.map Prod.fst) (Xvec k) else 1 := by
          calc _ = ∑ xPref : Fin ℓ → X,
                if True ∧ ∀ k < i, xPref k = Xvec k then
                  (c0 * pB * pA * pS) * ∏ k : Fin ℓ, (D0.map Prod.fst) (xPref k)
                else 0 := Finset.sum_congr rfl fun _ _ ↦ by
                  simp only [true_and]; split_ifs <;> [ring; rfl]
            _ = _ := by
                  rw [sum_pmfPiFun_ite_mul _ True (fun _ : Fin ℓ ↦ D0.map Prod.fst)
                    (fun k : Fin ℓ ↦ k < i) Xvec]; simp only [↓reduceIte]
        change (∑ xPref : Fin ℓ → X, ∑ ySuff : Fin ℓ → Y, ∑ fA : Fin ℓ × Y → X,
          ∑ fB : Fin ℓ × X → Y, _) = _
        dsimp only [c0] at hswapB hswapA hswapY hmul_xPref ⊢
        simp_rw [hswapB, hswapA, hswapY]
        rw [hmul_xPref]
        have hprodA : pA = ∏ k : Fin ℓ, if i < k then condXGivenY D0 (Yvec k) (Xvec k) else 1 := by
          dsimp only [pA]; rw [Fintype.prod_prod_type]; refine Finset.prod_congr rfl fun k _ ↦ ?_
          by_cases hk : i < k
          · simp only [hk, true_and, ↓reduceIte, Finset.prod_ite_eq', Finset.mem_univ]
          · simp [hk]
        have hprodB : pB = ∏ k : Fin ℓ, if k < i then condYGivenX D0 (Xvec k) (Yvec k) else 1 := by
          dsimp only [pB]; rw [Fintype.prod_prod_type]; refine Finset.prod_congr rfl fun k _ ↦ ?_
          by_cases hk : k < i
          · simp only [hk, true_and, ↓reduceIte, Finset.prod_ite_eq', Finset.mem_univ]
          · simp [hk]
        have hD'prod : D' (Xvec i, Yvec i) =
            ∏ k : Fin ℓ, if k = i then D' (Xvec k, Yvec k) else 1 := by
          rw [Finset.prod_ite_eq']; simp
        dsimp only [c0, pS] at hprodA hprodB ⊢
        rw [hprodA, hprodB, hD'prod]
        have hcomb : (∏ k : Fin ℓ, if k = i then D' (Xvec k, Yvec k) else 1) *
            (∏ k : Fin ℓ, if k < i then condYGivenX D0 (Xvec k) (Yvec k) else 1) *
            (∏ k : Fin ℓ, if i < k then condXGivenY D0 (Yvec k) (Xvec k) else 1) *
            (∏ k : Fin ℓ, if i < k then (D0.map Prod.snd) (Yvec k) else 1) *
            (∏ k : Fin ℓ, if k < i then (D0.map Prod.fst) (Xvec k) else 1) =
            ∏ k : Fin ℓ, (if k = i then D' else D0) (Xvec k, Yvec k) := by
          simp_rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun k _ ↦ ?_
          rcases lt_trichotomy k i with hlt | rfl | hgt
          · have h1 : k ≠ i := ne_of_lt hlt; have h2 : ¬ i < k := not_lt_of_gt hlt
            simp only [h1, h2, hlt, ↓reduceIte, mul_one, one_mul]; rw [mul_comm, mul_condYGivenX]
          · simp
          · have h1 : k ≠ i := ne_of_gt hgt; have h2 : ¬ k < i := not_lt_of_gt hgt
            simp only [h1, h2, hgt, ↓reduceIte, mul_one, one_mul]; rw [mul_comm, mul_condXGivenY]
        rw [← hcomb]; ring

private noncomputable def l9EPub (ℓ : ℕ) (X Y : Type*) [Fintype X] [Fintype Y] (nPub : ℕ) :
    L9Pub ℓ X Y nPub ≃ Fin (Fintype.card (L9Pub ℓ X Y nPub)) :=
  Fintype.equivFin (L9Pub ℓ X Y nPub)

private noncomputable def l9EA (ℓ : ℕ) (X Y : Type*) [Fintype X] [Fintype Y]
    [DecidableEq Y] (nAlice : ℕ) :
    L9Alice ℓ X Y nAlice ≃ Fin (Fintype.card (L9Alice ℓ X Y nAlice)) :=
  Fintype.equivFin (L9Alice ℓ X Y nAlice)

private noncomputable def l9EB (ℓ : ℕ) (X Y : Type*) [Fintype X] [Fintype Y]
    [DecidableEq X] (nBob : ℕ) :
    L9Bob ℓ X Y nBob ≃ Fin (Fintype.card (L9Bob ℓ X Y nBob)) :=
  Fintype.equivFin (L9Bob ℓ X Y nBob)

private def l9Protocol {ℓ : ℕ} (hℓ : 0 < ℓ) {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (P : RandCommProtocol (Fin ℓ → X) (Fin ℓ → Y) (Fin ℓ)) (D0 : PMF (X × Y)) :
    RandCommProtocol X Y Bool :=
  let _ : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  let _ : Nonempty (L9Pub ℓ X Y P.nPub) :=
    ⟨(⟨0, hℓ⟩, fun _ ↦ Classical.arbitrary X, fun _ ↦ Classical.arbitrary Y, ⟨0, P.nPub_pos⟩)⟩
  let _ : Nonempty (L9Alice ℓ X Y P.nAlice) := ⟨(⟨0, P.nAlice_pos⟩, fun _ ↦ Classical.arbitrary X)⟩
  let _ : Nonempty (L9Bob ℓ X Y P.nBob) := ⟨(⟨0, P.nBob_pos⟩, fun _ ↦ Classical.arbitrary Y)⟩
  let ePub := l9EPub ℓ X Y P.nPub
  let eA := l9EA ℓ X Y P.nAlice
  let eB := l9EB ℓ X Y P.nBob
  let pubPMF : PMF (L9Pub ℓ X Y P.nPub) :=
    pmfProd (pmfUnifFin ℓ hℓ)
      (pmfProd (pmfPiFun fun _ : Fin ℓ ↦ D0.map Prod.fst)
        (pmfProd (pmfPiFun fun _ : Fin ℓ ↦ D0.map Prod.snd) P.pubDist))
  let alicePMF : PMF (L9Alice ℓ X Y P.nAlice) :=
    pmfProd P.aliceDist (pmfPiFun fun p : Fin ℓ × Y ↦ condXGivenY D0 p.2)
  let bobPMF : PMF (L9Bob ℓ X Y P.nBob) :=
    pmfProd P.bobDist (pmfPiFun fun p : Fin ℓ × X ↦ condYGivenX D0 p.2)
  { nPub := Fintype.card (L9Pub ℓ X Y P.nPub)
    nPub_pos := Fintype.card_pos
    pubDist := pubPMF.map ePub
    nAlice := Fintype.card (L9Alice ℓ X Y P.nAlice)
    nAlice_pos := Fintype.card_pos
    aliceDist := alicePMF.map eA
    nBob := Fintype.card (L9Bob ℓ X Y P.nBob)
    nBob_pos := Fintype.card_pos
    bobDist := bobPMF.map eB
    tree := fun r' ↦
      let p := ePub.symm r'
      ((P.tree p.2.2.2).restrict
        (fun xr ↦ (l9EmbX p.1 p.2.1 p.2.2.1 xr.1 (eA.symm xr.2).2, (eA.symm xr.2).1))
        (fun yr ↦ (l9EmbY p.1 p.2.1 p.2.2.1 yr.1 (eB.symm yr.2).2, (eB.symm yr.2).1))).mapLeaves
        (fun z ↦ decide (z = p.1)) }

private lemma l9Protocol_pubDist_apply {ℓ : ℕ} (hℓ : 0 < ℓ) {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (P : RandCommProtocol (Fin ℓ → X) (Fin ℓ → Y) (Fin ℓ)) (D0 : PMF (X × Y))
    (r' : Fin (Fintype.card (L9Pub ℓ X Y P.nPub))) :
    (l9Protocol hℓ P D0).pubDist r' =
      (pmfUnifFin ℓ hℓ) ((l9EPub ℓ X Y P.nPub).symm r').1 *
        ((pmfPiFun fun _ : Fin ℓ ↦ D0.map Prod.fst) ((l9EPub ℓ X Y P.nPub).symm r').2.1 *
          ((pmfPiFun fun _ : Fin ℓ ↦ D0.map Prod.snd) ((l9EPub ℓ X Y P.nPub).symm r').2.2.1 *
            P.pubDist ((l9EPub ℓ X Y P.nPub).symm r').2.2.2)) := by
  let _ : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  let _ : Nonempty (L9Pub ℓ X Y P.nPub) :=
    ⟨(⟨0, hℓ⟩, fun _ ↦ Classical.arbitrary X, fun _ ↦ Classical.arbitrary Y, ⟨0, P.nPub_pos⟩)⟩
  let pubPMF : PMF (L9Pub ℓ X Y P.nPub) :=
    pmfProd (pmfUnifFin ℓ hℓ)
      (pmfProd (pmfPiFun fun _ : Fin ℓ ↦ D0.map Prod.fst)
        (pmfProd (pmfPiFun fun _ : Fin ℓ ↦ D0.map Prod.snd) P.pubDist))
  have h1 : (l9Protocol hℓ P D0).pubDist r' = (pubPMF.map (l9EPub ℓ X Y P.nPub)) r' := rfl
  rw [h1, pmf_map_equiv_apply]
  dsimp only [pubPMF]
  rw [pmfProd_apply, pmfProd_apply, pmfProd_apply]

private lemma l9Protocol_aliceDist_apply {ℓ : ℕ} (hℓ : 0 < ℓ) {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (P : RandCommProtocol (Fin ℓ → X) (Fin ℓ → Y) (Fin ℓ)) (D0 : PMF (X × Y))
    (rA' : Fin (Fintype.card (L9Alice ℓ X Y P.nAlice))) :
    (l9Protocol hℓ P D0).aliceDist rA' =
      P.aliceDist ((l9EA ℓ X Y P.nAlice).symm rA').1 *
        (pmfPiFun fun p : Fin ℓ × Y ↦ condXGivenY D0 p.2) ((l9EA ℓ X Y P.nAlice).symm rA').2 := by
  let alicePMF : PMF (L9Alice ℓ X Y P.nAlice) :=
    pmfProd P.aliceDist (pmfPiFun fun p : Fin ℓ × Y ↦ condXGivenY D0 p.2)
  have h1 : (l9Protocol hℓ P D0).aliceDist rA' = (alicePMF.map (l9EA ℓ X Y P.nAlice)) rA' := rfl
  rw [h1, pmf_map_equiv_apply]
  dsimp only [alicePMF]
  rw [pmfProd_apply]

private lemma l9Protocol_bobDist_apply {ℓ : ℕ} (hℓ : 0 < ℓ) {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (P : RandCommProtocol (Fin ℓ → X) (Fin ℓ → Y) (Fin ℓ)) (D0 : PMF (X × Y))
    (rB' : Fin (Fintype.card (L9Bob ℓ X Y P.nBob))) :
    (l9Protocol hℓ P D0).bobDist rB' =
      P.bobDist ((l9EB ℓ X Y P.nBob).symm rB').1 *
        (pmfPiFun fun p : Fin ℓ × X ↦ condYGivenX D0 p.2) ((l9EB ℓ X Y P.nBob).symm rB').2 := by
  let bobPMF : PMF (L9Bob ℓ X Y P.nBob) :=
    pmfProd P.bobDist (pmfPiFun fun p : Fin ℓ × X ↦ condYGivenX D0 p.2)
  have h1 : (l9Protocol hℓ P D0).bobDist rB' = (bobPMF.map (l9EB ℓ X Y P.nBob)) rB' := rfl
  rw [h1, pmf_map_equiv_apply]
  dsimp only [bobPMF]
  rw [pmfProd_apply]

private def l9Phi {ℓ : ℕ} (hℓ : 0 < ℓ) {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (P : RandCommProtocol (Fin ℓ → X) (Fin ℓ → Y) (Fin ℓ)) (D0 : PMF (X × Y)) :
    Fin ℓ × L9Slice X Y P ≃
      (X × Y) × Fin (l9Protocol hℓ P D0).nPub × Fin (l9Protocol hℓ P D0).nAlice ×
        Fin (l9Protocol hℓ P D0).nBob where
  toFun p := (p.2.2.1, (l9EPub ℓ X Y P.nPub (p.1, p.2.1),
    l9EA ℓ X Y P.nAlice p.2.2.2.1, l9EB ℓ X Y P.nBob p.2.2.2.2))
  invFun ω :=
    let q := (l9EPub ℓ X Y P.nPub).symm ω.2.1
    (q.1, (q.2, (ω.1, (l9EA ℓ X Y P.nAlice).symm ω.2.2.1, (l9EB ℓ X Y P.nBob).symm ω.2.2.2)))
  left_inv := fun ⟨_, ⟨_, ⟨_, _, _⟩⟩⟩ ↦ by simp
  right_inv := fun ⟨xy, r', rA', rB'⟩ ↦ by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact (l9EPub ℓ X Y P.nPub).apply_symm_apply r'
    · exact (l9EA ℓ X Y P.nAlice).apply_symm_apply rA'
    · exact (l9EB ℓ X Y P.nBob).apply_symm_apply rB'

private lemma l9Protocol_phi_reachLabel {ℓ : ℕ} (hℓ : 0 < ℓ) {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (P : RandCommProtocol (Fin ℓ → X) (Fin ℓ → Y) (Fin ℓ)) (D0 : PMF (X × Y))
    (i : Fin ℓ) (s : L9Slice X Y P) :
    ((l9Protocol hℓ P D0).tree (l9Phi hℓ P D0 (i, s)).2.1).reachLabel
      ((l9Phi hℓ P D0 (i, s)).1.1, (l9Phi hℓ P D0 (i, s)).2.2.1)
      ((l9Phi hℓ P D0 (i, s)).1.2, (l9Phi hℓ P D0 (i, s)).2.2.2) =
    decide ((P.tree (l9SliceToJoint P i s).2.1).reachLabel
      ((l9SliceToJoint P i s).1.1, (l9SliceToJoint P i s).2.2.1)
      ((l9SliceToJoint P i s).1.2, (l9SliceToJoint P i s).2.2.2) = i) := by
  dsimp only [l9Phi, l9Protocol, l9SliceToJoint]
  rw [CommTree.reachLabel_mapLeaves, CommTree.reachLabel_restrict]
  have he1 : (l9EPub ℓ X Y P.nPub).symm (l9EPub ℓ X Y P.nPub (i, s.1)) = (i, s.1) :=
    Equiv.symm_apply_apply _ _
  have he2 : (l9EA ℓ X Y P.nAlice).symm (l9EA ℓ X Y P.nAlice s.2.2.1) = s.2.2.1 :=
    Equiv.symm_apply_apply _ _
  have he3 : (l9EB ℓ X Y P.nBob).symm (l9EB ℓ X Y P.nBob s.2.2.2) = s.2.2.2 :=
    Equiv.symm_apply_apply _ _
  let F : L9Pub ℓ X Y P.nPub → L9Alice ℓ X Y P.nAlice → L9Bob ℓ X Y P.nBob → Bool :=
    fun p a b ↦ decide ((P.tree p.2.2.2).reachLabel
      (l9EmbX p.1 p.2.1 p.2.2.1 s.2.1.1 a.2, a.1)
      (l9EmbY p.1 p.2.1 p.2.2.1 s.2.1.2 b.2, b.1) = p.1)
  change F ((l9EPub ℓ X Y P.nPub).symm (l9EPub ℓ X Y P.nPub (i, s.1)))
      ((l9EA ℓ X Y P.nAlice).symm (l9EA ℓ X Y P.nAlice s.2.2.1))
      ((l9EB ℓ X Y P.nBob).symm (l9EB ℓ X Y P.nBob s.2.2.2)) = F (i, s.1) s.2.2.1 s.2.2.2
  rw [he1, he2, he3]

private lemma l9Protocol_jointPMF_eq {ℓ : ℕ} (hℓ : 0 < ℓ) {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (P : RandCommProtocol (Fin ℓ → X) (Fin ℓ → Y) (Fin ℓ)) (D0 D' : PMF (X × Y)) :
    ((pmfUnifFin ℓ hℓ).bind fun i ↦ (l9SlicePMF P D0 D').map fun s ↦ (i, s)).map
        (l9Phi hℓ P D0) = (l9Protocol hℓ P D0).jointPMF D' := by
  let P' := l9Protocol hℓ P D0
  ext ⟨xy, r', rA', rB'⟩
  rw [pmf_map_equiv_apply, bind_map_pair_apply, P'.jointPMF_apply]
  dsimp only [l9Phi, Equiv.coe_fn_symm_mk]
  have hr' : P'.pubDist r' =
      (pmfUnifFin ℓ hℓ) ((l9EPub ℓ X Y P.nPub).symm r').1 *
        ((pmfPiFun fun _ : Fin ℓ ↦ D0.map Prod.fst) ((l9EPub ℓ X Y P.nPub).symm r').2.1 *
          ((pmfPiFun fun _ : Fin ℓ ↦ D0.map Prod.snd) ((l9EPub ℓ X Y P.nPub).symm r').2.2.1 *
            P.pubDist ((l9EPub ℓ X Y P.nPub).symm r').2.2.2)) :=
    l9Protocol_pubDist_apply hℓ P D0 r'
  have hrA' : P'.aliceDist rA' =
      P.aliceDist ((l9EA ℓ X Y P.nAlice).symm rA').1 *
        (pmfPiFun fun p : Fin ℓ × Y ↦ condXGivenY D0 p.2) ((l9EA ℓ X Y P.nAlice).symm rA').2 :=
    l9Protocol_aliceDist_apply hℓ P D0 rA'
  have hrB' : P'.bobDist rB' =
      P.bobDist ((l9EB ℓ X Y P.nBob).symm rB').1 *
        (pmfPiFun fun p : Fin ℓ × X ↦ condYGivenX D0 p.2) ((l9EB ℓ X Y P.nBob).symm rB').2 :=
    l9Protocol_bobDist_apply hℓ P D0 rB'
  rw [hr', hrA', hrB']
  dsimp only [l9SlicePMF]
  rw [pmfProd_apply, pmfProd_apply, pmfProd_apply, pmfProd_apply, pmfProd_apply, pmfProd_apply,
    pmfProd_apply]
  ring

private lemma l9Protocol_prob_true {ℓ : ℕ} (hℓ : 0 < ℓ) {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (P : RandCommProtocol (Fin ℓ → X) (Fin ℓ → Y) (Fin ℓ)) (D0 D' : PMF (X × Y)) :
    (∑ xy : X × Y, (D' xy).toReal * (l9Protocol hℓ P D0).outputProb xy.1 xy.2 true) =
      ∑ i : Fin ℓ, (ℓ : ℝ)⁻¹ * ∑ Xvec : Fin ℓ → X, ∑ Yvec : Fin ℓ → Y,
        (∏ k : Fin ℓ, ((if k = i then D' else D0) (Xvec k, Yvec k)).toReal) *
          P.outputProb Xvec Yvec i := by
  let P' := l9Protocol hℓ P D0
  let φ := l9Phi hℓ P D0
  let M : PMF (Fin ℓ × L9Slice X Y P) :=
    (pmfUnifFin ℓ hℓ).bind fun i ↦ (l9SlicePMF P D0 D').map fun s ↦ (i, s)
  have hM : M.map φ = P'.jointPMF D' := l9Protocol_jointPMF_eq hℓ P D0 D'
  let outFn : ((X × Y) × Fin P'.nPub × Fin P'.nAlice × Fin P'.nBob) → Bool :=
    fun ω ↦ (P'.tree ω.2.1).reachLabel (ω.1.1, ω.2.2.1) (ω.1.2, ω.2.2.2)
  have hLHS : (∑ xy : X × Y, (D' xy).toReal * P'.outputProb xy.1 xy.2 true) =
      (((P'.jointPMF D').map outFn) true).toReal := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun ω _ ↦ by
      by_cases h : true = outFn ω
      · simp [h, PMF.apply_ne_top]
      · simp [h]), Fintype.sum_prod_type (f := fun ω : (X × Y) × _ ↦ _)]
    refine Finset.sum_congr rfl fun xy _ ↦ ?_
    rw [P'.outputProb_eq_sum, Finset.mul_sum,
      Fintype.sum_prod_type (f := fun p : Fin P'.nPub × Fin P'.nAlice × Fin P'.nBob ↦ _)]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    rw [Finset.mul_sum, Fintype.sum_prod_type (f := fun p : Fin P'.nAlice × Fin P'.nBob ↦ _)]
    refine Finset.sum_congr rfl fun rA' _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun rB' _ ↦ ?_
    by_cases h : (P'.tree r').reachLabel (xy.1, rA') (xy.2, rB') = true
    · simp only [outFn, h, ↓reduceIte, P'.jointPMF_apply, ENNReal.toReal_mul, mul_assoc]
    · have h' : true ≠ outFn (xy, r', rA', rB') := fun heq ↦ h heq.symm
      simp [h, h']
  have hRHS_i : ∀ i : Fin ℓ,
      (∑ Xvec : Fin ℓ → X, ∑ Yvec : Fin ℓ → Y,
        (∏ k : Fin ℓ, ((if k = i then D' else D0) (Xvec k, Yvec k)).toReal) *
          P.outputProb Xvec Yvec i) =
      ∑ s : L9Slice X Y P, (l9SlicePMF P D0 D' s).toReal *
        if outFn (φ (i, s)) = true then 1 else 0 := fun i ↦ by
    let Dprod := (pmfPi fun k : Fin ℓ ↦ if k = i then D' else D0).map
      fun f ↦ (fun k ↦ (f k).1, fun k ↦ (f k).2)
    have hDprod_toReal : ∀ Xvec Yvec,
        (Dprod (Xvec, Yvec)).toReal =
          ∏ k : Fin ℓ, ((if k = i then D' else D0) (Xvec k, Yvec k)).toReal := fun Xvec Yvec ↦ by
      have hD : Dprod (Xvec, Yvec) =
          ∏ k : Fin ℓ, (if k = i then D' else D0) (Xvec k, Yvec k) := by
        dsimp only [Dprod]; rw [PMF.map_apply, tsum_eq_single (fun k ↦ (Xvec k, Yvec k))]
        · simp [pmfPi_apply]
        · intro f hf
          have hne : (Xvec, Yvec) ≠ (fun k ↦ (f k).1, fun k ↦ (f k).2) := fun h ↦ hf <| by
            ext k; exacts [(congrFun (congrArg Prod.fst h) k).symm,
              (congrFun (congrArg Prod.snd h) k).symm]
          simp [hne]
      rw [hD, ENNReal.toReal_prod]
    have hout_eq : ∀ s : L9Slice X Y P,
        (outFn (φ (i, s)) = true) ↔
          ((P.tree (l9SliceToJoint P i s).2.1).reachLabel
            ((l9SliceToJoint P i s).1.1, (l9SliceToJoint P i s).2.2.1)
            ((l9SliceToJoint P i s).1.2, (l9SliceToJoint P i s).2.2.2) = i) := fun s ↦ by
      change (P'.tree (φ (i, s)).2.1).reachLabel ((φ (i, s)).1.1, (φ (i, s)).2.2.1)
        ((φ (i, s)).1.2, (φ (i, s)).2.2.2) = true ↔ _
      rw [l9Protocol_phi_reachLabel, decide_eq_true_eq]
    have h1 : (((P.jointPMF Dprod).map fun ω ↦
        (P.tree ω.2.1).reachLabel (ω.1.1, ω.2.2.1) (ω.1.2, ω.2.2.2)) i).toReal =
        ∑ Xvec : Fin ℓ → X, ∑ Yvec : Fin ℓ → Y,
          (∏ k : Fin ℓ, ((if k = i then D' else D0) (Xvec k, Yvec k)).toReal) *
            P.outputProb Xvec Yvec i := by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun ω _ ↦ by
        split_ifs; · exact PMF.apply_ne_top _ ω
        · exact ENNReal.zero_ne_top), Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun Xvec _ ↦ Finset.sum_congr rfl fun Yvec _ ↦ ?_
      rw [← hDprod_toReal Xvec Yvec, P.outputProb_eq_sum, Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun rPub _ ↦ ?_; rw [Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun rA _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun rB _ ↦ ?_
      by_cases h : (P.tree rPub).reachLabel (Xvec, rA) (Yvec, rB) = i
      · simp [h, P.jointPMF_apply, ENNReal.toReal_mul, mul_assoc]
      · have h' : i ≠ (P.tree rPub).reachLabel (Xvec, rA) (Yvec, rB) := fun heq ↦ h heq.symm
        simp [h, h']
    have h2 : (((P.jointPMF Dprod).map fun ω ↦
        (P.tree ω.2.1).reachLabel (ω.1.1, ω.2.2.1) (ω.1.2, ω.2.2.2)) i).toReal =
        ∑ s : L9Slice X Y P, (l9SlicePMF P D0 D' s).toReal *
          if outFn (φ (i, s)) = true then 1 else 0 := by
      rw [← l9SliceToJoint_map_eq P D0 D' i, PMF.map_comp, PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun s _ ↦ by
          split_ifs; · exact PMF.apply_ne_top _ s
          · exact ENNReal.zero_ne_top)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases h : outFn (φ (i, s)) = true
      · simp [h, (hout_eq s).mp h]
      · have h' : i ≠ (P.tree (l9SliceToJoint P i s).2.1).reachLabel
            ((l9SliceToJoint P i s).1.1, (l9SliceToJoint P i s).2.2.1)
            ((l9SliceToJoint P i s).1.2, (l9SliceToJoint P i s).2.2.2) :=
          fun heq ↦ h ((hout_eq s).mpr heq.symm)
        simp [h, h']
    rw [← h1, h2]
  rw [hLHS, ← hM, PMF.map_comp, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun p _ ↦ by
    split_ifs; · exact PMF.apply_ne_top _ p
    · exact ENNReal.zero_ne_top), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hRHS_i i, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hM_apply : M (i, s) = (ℓ : ℝ≥0∞)⁻¹ * l9SlicePMF P D0 D' s := by
    dsimp only [M]; rw [bind_map_pair_apply, pmfUnifFin_apply]
  by_cases h : outFn (φ (i, s)) = true
  · simp [h, hM_apply, ENNReal.toReal_mul]
  · simp [h]

private lemma l9Protocol_isDistCorrect {ℓ : ℕ} (hℓ : 0 < ℓ) {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y] (F : PartialCommFun X Y Bool)
    (D0 D1 : PMF (X × Y)) (hD0 : ∀ xy, D0 xy ≠ 0 → xy ∈ F.dom ∧ F.eval xy = false)
    (hD1 : ∀ xy, D1 xy ≠ 0 → xy ∈ F.dom ∧ F.eval xy = true)
    (P : RandCommProtocol (Fin ℓ → X) (Fin ℓ → Y) (Fin ℓ)) {ε : ℝ}
    (hP : P.IsCorrect (1 / (ℓ : ℝ) + ε) (composeFun (whichFn ℓ hℓ) F)) :
    (l9Protocol hℓ P D0).IsDistCorrect (1 / 2 + ε / 2) (pmfMixHalf D0 D1) F := by
  let P' := l9Protocol hℓ P D0
  have hprob0 := l9Protocol_prob_true hℓ P D0 D0
  have hprob1 := l9Protocol_prob_true hℓ P D0 D1
  have hsum_one : ∀ (D_fn : Fin ℓ → PMF (X × Y)),
      ∑ Xvec : Fin ℓ → X, ∑ Yvec : Fin ℓ → Y,
        (∏ k : Fin ℓ, (D_fn k (Xvec k, Yvec k)).toReal) = 1 := fun D_fn ↦ by
    let Dprod := (pmfPi D_fn).map fun f ↦ (fun k ↦ (f k).1, fun k ↦ (f k).2)
    have h1 := sum_pmf_toReal Dprod; rw [Fintype.sum_prod_type] at h1
    have hpt : ∀ Xvec Yvec, (Dprod (Xvec, Yvec)).toReal =
        ∏ k : Fin ℓ, (D_fn k (Xvec k, Yvec k)).toReal := fun Xvec Yvec ↦ by
      have hD : Dprod (Xvec, Yvec) = ∏ k : Fin ℓ, D_fn k (Xvec k, Yvec k) := by
        dsimp only [Dprod]; rw [PMF.map_apply, tsum_eq_single (fun k ↦ (Xvec k, Yvec k))]
        · simp [pmfPi_apply]
        · intro f hf
          have hne : (Xvec, Yvec) ≠ (fun k ↦ (f k).1, fun k ↦ (f k).2) := fun h ↦ hf <| by
            ext k; exacts [(congrFun (congrArg Prod.fst h) k).symm,
              (congrFun (congrArg Prod.snd h) k).symm]
          simp [hne]
      rw [hD, ENNReal.toReal_prod]
    simp_rw [hpt] at h1; exact h1
  have hD0_false : ∑ xy : X × Y, (D0 xy).toReal * P'.outputProb xy.1 xy.2 false =
      1 - 1 / (ℓ : ℝ) := by
    have hfalse : ∀ xy : X × Y, P'.outputProb xy.1 xy.2 false =
        1 - P'.outputProb xy.1 xy.2 true := fun xy ↦ by
      rw [P'.outputProb_false_eq_one_sub, P'.acceptProb_eq]
    simp_rw [hfalse, mul_sub, mul_one, Finset.sum_sub_distrib, sum_pmf_toReal]
    have hD0_true : ∑ xy : X × Y, (D0 xy).toReal * P'.outputProb xy.1 xy.2 true = 1 / (ℓ : ℝ) := by
      rw [hprob0]; simp only [ite_self]
      calc ∑ i : Fin ℓ, (ℓ : ℝ)⁻¹ * ∑ Xvec : Fin ℓ → X, ∑ Yvec : Fin ℓ → Y,
            (∏ k : Fin ℓ, (D0 (Xvec k, Yvec k)).toReal) * P.outputProb Xvec Yvec i
          = (ℓ : ℝ)⁻¹ * ∑ Xvec : Fin ℓ → X, ∑ Yvec : Fin ℓ → Y,
              (∏ k : Fin ℓ, (D0 (Xvec k, Yvec k)).toReal) * ∑ i : Fin ℓ,
                P.outputProb Xvec Yvec i := by
            rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun Xvec _ ↦ ?_; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun Yvec _ ↦ ?_; rw [← Finset.mul_sum]
        _ = (ℓ : ℝ)⁻¹ * ∑ Xvec : Fin ℓ → X, ∑ Yvec : Fin ℓ → Y,
              ∏ k : Fin ℓ, (D0 (Xvec k, Yvec k)).toReal :=
            congrArg ((ℓ : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun Xvec _ ↦
              Finset.sum_congr rfl fun Yvec _ ↦ by rw [P.sum_outputProb Xvec Yvec, mul_one])
        _ = (ℓ : ℝ)⁻¹ * 1 := congrArg ((ℓ : ℝ)⁻¹ * ·) (hsum_one fun _ ↦ D0)
        _ = 1 / (ℓ : ℝ) := by rw [mul_one, one_div]
    linarith
  have hD1_true : 1 / (ℓ : ℝ) + ε ≤
      ∑ xy : X × Y, (D1 xy).toReal * P'.outputProb xy.1 xy.2 true := by
    rw [hprob1]
    let G := composeFun (whichFn ℓ hℓ) F
    have hterm : ∀ i : Fin ℓ, (ℓ : ℝ)⁻¹ * (1 / (ℓ : ℝ) + ε) ≤
        (ℓ : ℝ)⁻¹ * ∑ Xvec : Fin ℓ → X, ∑ Yvec : Fin ℓ → Y,
          (∏ k : Fin ℓ, ((if k = i then D1 else D0) (Xvec k, Yvec k)).toReal) *
            P.outputProb Xvec Yvec i := fun i ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc 1 / (ℓ : ℝ) + ε
          = (∑ Xvec : Fin ℓ → X, ∑ Yvec : Fin ℓ → Y,
              ∏ k : Fin ℓ, ((if k = i then D1 else D0) (Xvec k, Yvec k)).toReal) *
              (1 / (ℓ : ℝ) + ε) := by rw [hsum_one _, one_mul]
        _ = ∑ Xvec : Fin ℓ → X, ∑ Yvec : Fin ℓ → Y,
              (∏ k : Fin ℓ, ((if k = i then D1 else D0) (Xvec k, Yvec k)).toReal) *
                (1 / (ℓ : ℝ) + ε) := by simp_rw [Finset.sum_mul]
        _ ≤ ∑ Xvec : Fin ℓ → X, ∑ Yvec : Fin ℓ → Y,
              (∏ k : Fin ℓ, ((if k = i then D1 else D0) (Xvec k, Yvec k)).toReal) *
                P.outputProb Xvec Yvec i := by
            refine Finset.sum_le_sum fun Xvec _ ↦ Finset.sum_le_sum fun Yvec _ ↦ ?_
            by_cases hzero :
                ∏ k : Fin ℓ, ((if k = i then D1 else D0) (Xvec k, Yvec k)).toReal = 0
            · simp [hzero]
            · refine mul_le_mul_of_nonneg_left ?_
                (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
              have hnz : ∀ k : Fin ℓ, (if k = i then D1 else D0) (Xvec k, Yvec k) ≠ 0 :=
                fun k hk ↦ hzero (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk]))
              have hdomG : (Xvec, Yvec) ∈ G.dom := ⟨fun k ↦ by
                by_cases hki : k = i
                · subst hki; exact (hD1 _ (by simpa using hnz k)).1
                · exact (hD0 _ (by simpa [hki] using hnz k)).1, by
                rw [mem_whichFn_dom_iff hℓ]
                refine ⟨i, (hD1 _ (by simpa using hnz i)).2, fun k hk ↦ ?_⟩
                by_contra hki; dsimp only at hk
                have hfalse := (hD0 _ (by simpa [hki] using hnz k)).2
                rw [hfalse] at hk; exact Bool.false_ne_true hk⟩
              have hevalG : G.eval (Xvec, Yvec) = i :=
                whichFn_eval_eq hℓ (hD1 _ (by simpa using hnz i)).2 fun k hk ↦ by
                  by_contra hki; dsimp only at hk
                  have hfalse := (hD0 _ (by simpa [hki] using hnz k)).2
                  rw [hfalse] at hk; exact Bool.false_ne_true hk
              simpa [hevalG] using (RandCommProtocol.isCorrect_iff P _ G).mp hP (Xvec, Yvec) hdomG
    calc 1 / (ℓ : ℝ) + ε
        = ∑ _ : Fin ℓ, (ℓ : ℝ)⁻¹ * (1 / (ℓ : ℝ) + ε) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hℓ.ne'), one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hterm i
  rw [RandCommProtocol.isDistCorrect_iff]
  have hmix : ∑ xy : X × Y, (pmfMixHalf D0 D1 xy).toReal * P'.outputProb xy.1 xy.2 (F.eval xy) =
      (1 / 2 : ℝ) * (∑ xy : X × Y, (D0 xy).toReal * P'.outputProb xy.1 xy.2 false) +
      (1 / 2 : ℝ) * (∑ xy : X × Y, (D1 xy).toReal * P'.outputProb xy.1 xy.2 true) := by
    simp only [pmfMixHalf_apply, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun xy _ ↦ ?_
      by_cases h0 : D0 xy = 0; · simp [h0]
      · rw [(hD0 xy h0).2]
    · congr 1; refine Finset.sum_congr rfl fun xy _ ↦ ?_
      by_cases h1 : D1 xy = 0; · simp [h1]
      · rw [(hD1 xy h1).2]
  linarith

private abbrev L9RedSlice {ℓ : ℕ} (X Y : Type*)
    (P : RandCommProtocol (Fin ℓ → X) (Fin ℓ → Y) (Fin ℓ)) (i : Fin ℓ) :=
  (({k : Fin ℓ // k < i} → X) × ({k : Fin ℓ // i < k} → Y) × Fin P.nPub) ×
    ((X × Y) × L9Alice ℓ X Y P.nAlice × L9Bob ℓ X Y P.nBob)

private abbrev L9Unused {ℓ : ℕ} (X Y : Type*) (i : Fin ℓ) :=
  ({k : Fin ℓ // ¬ k < i} → X) × ({k : Fin ℓ // ¬ i < k} → Y)

private def l9RedSlicePMF {ℓ : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (P : RandCommProtocol (Fin ℓ → X) (Fin ℓ → Y) (Fin ℓ)) (D0 : PMF (X × Y)) (i : Fin ℓ) :
    PMF (L9RedSlice X Y P i) :=
  pmfProd
    (pmfProd (pmfPiFun fun _ : {k : Fin ℓ // k < i} ↦ D0.map Prod.fst)
      (pmfProd (pmfPiFun fun _ : {k : Fin ℓ // i < k} ↦ D0.map Prod.snd) P.pubDist))
    (pmfProd D0
      (pmfProd (pmfProd P.aliceDist (pmfPiFun fun p : Fin ℓ × Y ↦ condXGivenY D0 p.2))
        (pmfProd P.bobDist (pmfPiFun fun p : Fin ℓ × X ↦ condYGivenX D0 p.2))))

private def l9UnusedPMF {ℓ : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    (D0 : PMF (X × Y)) (i : Fin ℓ) : PMF (L9Unused X Y i) :=
  pmfProd (pmfPiFun fun _ : {k : Fin ℓ // ¬ k < i} ↦ D0.map Prod.fst)
    (pmfPiFun fun _ : {k : Fin ℓ // ¬ i < k} ↦ D0.map Prod.snd)

private def l9SplitEquiv {ℓ : ℕ} {X Y : Type*}
    (P : RandCommProtocol (Fin ℓ → X) (Fin ℓ → Y) (Fin ℓ)) (i : Fin ℓ) :
    L9RedSlice X Y P i × L9Unused X Y i ≃ L9Slice X Y P where
  toFun p :=
    ((fun k ↦ if hk : k < i then p.1.1.1 ⟨k, hk⟩ else p.2.1 ⟨k, hk⟩,
      fun k ↦ if hk : i < k then p.1.1.2.1 ⟨k, hk⟩ else p.2.2 ⟨k, hk⟩, p.1.1.2.2), p.1.2)
  invFun s :=
    (((fun k ↦ s.1.1 k.1, fun k ↦ s.1.2.1 k.1, s.1.2.2), s.2),
     (fun k ↦ s.1.1 k.1, fun k ↦ s.1.2.1 k.1))
  left_inv p := by
    refine Prod.ext (Prod.ext (Prod.ext (funext fun k ↦ ?_) (Prod.ext (funext fun k ↦ ?_) rfl)) rfl)
      (Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)) <;> simp [k.2]
  right_inv s := by
    refine Prod.ext (Prod.ext (funext fun k ↦ ?_) (Prod.ext (funext fun k ↦ ?_) rfl)) rfl
    · by_cases hk : k < i <;> simp [hk]
    · by_cases hk : i < k <;> simp [hk]

private lemma l9SplitEquiv_map {ℓ : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (P : RandCommProtocol (Fin ℓ → X) (Fin ℓ → Y) (Fin ℓ)) (D0 : PMF (X × Y)) (i : Fin ℓ) :
    (pmfProd (l9RedSlicePMF P D0 i) (l9UnusedPMF D0 i)).map (l9SplitEquiv P i) =
      l9SlicePMF P D0 D0 := by
  ext ⟨⟨xPref, ySuff, rPub⟩, ⟨xy, rA, rB⟩⟩
  rw [pmf_map_equiv_apply]
  change (pmfProd (l9RedSlicePMF P D0 i) (l9UnusedPMF D0 i))
    ((l9SplitEquiv P i).symm ((xPref, ySuff, rPub), (xy, rA, rB))) = _
  simp only [l9SplitEquiv, Equiv.coe_fn_symm_mk, l9RedSlicePMF, l9UnusedPMF, l9SlicePMF,
    pmfProd_apply, pmfPiFun_apply]
  have hX : (∏ k : {k : Fin ℓ // k < i}, (D0.map Prod.fst) (xPref k.1)) *
      (∏ k : {k : Fin ℓ // ¬ k < i}, (D0.map Prod.fst) (xPref k.1)) =
      ∏ k : Fin ℓ, (D0.map Prod.fst) (xPref k) :=
    Fintype.prod_subtype_mul_prod_subtype (fun k : Fin ℓ ↦ k < i) fun k ↦ (D0.map Prod.fst)
      (xPref k)
  have hY : (∏ k : {k : Fin ℓ // i < k}, (D0.map Prod.snd) (ySuff k.1)) *
      (∏ k : {k : Fin ℓ // ¬ i < k}, (D0.map Prod.snd) (ySuff k.1)) =
      ∏ k : Fin ℓ, (D0.map Prod.snd) (ySuff k) :=
    Fintype.prod_subtype_mul_prod_subtype (fun k : Fin ℓ ↦ i < k) fun k ↦ (D0.map Prod.snd)
      (ySuff k)
  rw [← hX, ← hY]
  ring

private def l9RedSliceToJoint {ℓ : ℕ} {X Y : Type*}
    (P : RandCommProtocol (Fin ℓ → X) (Fin ℓ → Y) (Fin ℓ)) (i : Fin ℓ) :
    L9RedSlice X Y P i →
      ((Fin ℓ → X) × (Fin ℓ → Y)) × (Fin P.nPub × Fin P.nAlice × Fin P.nBob) :=
  fun r ↦
    ((fun k ↦ if hk : k < i then r.1.1 ⟨k, hk⟩
        else if hke : k = i then r.2.1.1
        else r.2.2.1.2 (k, r.1.2.1 ⟨k, lt_of_le_of_ne (not_lt.mp hk) (Ne.symm hke)⟩),
      fun k ↦ if hk : k < i then r.2.2.2.2 (k, r.1.1 ⟨k, hk⟩)
        else if hke : k = i then r.2.1.2
        else r.1.2.1 ⟨k, lt_of_le_of_ne (not_lt.mp hk) (Ne.symm hke)⟩),
     (r.1.2.2, r.2.2.1.1, r.2.2.2.1))

private lemma l9RedSliceToJoint_eq_comp {ℓ : ℕ} {X Y : Type*}
    (P : RandCommProtocol (Fin ℓ → X) (Fin ℓ → Y) (Fin ℓ)) (i : Fin ℓ)
    (r : L9RedSlice X Y P i) (u : L9Unused X Y i) :
    l9SliceToJoint P i (l9SplitEquiv P i (r, u)) = l9RedSliceToJoint P i r := by
  refine Prod.ext (Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)) rfl
  · dsimp only [l9SliceToJoint, l9SplitEquiv, l9RedSliceToJoint, l9EmbX]
    by_cases hk : k < i
    · simp [hk]
    · by_cases hke : k = i
      · simp [hke]
      · simp [hk, hke, lt_of_le_of_ne (not_lt.mp hk) (Ne.symm hke)]
  · dsimp only [l9SliceToJoint, l9SplitEquiv, l9RedSliceToJoint, l9EmbY]
    by_cases hk : k < i
    · simp [hk]
    · by_cases hke : k = i
      · simp [hke]
      · simp [hk, hke, lt_of_le_of_ne (not_lt.mp hk) (Ne.symm hke)]

private lemma l9RedSliceToJoint_map_eq {ℓ : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (P : RandCommProtocol (Fin ℓ → X) (Fin ℓ → Y) (Fin ℓ)) (D0 : PMF (X × Y)) (i : Fin ℓ) :
    (l9RedSlicePMF P D0 i).map (l9RedSliceToJoint P i) =
      P.jointPMF ((pmfPi fun _ : Fin ℓ ↦ D0).map fun f ↦ (fun k ↦ (f k).1, fun k ↦ (f k).2)) := by
  have hD0 : (pmfPi fun k : Fin ℓ ↦ if k = i then D0 else D0) = pmfPi fun _ : Fin ℓ ↦ D0 := by
    congr 1; ext k; split_ifs <;> rfl
  have hslice := l9SliceToJoint_map_eq P D0 D0 i
  dsimp only at hslice; rw [hD0] at hslice
  have hcomp : (l9SliceToJoint P i ∘ l9SplitEquiv P i) = (l9RedSliceToJoint P i ∘ Prod.fst) :=
    funext fun ⟨r, u⟩ ↦ l9RedSliceToJoint_eq_comp P i r u
  rw [← l9SplitEquiv_map P D0 i, PMF.map_comp, hcomp, ← PMF.map_comp, pmfProd_map_fst] at hslice
  exact hslice

private lemma l9Protocol_leafIndex_val {ℓ : ℕ} (hℓ : 0 < ℓ) {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (P : RandCommProtocol (Fin ℓ → X) (Fin ℓ → Y) (Fin ℓ)) (D0 : PMF (X × Y))
    (i : Fin ℓ) (s : L9Slice X Y P) :
    (((l9Protocol hℓ P D0).tree (l9EPub ℓ X Y P.nPub (i, s.1))).leafIndex
      (s.2.1.1, l9EA ℓ X Y P.nAlice s.2.2.1) (s.2.1.2, l9EB ℓ X Y P.nBob s.2.2.2)).1 =
    ((P.tree s.1.2.2).leafIndex
      (l9EmbX i s.1.1 s.1.2.1 s.2.1.1 s.2.2.1.2, s.2.2.1.1)
      (l9EmbY i s.1.1 s.1.2.1 s.2.1.2 s.2.2.2.2, s.2.2.2.1)).1 := by
  dsimp only [l9Protocol]
  rw [commTree_leafIndex_mapLeaves_val, commTree_leafIndex_restrict_val]
  have he1 : (l9EPub ℓ X Y P.nPub).symm (l9EPub ℓ X Y P.nPub (i, s.1)) = (i, s.1) :=
    Equiv.symm_apply_apply _ _
  have he2 : (l9EA ℓ X Y P.nAlice).symm (l9EA ℓ X Y P.nAlice s.2.2.1) = s.2.2.1 :=
    Equiv.symm_apply_apply _ _
  have he3 : (l9EB ℓ X Y P.nBob).symm (l9EB ℓ X Y P.nBob s.2.2.2) = s.2.2.2 :=
    Equiv.symm_apply_apply _ _
  let F : L9Pub ℓ X Y P.nPub → L9Alice ℓ X Y P.nAlice → L9Bob ℓ X Y P.nBob → ℕ :=
    fun p a b ↦ ((P.tree p.2.2.2).leafIndex
      (l9EmbX p.1 p.2.1 p.2.2.1 s.2.1.1 a.2, a.1)
      (l9EmbY p.1 p.2.1 p.2.2.1 s.2.1.2 b.2, b.1)).1
  change F ((l9EPub ℓ X Y P.nPub).symm (l9EPub ℓ X Y P.nPub (i, s.1)))
      ((l9EA ℓ X Y P.nAlice).symm (l9EA ℓ X Y P.nAlice s.2.2.1))
      ((l9EB ℓ X Y P.nBob).symm (l9EB ℓ X Y P.nBob s.2.2.2)) = F (i, s.1) s.2.2.1 s.2.2.2
  rw [he1, he2, he3]

private lemma l9Protocol_slice_cmi_eq {ℓ : ℕ} (hℓ : 0 < ℓ) {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (P : RandCommProtocol (Fin ℓ → X) (Fin ℓ → Y) (Fin ℓ)) (D0 : PMF (X × Y)) (i : Fin ℓ)
    {α β : Type*} [Fintype α] [Fintype β] (uFn : X × Y → α) (vFn : X × Y → β) :
    let P' := l9Protocol hℓ P D0
    let φ := l9Phi hℓ P D0
    let Dprod := (pmfPi fun _ : Fin ℓ ↦ D0).map fun f ↦ (fun k ↦ (f k).1, fun k ↦ (f k).2)
    condMutualInfoRVBits (l9SlicePMF P D0 D0) (fun s ↦ P'.runTranscript (φ (i, s)))
      (fun s ↦ uFn s.2.1) (fun s ↦ (vFn s.2.1, s.1)) =
    condMutualInfoRVBits (P.jointPMF Dprod) P.runTranscript (fun ω ↦ uFn (ω.1.1 i, ω.1.2 i))
      (fun ω ↦ (vFn (ω.1.1 i, ω.1.2 i),
        ((fun k : {k : Fin ℓ // k < i} ↦ ω.1.1 k.1),
         (fun k : {k : Fin ℓ // i < k} ↦ ω.1.2 k.1), ω.2.1))) := by
  intro P' φ Dprod
  let ePub := l9EPub ℓ X Y P.nPub
  have hnumLeaves : ∀ (xPref : Fin ℓ → X) (ySuff : Fin ℓ → Y) (rPub : Fin P.nPub),
      (P'.tree (ePub (i, xPref, ySuff, rPub))).numLeaves = (P.tree rPub).numLeaves := by
    intro xPref ySuff rPub; dsimp only [P', l9Protocol, ePub]
    rw [Equiv.symm_apply_apply]; simp only [CommTree.numLeaves_mapLeaves,
      CommTree.numLeaves_restrict]
  let fT : P.Transcript → β × ((Fin ℓ → X) × (Fin ℓ → Y) × Fin P.nPub) → P'.Transcript :=
    fun t w ↦ ⟨ePub (i, w.2.1, w.2.2.1, t.1), Fin.cast (hnumLeaves w.2.1 w.2.2.1 t.1).symm t.2⟩
  have hfT : ∀ w, Function.Injective (fun t ↦ fT t w) := by
    rintro w ⟨r₁, idx₁⟩ ⟨r₂, idx₂⟩ h
    have hr : ePub (i, w.2.1, w.2.2.1, r₁) = ePub (i, w.2.1, w.2.2.1, r₂) := congrArg Sigma.fst h
    have hr' : r₁ = r₂ := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (ePub.injective hr)).2).2).2
    subst hr'
    have hsnd : Fin.cast (hnumLeaves w.2.1 w.2.2.1 r₁).symm idx₁ =
        Fin.cast (hnumLeaves w.2.1 w.2.2.1 r₁).symm idx₂ := by
      apply Fin.ext
      have hval := congrArg (fun t : P'.Transcript ↦ t.2.1) h
      simpa [fT] using hval
    have hidx : idx₁ = idx₂ := Fin.cast_injective _ hsnd
    subst hidx; rfl
  have hrun_eq : (fun s : L9Slice X Y P ↦ P'.runTranscript (φ (i, s))) =
      (fun s ↦ fT (P.runTranscript (l9SliceToJoint P i s)) (vFn s.2.1, s.1)) := by
    funext s; dsimp only [fT]; rw [P'.runTranscript_apply, P.runTranscript_apply]
    have hfst : (φ (i, s)).2.1 = ePub (i, s.1.1, s.1.2.1, (l9SliceToJoint P i s).2.1) := rfl
    refine Sigma.ext hfst ?_
    rw [Fin.heq_ext_iff (by rw [hfst]), Fin.val_cast]
    exact l9Protocol_leafIndex_val hℓ P D0 i s
  rw [hrun_eq, condMutualInfoRVBits_comp_dep_inj_left _ fT hfT]
  rw [← l9SplitEquiv_map P D0 i, condMutualInfoRVBits_map]
  have hcomp_run : ((fun s ↦ P.runTranscript (l9SliceToJoint P i s)) ∘ l9SplitEquiv P i) =
      (fun p ↦ P.runTranscript (l9RedSliceToJoint P i p.1)) :=
    funext fun ⟨r, u⟩ ↦ congrArg P.runTranscript (l9RedSliceToJoint_eq_comp P i r u)
  have hcomp_u : ((fun s : L9Slice X Y P ↦ uFn s.2.1) ∘ l9SplitEquiv P i) =
      (fun p : L9RedSlice X Y P i × L9Unused X Y i ↦ uFn p.1.2.1) := rfl
  rw [hcomp_run, hcomp_u]
  let eW : (β × ((Fin ℓ → X) × (Fin ℓ → Y) × Fin P.nPub)) ≃
      (β × ({k : Fin ℓ // k < i} → X) × ({k : Fin ℓ // i < k} → Y) × Fin P.nPub) ×
        L9Unused X Y i :=
    { toFun := fun w ↦ ((w.1, (fun k ↦ w.2.1 k.1, fun k ↦ w.2.2.1 k.1, w.2.2.2)),
        (fun k ↦ w.2.1 k.1, fun k ↦ w.2.2.1 k.1))
      invFun := fun q ↦ (q.1.1,
        (fun k ↦ if hk : k < i then q.1.2.1 ⟨k, hk⟩ else q.2.1 ⟨k, hk⟩,
         fun k ↦ if hk : i < k then q.1.2.2.1 ⟨k, hk⟩ else q.2.2 ⟨k, hk⟩, q.1.2.2.2))
      left_inv := fun ⟨b, xP, yS, r⟩ ↦ Prod.ext rfl (Prod.ext (funext fun k ↦ by
        by_cases hk : k < i <;> simp [hk]) (Prod.ext (funext fun k ↦ by
        by_cases hk : i < k <;> simp [hk]) rfl))
      right_inv := fun ⟨⟨b, xlt, ygt, r⟩, ⟨xge, yle⟩⟩ ↦ by
        refine Prod.ext (Prod.ext rfl (Prod.ext (funext fun k ↦ ?_)
          (Prod.ext (funext fun k ↦ ?_) rfl)))
          (Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_))
        · simp [k.2]
        · simp [k.2]
        · simp [k.2]
        · simp [k.2] }
  have heq_w : (eW ∘ ((fun s : L9Slice X Y P ↦ (vFn s.2.1, s.1)) ∘ l9SplitEquiv P i)) =
      (fun p : L9RedSlice X Y P i × L9Unused X Y i ↦
        ((vFn p.1.2.1, p.1.1.1, p.1.1.2.1, p.1.1.2.2), id p.2)) := by
    funext ⟨r, u⟩
    refine Prod.ext (Prod.ext rfl (Prod.ext (funext fun k ↦ ?_)
      (Prod.ext (funext fun k ↦ ?_) rfl))) (Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_))
    · simp [eW, l9SplitEquiv, k.2]
    · simp [eW, l9SplitEquiv, k.2]
    · simp [eW, l9SplitEquiv, k.2]
    · simp [eW, l9SplitEquiv, k.2]
  rw [← condMutualInfoRVBits_comp_equiv_right (pmfProd (l9RedSlicePMF P D0 i) (l9UnusedPMF D0 i))
    eW, heq_w]
  have hci := condMutualInfoRVBits_pmfProd_cond_indep (l9RedSlicePMF P D0 i) (l9UnusedPMF D0 i)
    (fun r ↦ P.runTranscript (l9RedSliceToJoint P i r)) (fun r ↦ uFn r.2.1)
    (fun r ↦ (vFn r.2.1, r.1.1, r.1.2.1, r.1.2.2)) id
  rw [hci, ← l9RedSliceToJoint_map_eq P D0 i, condMutualInfoRVBits_map]
  have hU_eq : (fun r : L9RedSlice X Y P i ↦ uFn r.2.1) =
      ((fun ω ↦ uFn (ω.1.1 i, ω.1.2 i)) ∘ l9RedSliceToJoint P i) := by
    funext r; simp [l9RedSliceToJoint]
  have hW_eq : (fun r : L9RedSlice X Y P i ↦ (vFn r.2.1, r.1.1, r.1.2.1, r.1.2.2)) =
      ((fun ω ↦ (vFn (ω.1.1 i, ω.1.2 i),
        ((fun k : {k : Fin ℓ // k < i} ↦ ω.1.1 k.1),
         (fun k : {k : Fin ℓ // i < k} ↦ ω.1.2 k.1), ω.2.1))) ∘ l9RedSliceToJoint P i) := by
    funext r
    refine Prod.ext (by simp [l9RedSliceToJoint]) (Prod.ext (funext fun k ↦ ?_)
      (Prod.ext (funext fun k ↦ ?_) rfl))
    · simp [l9RedSliceToJoint, k.2]
    · simp [l9RedSliceToJoint, not_lt_of_gt k.2, ne_of_gt k.2]
  rw [hU_eq, hW_eq]
  rfl

private lemma l9Protocol_cmi_bind {ℓ : ℕ} (hℓ : 0 < ℓ) {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (P : RandCommProtocol (Fin ℓ → X) (Fin ℓ → Y) (Fin ℓ)) (D0 : PMF (X × Y))
    {α β : Type*} [Fintype α] [Fintype β] (uFn : X × Y → α) (vFn : X × Y → β) :
    let P' := l9Protocol hℓ P D0
    let φ := l9Phi hℓ P D0
    condMutualInfoRVBits (P'.jointPMF D0) P'.runTranscript
      (fun ω ↦ uFn ω.1) (fun ω ↦ (vFn ω.1, ω.2.1)) =
    ∑ i : Fin ℓ, (ℓ : ℝ)⁻¹ *
      condMutualInfoRVBits (l9SlicePMF P D0 D0) (fun s ↦ P'.runTranscript (φ (i, s)))
        (fun s ↦ uFn s.2.1) (fun s ↦ (vFn s.2.1, s.1)) := by
  intro P' φ
  let ePub := l9EPub ℓ X Y P.nPub
  let M : PMF (Fin ℓ × L9Slice X Y P) :=
    (pmfUnifFin ℓ hℓ).bind fun i ↦ (l9SlicePMF P D0 D0).map fun s ↦ (i, s)
  have hM : M.map φ = P'.jointPMF D0 := l9Protocol_jointPMF_eq hℓ P D0 D0
  rw [← hM, condMutualInfoRVBits_map]
  let eW : β × Fin P'.nPub ≃ Fin ℓ × (β × ((Fin ℓ → X) × (Fin ℓ → Y) × Fin P.nPub)) :=
    { toFun := fun p ↦ let q := ePub.symm p.2; (q.1, (p.1, q.2))
      invFun := fun p ↦ (p.2.1, ePub (p.1, p.2.2))
      left_inv := fun ⟨_, r⟩ ↦ Prod.ext rfl (ePub.apply_symm_apply r)
      right_inv := fun ⟨_, _, _⟩ ↦ by simp }
  have hW : (eW ∘ ((fun ω ↦ (vFn ω.1, ω.2.1)) ∘ φ)) =
      (fun p : Fin ℓ × L9Slice X Y P ↦ (p.1, (vFn p.2.2.1, p.2.1))) := by
    funext ⟨i, w⟩
    have hfst : (ePub.symm (φ (i, w)).2.1).1 = i := by
      change (ePub.symm (ePub (i, w.1))).1 = i; rw [ePub.symm_apply_apply]
    have hsnd : (ePub.symm (φ (i, w)).2.1).2 = w.1 := by
      change (ePub.symm (ePub (i, w.1))).2 = w.1; rw [ePub.symm_apply_apply]
    exact Prod.ext hfst (Prod.ext rfl hsnd)
  rw [← condMutualInfoRVBits_comp_equiv_right M eW, hW]
  have hbind := condMutualInfoRVBits_bind_right_dep (pmfUnifFin ℓ hℓ)
    (fun _ ↦ l9SlicePMF P D0 D0) (fun i s ↦ P'.runTranscript (φ (i, s)))
    (fun _ s ↦ uFn s.2.1) (fun _ s ↦ (vFn s.2.1, s.1))
  have hM_u : ((fun ω ↦ uFn ω.1) ∘ φ) = (fun p : Fin ℓ × L9Slice X Y P ↦ uFn p.2.2.1) := rfl
  have hM_t : (P'.runTranscript ∘ φ) =
      (fun p : Fin ℓ × L9Slice X Y P ↦ P'.runTranscript (φ p)) := rfl
  rw [hM_u, hM_t, hbind]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pmfUnifFin_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private lemma l9Protocol_internalIC_le {ℓ : ℕ} (hℓ : 0 < ℓ) {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (P : RandCommProtocol (Fin ℓ → X) (Fin ℓ → Y) (Fin ℓ)) (D0 : PMF (X × Y)) :
    (l9Protocol hℓ P D0).internalIC D0 ≤ (P.worstCaseCost : ℝ) / (ℓ : ℝ) := by
  let P' := l9Protocol hℓ P D0
  let Dprod := (pmfPi fun _ : Fin ℓ ↦ D0).map fun f ↦ (fun k ↦ (f k).1, fun k ↦ (f k).2)
  let Pjoint := P.jointPMF Dprod
  have hX_bind := l9Protocol_cmi_bind hℓ P D0 Prod.fst Prod.snd
  have hY_bind := l9Protocol_cmi_bind hℓ P D0 Prod.snd Prod.fst
  have hi_X : ∀ i : Fin ℓ,
      condMutualInfoRVBits Pjoint P.runTranscript (fun ω ↦ ω.1.1 i)
        (fun ω ↦ (ω.1.2 i, (fun k : {k : Fin ℓ // k < i} ↦ ω.1.1 k.1),
          (fun k : {k : Fin ℓ // i < k} ↦ ω.1.2 k.1), ω.2.1)) =
      condMutualInfoRVBits Pjoint P.runTranscript (fun ω ↦ ω.1.1 i)
        (fun ω ↦ (fun j : Fin i.1 ↦ ω.1.1 ⟨j.1, by omega⟩,
                  fun j : Fin (ℓ - i.1) ↦ ω.1.2 ⟨i.1 + j.1, by omega⟩, ω.2.1)) := by
    intro i
    let eWX : (Y × ({k : Fin ℓ // k < i} → X) × ({k : Fin ℓ // i < k} → Y) × Fin P.nPub) ≃
        ((Fin i.1 → X) × (Fin (ℓ - i.1) → Y) × Fin P.nPub) :=
      { toFun := fun w ↦
          (fun j ↦ w.2.1 ⟨⟨j.1, by omega⟩, by simp [Fin.lt_def]⟩,
           fun j ↦ if hj : j.1 = 0 then w.1
             else w.2.2.1 ⟨⟨i.1 + j.1, by omega⟩, by simp [Fin.lt_def]; omega⟩,
           w.2.2.2)
        invFun := fun q ↦
          (q.2.1 ⟨0, by omega⟩,
           (fun k ↦ q.1 ⟨k.1.1, k.2⟩,
            fun k ↦ q.2.1 ⟨k.1.1 - i.1, by
              have h2 := k.2; simp only [Fin.lt_def] at h2; omega⟩,
            q.2.2))
        left_inv := fun ⟨y, xlt, ygt, r⟩ ↦ by
          refine Prod.ext (by simp) (Prod.ext rfl (Prod.ext (funext fun k ↦ ?_) rfl))
          have hk : k.1.1 - i.1 ≠ 0 := by have h2 := k.2; simp only [Fin.lt_def] at h2; omega
          simp only [hk, ↓reduceDIte]
          congr 1; apply Subtype.ext; apply Fin.ext
          have h2 := k.2; simp only [Fin.lt_def] at h2; dsimp; omega
        right_inv := fun ⟨xlt, yge, r⟩ ↦ by
          refine Prod.ext rfl (Prod.ext (funext fun j ↦ ?_) rfl)
          by_cases hj : j.1 = 0
          · simp only [hj, ↓reduceDIte]; exact congrArg yge (Fin.ext hj.symm)
          · simp only [hj, ↓reduceDIte]; exact congrArg yge (Fin.ext (by simp)) }
    rw [← condMutualInfoRVBits_comp_equiv_right Pjoint eWX]
    refine congrArg (condMutualInfoRVBits Pjoint P.runTranscript (fun ω ↦ ω.1.1 i)) ?_
    refine funext fun ω ↦ Prod.ext rfl (Prod.ext (funext fun j ↦ ?_) rfl)
    dsimp only [Function.comp_apply, eWX, Equiv.coe_fn_mk]
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceDIte]
      exact congrArg ω.1.2 (Fin.ext rfl)
    · simp only [hj, ↓reduceDIte]
  have hi_Y : ∀ i : Fin ℓ,
      condMutualInfoRVBits Pjoint P.runTranscript (fun ω ↦ ω.1.2 i)
        (fun ω ↦ (ω.1.1 i, (fun k : {k : Fin ℓ // k < i} ↦ ω.1.1 k.1),
          (fun k : {k : Fin ℓ // i < k} ↦ ω.1.2 k.1), ω.2.1)) =
      condMutualInfoRVBits Pjoint P.runTranscript (fun ω ↦ ω.1.2 i)
        (fun ω ↦ (fun j : Fin (i.1 + 1) ↦ ω.1.1 ⟨j.1, by omega⟩,
                  fun j : Fin (ℓ - (i.1 + 1)) ↦ ω.1.2 ⟨i.1 + 1 + j.1, by omega⟩, ω.2.1)) := by
    intro i
    let eWY : (X × ({k : Fin ℓ // k < i} → X) × ({k : Fin ℓ // i < k} → Y) × Fin P.nPub) ≃
        ((Fin (i.1 + 1) → X) × (Fin (ℓ - (i.1 + 1)) → Y) × Fin P.nPub) :=
      { toFun := fun w ↦
          (fun j ↦ if hj : j.1 < i.1 then w.2.1 ⟨⟨j.1, by omega⟩, by simp [Fin.lt_def, hj]⟩
             else w.1,
           fun j ↦ w.2.2.1 ⟨⟨i.1 + 1 + j.1, by omega⟩, by simp [Fin.lt_def]; omega⟩, w.2.2.2)
        invFun := fun q ↦
          (q.1 ⟨i.1, by omega⟩,
           (fun k ↦ q.1 ⟨k.1.1, by have h2 := k.2; simp only [Fin.lt_def] at h2; omega⟩,
            fun k ↦ q.2.1 ⟨k.1.1 - (i.1 + 1), by
              have h2 := k.2; simp only [Fin.lt_def] at h2; omega⟩,
            q.2.2))
        left_inv := fun ⟨x, xlt, ygt, r⟩ ↦ by
          refine Prod.ext (by simp)
            (Prod.ext (funext fun k ↦ ?_) (Prod.ext (funext fun k ↦ ?_) rfl))
          · have hk : k.1.1 < i.1 := by have h2 := k.2; simp only [Fin.lt_def] at h2; exact h2
            simp only [hk, ↓reduceDIte]
          · dsimp only; congr 1; apply Subtype.ext; apply Fin.ext
            have h2 := k.2; simp only [Fin.lt_def] at h2; dsimp; omega
        right_inv := fun ⟨xle, ygt, r⟩ ↦ by
          refine Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun j ↦ ?_) rfl)
          · by_cases hj : j.1 < i.1
            · simp only [hj, ↓reduceDIte]
            · simp only [hj, ↓reduceDIte]
              exact congrArg xle (Fin.ext (by have := j.2; dsimp; omega))
          · dsimp only; congr 1; apply Fin.ext; dsimp; omega }
    rw [← condMutualInfoRVBits_comp_equiv_right Pjoint eWY]
    refine congrArg (condMutualInfoRVBits Pjoint P.runTranscript (fun ω ↦ ω.1.2 i)) ?_
    refine funext fun ω ↦ Prod.ext (funext fun j ↦ ?_) rfl
    dsimp only [Function.comp_apply, eWY, Equiv.coe_fn_mk]
    by_cases hj : j.1 < i.1
    · simp only [hj, ↓reduceDIte]
    · simp only [hj, ↓reduceDIte]; exact congrArg ω.1.1 (Fin.ext (by have := j.2; dsimp; omega))
  rw [P'.internalIC_eq, hX_bind, hY_bind]
  have hX_rw : (∑ i : Fin ℓ, (ℓ : ℝ)⁻¹ *
      condMutualInfoRVBits (l9SlicePMF P D0 D0) (fun s ↦ P'.runTranscript (l9Phi hℓ P D0 (i, s)))
        (fun s ↦ s.2.1.1) (fun s ↦ (s.2.1.2, s.1))) =
      ∑ i : Fin ℓ, (ℓ : ℝ)⁻¹ * condMutualInfoRVBits Pjoint P.runTranscript (fun ω ↦ ω.1.1 i)
        (fun ω ↦ (fun j : Fin i.1 ↦ ω.1.1 ⟨j.1, by omega⟩,
                  fun j : Fin (ℓ - i.1) ↦ ω.1.2 ⟨i.1 + j.1, by omega⟩, ω.2.1)) :=
    Finset.sum_congr rfl fun i _ ↦ congrArg ((ℓ : ℝ)⁻¹ * ·)
      ((l9Protocol_slice_cmi_eq hℓ P D0 i Prod.fst Prod.snd).trans (hi_X i))
  have hY_rw : (∑ i : Fin ℓ, (ℓ : ℝ)⁻¹ *
      condMutualInfoRVBits (l9SlicePMF P D0 D0) (fun s ↦ P'.runTranscript (l9Phi hℓ P D0 (i, s)))
        (fun s ↦ s.2.1.2) (fun s ↦ (s.2.1.1, s.1))) =
      ∑ i : Fin ℓ, (ℓ : ℝ)⁻¹ * condMutualInfoRVBits Pjoint P.runTranscript (fun ω ↦ ω.1.2 i)
        (fun ω ↦ (fun j : Fin (i.1 + 1) ↦ ω.1.1 ⟨j.1, by omega⟩,
                  fun j : Fin (ℓ - (i.1 + 1)) ↦ ω.1.2 ⟨i.1 + 1 + j.1, by omega⟩, ω.2.1)) :=
    Finset.sum_congr rfl fun i _ ↦ congrArg ((ℓ : ℝ)⁻¹ * ·)
      ((l9Protocol_slice_cmi_eq hℓ P D0 i Prod.snd Prod.fst).trans (hi_Y i))
  rw [hX_rw, hY_rw]
  simp_rw [← Finset.sum_add_distrib, ← mul_add, ← Finset.mul_sum]
  have hds := sum_internalIC_coord_le_internalIC P (fun _ : Fin ℓ ↦ D0)
  have hwc := internalIC_le_worstCaseCost P Dprod
  calc (ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ,
        (condMutualInfoRVBits Pjoint P.runTranscript (fun ω ↦ ω.1.1 i)
          (fun ω ↦ (fun j : Fin i.1 ↦ ω.1.1 ⟨j.1, by omega⟩,
                    fun j : Fin (ℓ - i.1) ↦ ω.1.2 ⟨i.1 + j.1, by omega⟩, ω.2.1)) +
         condMutualInfoRVBits Pjoint P.runTranscript (fun ω ↦ ω.1.2 i)
          (fun ω ↦ (fun j : Fin (i.1 + 1) ↦ ω.1.1 ⟨j.1, by omega⟩,
                    fun j : Fin (ℓ - (i.1 + 1)) ↦ ω.1.2 ⟨i.1 + 1 + j.1, by omega⟩, ω.2.1)))
      ≤ (ℓ : ℝ)⁻¹ * P.internalIC Dprod := mul_le_mul_of_nonneg_left hds (by positivity)
    _ ≤ (ℓ : ℝ)⁻¹ * (P.worstCaseCost : ℝ) := mul_le_mul_of_nonneg_left hwc (by positivity)
    _ = (P.worstCaseCost : ℝ) / (ℓ : ℝ) := by rw [div_eq_inv_mul]

/-- **Lemma 9** (§4.1–4.2): for any partial boolean communication problem `F` and distributions
`D0`, `D1` supported on its $0$- and $1$-inputs respectively, the $(1/2 + \varepsilon/2,
(D_0 + D_1)/2)$-correct internal information cost of `F` under `D0` is at most
$\mathrm{R}_{1/\ell + \varepsilon}(\mathrm{WHICH}_\ell \circ F^\ell) / \ell$. -/
theorem lemma_9 {X Y : Type*} [Fintype X] [Fintype Y]
    (F : PartialCommFun X Y Bool) (D0 D1 : PMF (X × Y))
    (hD0 : ∀ xy, D0 xy ≠ 0 → xy ∈ F.dom ∧ F.eval xy = false)
    (hD1 : ∀ xy, D1 xy ≠ 0 → xy ∈ F.dom ∧ F.eval xy = true)
    (ℓ : ℕ) (hℓ : 0 < ℓ) {ε : ℝ} (_hε0 : 0 ≤ ε) (hε_le : 1 / (ℓ : ℝ) + ε ≤ 1) :
    distInfoComplexity (1 / 2 + ε / 2) (pmfMixHalf D0 D1) D0 F ≤
      (randCC (1 / (ℓ : ℝ) + ε) (composeFun (whichFn ℓ hℓ) F) : ℝ) / (ℓ : ℝ) := by
  classical
  have hXY : Nonempty (X × Y) := nonempty_of_pmf D0
  have : Nonempty X := ⟨hXY.some.1⟩
  have : Nonempty Y := ⟨hXY.some.2⟩
  have : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  rw [le_div_iff₀ hℓ_pos]
  refine le_randCC_of_forall hε_le fun P hP ↦ ?_
  have hdist := l9Protocol_isDistCorrect hℓ F D0 D1 hD0 hD1 P hP
  have hic := (distInfoComplexity_le_of_isDistCorrect (l9Protocol hℓ P D0) hdist).trans
    (l9Protocol_internalIC_le hℓ P D0)
  rw [le_div_iff₀ hℓ_pos] at hic; linarith



end Papers.lipics_ccc_2018_9
end
end


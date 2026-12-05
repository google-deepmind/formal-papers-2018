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
import all Papers.lipics_ccc_2018_9.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information Cost Chain Rules, Direct Sum, and Communication Bounds

This module proves the core information-theoretic foundations for Thomas Watson's
*Communication Complexity with Small Advantage* (LIPIcs CCC 2018, §2.1 and §4):

1. Chain rules, cardinality bounds, conditioning-on-independent-variable monotonicity, and
   mixture/binding identities for `InformationTheory.condEntropyRVBits` and
   `InformationTheory.condMutualInfoRVBits`.
2. External and internal information-cost direct-sum inequalities over `Fin n` product coordinates
   (`sum_condMutualInfoRVBits_coord_le` and `sum_internalIC_coord_le_internalIC`).
3. The fundamental inequality `internalIC_le_worstCaseCost`: internal information cost is bounded
   above by worst-case communication cost (`prot.internalIC D ≤ prot.worstCaseCost`).
4. The protocol transcript entropy bound `condEntropy_leafIndex_le_worstCaseCost`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open CommunicationComplexity InformationTheory

namespace Papers.lipics_ccc_2018_9

/-! ### Auxiliary `PMF` and invariance lemmas -/

private lemma sum_pmf_coe_one {α : Type*} [Fintype α] (P : PMF α) : ∑ a : α, P a = 1 := by
  have hts : (∑' a : α, P a) = ∑ a : α, P a :=
    tsum_eq_sum fun a ha ↦ absurd (Finset.mem_univ a) ha
  rw [← hts, PMF.tsum_coe]

private lemma pmf_map_swap_apply {α β : Type*} (μ : PMF (α × β)) (b : β) (a : α) :
    (μ.map Prod.swap) (b, a) = μ (a, b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (a, b)]
  · simp
  · rintro ⟨a', b'⟩ hne
    have hneq : (b, a) ≠ (b', a') := fun h ↦ by cases h; exact hne rfl
    simp [hneq]

private lemma pmf_map_congr_support {Ω α : Type*} (P : PMF Ω) {f g : Ω → α}
    (h : ∀ ω, P ω ≠ 0 → f ω = g ω) : P.map f = P.map g := by
  classical
  ext a
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun ω ↦ ?_
  by_cases hω : P ω = 0
  · simp [hω]
  · simp [h ω hω]

private lemma condEntropyRVBits_map {Ω Ω' α β : Type*} [Fintype α] [Fintype β]
    (P : PMF Ω) (φ : Ω → Ω') (U : Ω' → α) (V : Ω' → β) :
    condEntropyRVBits (P.map φ) U V = condEntropyRVBits P (U ∘ φ) (V ∘ φ) := by
  simp only [condEntropyRVBits_def, PMF.map_comp]; rfl

private lemma condMutualInfoRVBits_map {Ω Ω' α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : PMF Ω) (φ : Ω → Ω') (U : Ω' → α) (V : Ω' → β) (W : Ω' → γ) :
    condMutualInfoRVBits (P.map φ) U V W = condMutualInfoRVBits P (U ∘ φ) (V ∘ φ) (W ∘ φ) := by
  simp only [condMutualInfoRVBits_def, condEntropyRVBits_def, PMF.map_comp]; rfl

private lemma condEntropyRVBits_congr_support_left {Ω α β : Type*} [Fintype α] [Fintype β]
    (P : PMF Ω) {U U' : Ω → α} (V : Ω → β) (h : ∀ ω, P ω ≠ 0 → U ω = U' ω) :
    condEntropyRVBits P U V = condEntropyRVBits P U' V := by
  have hmap : P.map (fun ω ↦ (U ω, V ω)) = P.map (fun ω ↦ (U' ω, V ω)) :=
    pmf_map_congr_support P fun ω hω ↦ by simp [h ω hω]
  rw [condEntropyRVBits_def, condEntropyRVBits_def, hmap]

private lemma condMutualInfoRVBits_congr_support_left {Ω α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω) {U U' : Ω → α} (V : Ω → β) (W : Ω → γ)
    (h : ∀ ω, P ω ≠ 0 → U ω = U' ω) :
    condMutualInfoRVBits P U V W = condMutualInfoRVBits P U' V W := by
  rw [condMutualInfoRVBits_def, condMutualInfoRVBits_def,
    condEntropyRVBits_congr_support_left P W h,
    condEntropyRVBits_congr_support_left P W (U := fun ω ↦ (U ω, V ω))
      (U' := fun ω ↦ (U' ω, V ω)) fun ω hω ↦ by simp [h ω hω]]

private lemma condEntropyRVBits_comp_inj_left {Ω α α' β : Type*}
    [Fintype α] [Fintype α'] [Fintype β] (P : PMF Ω) {f : α → α'} (hf : Function.Injective f)
    (U : Ω → α) (V : Ω → β) :
    condEntropyRVBits P (f ∘ U) V = condEntropyRVBits P U V := by
  classical
  rw [condEntropyRVBits_def, condEntropyRVBits_def]
  congr 1
  let q : PMF (α × β) := P.map fun ω ↦ (U ω, V ω)
  have hq' : (P.map fun ω ↦ ((f ∘ U) ω, V ω)) = q.map (Prod.map f id) :=
    (PMF.map_comp (fun ω ↦ (U ω, V ω)) P (Prod.map f id)).symm
  have hsnd : (q.map (Prod.map f id)).map Prod.snd = q.map Prod.snd :=
    PMF.map_comp (Prod.map f id) q Prod.snd
  rw [hq', pmfCondEntropyReal_def, pmfCondEntropyReal_def, hsnd]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hzero : ∀ a' ∈ (Finset.univ : Finset α'), a' ∉ Finset.univ.image f →
      ((q.map (Prod.map f id)) (a', b)).toReal *
        Real.log (((q.map Prod.snd) b).toReal / ((q.map (Prod.map f id)) (a', b)).toReal) = 0 := by
    intro a' _ ha'
    have hq0 : (q.map (Prod.map f id)) (a', b) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      rintro ⟨a, b'⟩
      simp only [ite_eq_right_iff, Prod.map_apply, id_eq, Prod.mk.injEq]
      rintro ⟨h1, _⟩
      exact False.elim (ha' (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h1.symm⟩))
    simp [hq0]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) hzero,
    Finset.sum_image (fun x _ y _ hxy ↦ hf hxy)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hval : (q.map (Prod.map f id)) (f a, b) = q (a, b) := by
    rw [PMF.map_apply, tsum_eq_single (a, b)]
    · simp
    · rintro ⟨a₁, b₁⟩ hne
      have hneq : (f a, b) ≠ (f a₁, b₁) := fun h ↦ by
        rcases Prod.mk.inj h with ⟨ha, hb⟩; exact hne (Prod.ext (hf ha.symm) hb.symm)
      simp [hneq]
  rw [hval]

private lemma condMutualInfoRVBits_comp_inj_left {Ω α α' β γ : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype γ] (P : PMF Ω) {f : α → α'}
    (hf : Function.Injective f) (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    condMutualInfoRVBits P (f ∘ U) V W = condMutualInfoRVBits P U V W := by
  rw [condMutualInfoRVBits_def, condMutualInfoRVBits_def, condEntropyRVBits_comp_inj_left P hf U W]
  have hpair : condEntropyRVBits P (fun ω ↦ ((f ∘ U) ω, V ω)) W =
      condEntropyRVBits P (Prod.map f id ∘ fun ω ↦ (U ω, V ω)) W := rfl
  rw [hpair, condEntropyRVBits_comp_inj_left P (hf.prodMap Function.injective_id)]

/-! ### Chain rules & conditioning lemmas for `condMutualInfoRVBits` -/

/-- Chain rule on the left argument of conditional mutual information (in bits):
$I(U_1, U_2; V \mid W) = I(U_1; V \mid W) + I(U_2; V \mid U_1, W)$. -/
theorem condMutualInfoRVBits_prod_left
    {Ω α₁ α₂ β γ : Type*} [Fintype α₁] [Fintype α₂] [Fintype β] [Fintype γ]
    (P : PMF Ω) (U₁ : Ω → α₁) (U₂ : Ω → α₂) (V : Ω → β) (W : Ω → γ) :
    condMutualInfoRVBits P (fun ω ↦ (U₁ ω, U₂ ω)) V W =
      condMutualInfoRVBits P U₁ V W + condMutualInfoRVBits P U₂ V (fun ω ↦ (U₁ ω, W ω)) := by
  have h1 : condEntropyRVBits P (fun ω ↦ (U₁ ω, U₂ ω)) W =
      condEntropyRVBits P U₁ W + condEntropyRVBits P U₂ (fun ω ↦ (U₁ ω, W ω)) := by
    have hs := condEntropyRVBits_comp_equiv_left P (Equiv.prodComm α₂ α₁) (fun ω ↦ (U₂ ω, U₁ ω)) W
    change condEntropyRVBits P (fun ω ↦ (U₁ ω, U₂ ω)) W =
      condEntropyRVBits P (fun ω ↦ (U₂ ω, U₁ ω)) W at hs
    rw [hs, condEntropyRVBits_prod_left]
  have h2 : condEntropyRVBits P (fun ω ↦ (U₁ ω, U₂ ω)) (fun ω ↦ (V ω, W ω)) =
      condEntropyRVBits P U₁ (fun ω ↦ (V ω, W ω)) +
        condEntropyRVBits P U₂ (fun ω ↦ (V ω, (U₁ ω, W ω))) := by
    have hs := condEntropyRVBits_comp_equiv_left P (Equiv.prodComm α₂ α₁)
      (fun ω ↦ (U₂ ω, U₁ ω)) (fun ω ↦ (V ω, W ω))
    change condEntropyRVBits P (fun ω ↦ (U₁ ω, U₂ ω)) (fun ω ↦ (V ω, W ω)) =
      condEntropyRVBits P (fun ω ↦ (U₂ ω, U₁ ω)) (fun ω ↦ (V ω, W ω)) at hs
    let e : α₁ × (β × γ) ≃ β × (α₁ × γ) :=
      { toFun := fun p ↦ (p.2.1, (p.1, p.2.2)), invFun := fun p ↦ (p.2.1, (p.1, p.2.2)),
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have he := condEntropyRVBits_equiv_right P e
      U₂ (fun ω ↦ (U₁ ω, (V ω, W ω))) (fun ω ↦ (V ω, (U₁ ω, W ω))) (fun _ ↦ rfl)
    rw [hs, condEntropyRVBits_prod_left, he]
  rw [condMutualInfoRVBits_eq_cond_sub, condMutualInfoRVBits_eq_cond_sub,
    condMutualInfoRVBits_eq_cond_sub, h1, h2]
  ring

/-- Chain rule on the right argument of conditional mutual information (in bits):
$I(U; V_1, V_2 \mid W) = I(U; V_1 \mid W) + I(U; V_2 \mid V_1, W)$. -/
theorem condMutualInfoRVBits_prod_right
    {Ω α β₁ β₂ γ : Type*} [Fintype α] [Fintype β₁] [Fintype β₂] [Fintype γ]
    (P : PMF Ω) (U : Ω → α) (V₁ : Ω → β₁) (V₂ : Ω → β₂) (W : Ω → γ) :
    condMutualInfoRVBits P U (fun ω ↦ (V₁ ω, V₂ ω)) W =
      condMutualInfoRVBits P U V₁ W + condMutualInfoRVBits P U V₂ (fun ω ↦ (V₁ ω, W ω)) := by
  rw [condMutualInfoRVBits_comm P U (fun ω ↦ (V₁ ω, V₂ ω)) W,
    condMutualInfoRVBits_prod_left P V₁ V₂ U W, condMutualInfoRVBits_comm P V₁ U W,
    condMutualInfoRVBits_comm P V₂ U (fun ω ↦ (V₁ ω, W ω))]

/-- Conditional mutual information is bounded above by conditional entropy:
$I(U; V \mid W) \le H(U \mid W)$. -/
theorem condMutualInfoRVBits_le_condEntropy_left
    {Ω α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    condMutualInfoRVBits P U V W ≤ condEntropyRVBits P U W := by
  rw [condMutualInfoRVBits_eq_cond_sub]
  linarith [condEntropyRVBits_nonneg P U (fun ω ↦ (V ω, W ω))]

/-- Conditional mutual information is bounded above by $\log_2 \lvert \alpha \rvert$:
$I(U; V \mid W) \le \log_2 \lvert \alpha \rvert$. -/
theorem condMutualInfoRVBits_le_logb_card_left
    {Ω α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    condMutualInfoRVBits P U V W ≤ Real.logb 2 (Fintype.card α) :=
  (condMutualInfoRVBits_le_condEntropy_left P U V W).trans
    ((condEntropyRVBits_le_entropyRVBits P U W).trans (entropyRVBits_le_logb_card P U))

/-- If $U \perp Z \mid W$ (i.e. $I(U; Z \mid W) = 0$), then conditioning on $Z$ cannot decrease
the mutual information between $T$ and $U$ given $W$:
$I(T; U \mid W) \le I(T; U \mid Z, W)$. -/
theorem condMutualInfoRVBits_le_of_condIndep
    {Ω α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (P : PMF Ω) (T : Ω → α) (U : Ω → β) (Z : Ω → γ) (W : Ω → δ)
    (hind : condMutualInfoRVBits P U Z W = 0) :
    condMutualInfoRVBits P T U W ≤ condMutualInfoRVBits P T U (fun ω ↦ (Z ω, W ω)) := by
  have hind' : condEntropyRVBits P U W = condEntropyRVBits P U (fun ω ↦ (Z ω, W ω)) := by
    have hsub := condMutualInfoRVBits_eq_cond_sub P U Z W; linarith
  let e : α × (γ × δ) ≃ γ × (α × δ) :=
    { toFun := fun p ↦ (p.2.1, (p.1, p.2.2)), invFun := fun p ↦ (p.2.1, (p.1, p.2.2)),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hle : condEntropyRVBits P U (fun ω ↦ (T ω, (Z ω, W ω))) ≤
      condEntropyRVBits P U (fun ω ↦ (T ω, W ω)) := by
    rw [condEntropyRVBits_equiv_right P e U
      (fun ω ↦ (T ω, (Z ω, W ω))) (fun ω ↦ (Z ω, (T ω, W ω))) (fun _ ↦ rfl)]
    exact condEntropyRVBits_prod_right_le P U Z (fun ω ↦ (T ω, W ω))
  rw [condMutualInfoRVBits_comm P T U W, condMutualInfoRVBits_eq_cond_sub,
    condMutualInfoRVBits_comm P T U (fun ω ↦ (Z ω, W ω)), condMutualInfoRVBits_eq_cond_sub, hind']
  linarith

private lemma bind_map_pair_apply {ι Ω : Type*} (μ : PMF ι) (Q : ι → PMF Ω) (i : ι) (ω : Ω) :
    (μ.bind fun j ↦ (Q j).map fun ω' ↦ (j, ω')) (i, ω) = μ i * Q i ω := by
  classical
  simp only [PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single i]
  · congr 1
    rw [tsum_eq_single ω]
    · simp
    · intro ω' hω'; simp [Ne.symm hω']
  · intro j hj
    rw [mul_eq_zero]; right; rw [tsum_eq_zero_iff]; intro ω'; simp [Ne.symm hj]

private theorem condEntropyRVBits_bind_right_dep {ι Ω α β : Type*}
    [Fintype ι] [Fintype α] [Fintype β] (μ : PMF ι) (Q : ι → PMF Ω)
    (U : ι → Ω → α) (V : ι → Ω → β) :
    condEntropyRVBits (μ.bind fun i ↦ (Q i).map fun ω ↦ (i, ω))
      (fun p ↦ U p.1 p.2) (fun p ↦ (p.1, V p.1 p.2)) =
      ∑ i : ι, (μ i).toReal * condEntropyRVBits (Q i) (U i) (V i) := by
  classical
  let M : PMF (ι × Ω) := μ.bind fun i ↦ (Q i).map fun ω ↦ (i, ω)
  let q : PMF (α × (ι × β)) := M.map fun p ↦ (U p.1 p.2, (p.1, V p.1 p.2))
  let q_i : ι → PMF (α × β) := fun i ↦ (Q i).map fun ω ↦ (U i ω, V i ω)
  have hq : ∀ (a : α) (i : ι) (b : β), q (a, (i, b)) = μ i * q_i i (a, b) := by
    intro a i b
    change (M.map fun p ↦ (U p.1 p.2, (p.1, V p.1 p.2))) (a, (i, b)) =
      μ i * ((Q i).map fun ω ↦ (U i ω, V i ω)) (a, b)
    rw [PMF.map_apply, PMF.map_apply, tsum_prod', tsum_eq_single i]
    · have hinner : (∑' ω : Ω, if (a, (i, b)) = (U i ω, (i, V i ω)) then M (i, ω) else 0) =
          ∑' ω : Ω, μ i * (if (a, b) = (U i ω, V i ω) then Q i ω else 0) := by
        refine tsum_congr fun ω ↦ ?_
        change (if (a, (i, b)) = (U i ω, (i, V i ω)) then
          (μ.bind fun j ↦ (Q j).map fun ω' ↦ (j, ω')) (i, ω) else 0) = _
        rw [bind_map_pair_apply]
        simp only [Prod.mk.injEq]
        split_ifs <;> simp_all
      convert hinner.trans ENNReal.tsum_mul_left
    · intro j hj
      rw [tsum_eq_zero_iff]; intro ω; simp [Ne.symm hj]
  have hsnd : ∀ (i : ι) (b : β),
      (q.map Prod.snd) (i, b) = μ i * ((q_i i).map Prod.snd) b := by
    intro i b
    have h1 : (q.map Prod.snd) (i, b) = ∑' a : α, q (a, (i, b)) := by
      rw [PMF.map_apply, tsum_prod']
      refine tsum_congr fun a ↦ ?_
      rw [tsum_eq_single (i, b)]
      · simp
      · intro ib hib; simp [Ne.symm hib]
    have h2 : ((q_i i).map Prod.snd) b = ∑' a : α, q_i i (a, b) := by
      rw [PMF.map_apply, tsum_prod']
      refine tsum_congr fun a ↦ ?_
      rw [tsum_eq_single b]
      · simp
      · intro b' hb'; simp [Ne.symm hb']
    rw [h1, h2, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun a ↦ hq a i b
  change condEntropyRVBits M (fun p ↦ U p.1 p.2) (fun p ↦ (p.1, V p.1 p.2)) = _
  rw [condEntropyRVBits_def, pmfCondEntropyReal_def]
  change (∑ ib : ι × β, ∑ a : α, (q (a, ib)).toReal *
      Real.log (((q.map Prod.snd) ib).toReal / (q (a, ib)).toReal)) / Real.log 2 = _
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [condEntropyRVBits_def, pmfCondEntropyReal_def]
  change (∑ b : β, ∑ a : α, (q (a, (i, b))).toReal *
      Real.log (((q.map Prod.snd) (i, b)).toReal / (q (a, (i, b))).toReal)) / Real.log 2 =
    (μ i).toReal * ((∑ b : β, ∑ a : α, (q_i i (a, b)).toReal *
      Real.log (((q_i i).map Prod.snd b).toReal / (q_i i (a, b)).toReal)) / Real.log 2)
  by_cases hμ : (μ i).toReal = 0
  · have hterm : ∀ b a, (q (a, (i, b))).toReal *
        Real.log (((q.map Prod.snd) (i, b)).toReal / (q (a, (i, b))).toReal) = 0 := fun b a ↦ by
      rw [hq a i b, ENNReal.toReal_mul, hμ, zero_mul, zero_mul]
    simp only [hterm, Finset.sum_const_zero, zero_div, hμ, zero_mul]
  · rw [mul_div_assoc', Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hqR : (q (a, (i, b))).toReal = (μ i).toReal * (q_i i (a, b)).toReal := by
      rw [hq a i b, ENNReal.toReal_mul]
    have hsR : ((q.map Prod.snd) (i, b)).toReal =
        (μ i).toReal * ((q_i i).map Prod.snd b).toReal := by
      rw [hsnd i b, ENNReal.toReal_mul]
    rw [hqR, hsR, mul_div_mul_left _ _ hμ, mul_assoc]

/-- Averaging conditional entropy over a mixture `μ.bind Q` when the conditioning variable
exposes the mixture index `i`. -/
theorem condEntropyRVBits_bind_right {ι Ω α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (μ : PMF ι) (Q : ι → PMF Ω) (U : Ω → α) (V : Ω → β) :
    condEntropyRVBits (μ.bind fun i ↦ (Q i).map fun ω ↦ (i, ω))
      (fun p ↦ U p.2) (fun p ↦ (p.1, V p.2)) =
      ∑ i : ι, (μ i).toReal * condEntropyRVBits (Q i) U V :=
  condEntropyRVBits_bind_right_dep μ Q (fun _ ↦ U) (fun _ ↦ V)

private theorem condMutualInfoRVBits_bind_right_dep {ι Ω α β γ : Type*}
    [Fintype ι] [Fintype α] [Fintype β] [Fintype γ] (μ : PMF ι) (Q : ι → PMF Ω)
    (U : ι → Ω → α) (V : ι → Ω → β) (W : ι → Ω → γ) :
    condMutualInfoRVBits (μ.bind fun i ↦ (Q i).map fun ω ↦ (i, ω))
      (fun p ↦ U p.1 p.2) (fun p ↦ V p.1 p.2) (fun p ↦ (p.1, W p.1 p.2)) =
      ∑ i : ι, (μ i).toReal * condMutualInfoRVBits (Q i) (U i) (V i) (W i) := by
  simp only [condMutualInfoRVBits_def]
  rw [condEntropyRVBits_bind_right_dep μ Q U W, condEntropyRVBits_bind_right_dep μ Q V W,
    condEntropyRVBits_bind_right_dep μ Q (fun i ω ↦ (U i ω, V i ω)) W]
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Averaging conditional mutual information over a mixture `μ.bind Q` when the conditioning
variable exposes the mixture index `i`. -/
theorem condMutualInfoRVBits_bind_right {ι Ω α β γ : Type*}
    [Fintype ι] [Fintype α] [Fintype β] [Fintype γ] (μ : PMF ι) (Q : ι → PMF Ω)
    (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    condMutualInfoRVBits (μ.bind fun i ↦ (Q i).map fun ω ↦ (i, ω))
      (fun p ↦ U p.2) (fun p ↦ V p.2) (fun p ↦ (p.1, W p.2)) =
      ∑ i : ι, (μ i).toReal * condMutualInfoRVBits (Q i) U V W :=
  condMutualInfoRVBits_bind_right_dep μ Q (fun _ ↦ U) (fun _ ↦ V) (fun _ ↦ W)

/-! ### Direct sum for `Fin n` product coordinates -/

private theorem condMutualInfoRVBits_pi_prefix
    {Ω α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] {n : ℕ}
    (P : PMF Ω) (T : Ω → β) (Z : Ω → Fin n → α) (W : Ω → γ) :
    condMutualInfoRVBits P T Z W =
      ∑ k : Fin n, condMutualInfoRVBits P T (fun ω ↦ Z ω k)
        (fun ω ↦ ((fun j : Fin k.1 ↦ Z ω ⟨j.1, by omega⟩), W ω)) := by
  induction n generalizing γ with
  | zero =>
    have : Subsingleton (Fin 0 → α) := ⟨fun f g ↦ funext fun i ↦ Fin.elim0 i⟩
    simp [condMutualInfoRVBits_of_subsingleton_right]
  | succ n ih =>
    let Zinit : Ω → Fin n → α := fun ω j ↦ Z ω j.castSucc
    let Zlast : Ω → α := fun ω ↦ Z ω (Fin.last n)
    let e : (Fin (n + 1) → α) ≃ (Fin n → α) × α :=
      { toFun := fun f ↦ (fun j ↦ f j.castSucc, f (Fin.last n)), invFun := fun p ↦ Fin.snoc p.1 p.2,
        left_inv := fun f ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp,
        right_inv := fun ⟨f, a⟩ ↦ by ext <;> simp }
    have hsplit : condMutualInfoRVBits P T Z W =
        condMutualInfoRVBits P T Zinit W +
          condMutualInfoRVBits P T Zlast (fun ω ↦ (Zinit ω, W ω)) := by
      have he := condMutualInfoRVBits_comp_equiv_snd P e T Z W
      rw [← he]; exact condMutualInfoRVBits_prod_right P T Zinit Zlast W
    rw [hsplit, ih Zinit W, Fin.sum_univ_castSucc]
    congr 1

private theorem condMutualInfoRVBits_pi_suffix
    {Ω α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] {n : ℕ}
    (P : PMF Ω) (T : Ω → β) (Z : Ω → Fin n → α) (W : Ω → γ) :
    condMutualInfoRVBits P T Z W =
      ∑ k : Fin n, condMutualInfoRVBits P T (fun ω ↦ Z ω k)
        (fun ω ↦ ((fun j : Fin (n - (k.1 + 1)) ↦ Z ω ⟨k.1 + 1 + j.1, by omega⟩), W ω)) := by
  induction n generalizing γ with
  | zero =>
    have : Subsingleton (Fin 0 → α) := ⟨fun f g ↦ funext fun i ↦ Fin.elim0 i⟩
    simp [condMutualInfoRVBits_of_subsingleton_right]
  | succ n ih =>
    let Zhead : Ω → α := fun ω ↦ Z ω 0
    let Ztail : Ω → Fin n → α := fun ω j ↦ Z ω j.succ
    let e : (Fin (n + 1) → α) ≃ (Fin n → α) × α :=
      { toFun := fun f ↦ (fun j ↦ f j.succ, f 0), invFun := fun p ↦ Fin.cons p.2 p.1,
        left_inv := fun f ↦ by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp,
        right_inv := fun ⟨f, a⟩ ↦ by ext <;> simp }
    have hsplit : condMutualInfoRVBits P T Z W =
        condMutualInfoRVBits P T Ztail W +
          condMutualInfoRVBits P T Zhead (fun ω ↦ (Ztail ω, W ω)) := by
      have he := condMutualInfoRVBits_comp_equiv_snd P e T Z W
      rw [← he]; exact condMutualInfoRVBits_prod_right P T Ztail Zhead W
    rw [hsplit, ih Ztail W, Fin.sum_univ_succ, add_comm]
    congr 1
    · have hk0 : n = n + 1 - ((0 : Fin (n + 1)).1 + 1) := by simp
      let eFin0 : Fin n ≃ Fin (n + 1 - ((0 : Fin (n + 1)).1 + 1)) :=
        { toFun := Fin.cast hk0, invFun := Fin.cast hk0.symm,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      let e0 : (Fin n → α) × γ ≃ (Fin (n + 1 - ((0 : Fin (n + 1)).1 + 1)) → α) × γ :=
        Equiv.prodCongr (Equiv.piCongrLeft (fun _ ↦ α) eFin0) (Equiv.refl γ)
      have he0 := condMutualInfoRVBits_comp_equiv_right P e0 T Zhead (fun ω ↦ (Ztail ω, W ω))
      rw [← he0]
      refine congrArg (condMutualInfoRVBits P T Zhead) ?_
      refine funext fun ω ↦ Prod.ext (funext fun j ↦ ?_) rfl
      have hj : (eFin0.symm j).1 = j.1 := rfl
      exact congrArg (Z ω) (Fin.ext (by
        dsimp only [Function.comp_apply]; rw [Fin.val_succ, hj]; exact Nat.add_comm j.1 1))
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : n - (k.1 + 1) = n + 1 - (k.succ.1 + 1) := by
        have := k.2; simp only [Fin.val_succ]; omega
      let eFink : Fin (n - (k.1 + 1)) ≃ Fin (n + 1 - (k.succ.1 + 1)) :=
        { toFun := Fin.cast hk, invFun := Fin.cast hk.symm,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      let ek : (Fin (n - (k.1 + 1)) → α) × γ ≃
          (Fin (n + 1 - (k.succ.1 + 1)) → α) × γ :=
        Equiv.prodCongr (Equiv.piCongrLeft (fun _ ↦ α) eFink) (Equiv.refl γ)
      have hek := condMutualInfoRVBits_comp_equiv_right P ek T (fun ω ↦ Ztail ω k)
        (fun ω ↦ ((fun j : Fin (n - (k.1 + 1)) ↦ Ztail ω ⟨k.1 + 1 + j.1, by omega⟩), W ω))
      rw [← hek]
      refine congrArg (condMutualInfoRVBits P T (fun ω ↦ Z ω k.succ)) ?_
      refine funext fun ω ↦ Prod.ext (funext fun j ↦ ?_) rfl
      dsimp only [Function.comp_apply]
      exact congrArg (Z ω) (Fin.ext (by simp [eFink, Fin.val_succ]; omega))

/-- **External direct sum** (§2.1): if coordinates $Z_0, \dots, Z_{n-1}$ satisfy
$I(Z_k; Z_{<k} \mid W) = 0$ for every $k$, then
$\sum_{k=0}^{n-1} I(T; Z_k \mid W) \le I(T; Z \mid W)$. -/
theorem sum_condMutualInfoRVBits_coord_le
    {Ω α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] {n : ℕ}
    (P : PMF Ω) (T : Ω → β) (Z : Ω → Fin n → α) (W : Ω → γ)
    (hind : ∀ k : Fin n,
      condMutualInfoRVBits P (fun ω ↦ Z ω k)
        (fun ω ↦ fun j : Fin k.1 ↦ Z ω ⟨j.1, by omega⟩) W = 0) :
    ∑ k : Fin n, condMutualInfoRVBits P T (fun ω ↦ Z ω k) W ≤ condMutualInfoRVBits P T Z W := by
  rw [condMutualInfoRVBits_pi_prefix P T Z W]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact condMutualInfoRVBits_le_of_condIndep P T (fun ω ↦ Z ω k)
    (fun ω ↦ fun j : Fin k.1 ↦ Z ω ⟨j.1, by omega⟩) W (hind k)

/-- Product `PMF` over a finite tuple `Fin n → α`. -/
def pmfPi {n : ℕ} {α : Type*} (D : Fin n → PMF α) : PMF (Fin n → α) :=
  match n with
  | 0 => PMF.pure Fin.elim0
  | _ + 1 => (D 0).bind fun a ↦ (pmfPi (fun i ↦ D i.succ)).map (Fin.cons a)

/-- Pointwise formula for `pmfPi`: `pmfPi D x = ∏ i : Fin n, D i (x i)`. -/
@[simp]
lemma pmfPi_apply {n : ℕ} {α : Type*} (D : Fin n → PMF α) (x : Fin n → α) :
    pmfPi D x = ∏ i : Fin n, D i (x i) := by
  classical
  induction n with
  | zero =>
    have hx : x = Fin.elim0 := funext fun i ↦ Fin.elim0 i; subst hx; simp [pmfPi]
  | succ n ih =>
    simp only [pmfPi, PMF.bind_apply, PMF.map_apply]
    rw [tsum_eq_single (x 0)]
    · rw [tsum_eq_single (Fin.tail x)]
      · simp only [Fin.cons_self_tail, ↓reduceIte, ih, Fin.prod_univ_succ]; rfl
      · intro y hy
        have hne : x ≠ Fin.cons (x 0) y := fun h ↦ by
          apply hy; ext i; simpa [Fin.tail] using (congrFun h i.succ).symm
        simp [hne]
    · intro a ha
      rw [mul_eq_zero]; right; rw [tsum_eq_zero_iff]; intro y
      simp only [ite_eq_right_iff]; intro h
      exact absurd (by simpa using (congrFun h 0).symm) ha

private lemma pmfProd_map_pair_apply {Ω₁ Ω₂ α β : Type*}
    (P₁ : PMF Ω₁) (P₂ : PMF Ω₂) (f : Ω₁ → α) (g : Ω₂ → β) (a : α) (b : β) :
    ((pmfProd P₁ P₂).map fun ω ↦ (f ω.1, g ω.2)) (a, b) = (P₁.map f) a * (P₂.map g) b := by
  classical
  simp only [PMF.map_apply]
  rw [tsum_prod']
  simp_rw [pmfProd_apply]
  have hsplit : ∀ ω₁ ω₂,
      (if (a, b) = (f ω₁, g ω₂) then P₁ ω₁ * P₂ ω₂ else 0) =
        (if a = f ω₁ then P₁ ω₁ else 0) * (if b = g ω₂ then P₂ ω₂ else 0) := by
    intro ω₁ ω₂; by_cases ha : a = f ω₁ <;> by_cases hb : b = g ω₂ <;> simp [ha, hb]
  simp_rw [hsplit, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

private lemma pmf_map_equiv_apply {Ω α β : Type*} (P : PMF Ω) (e : α ≃ β) (f : Ω → α) (a : α) :
    (P.map (e ∘ f)) (e a) = (P.map f) a := by
  classical
  rw [PMF.map_apply, PMF.map_apply]
  exact tsum_congr fun ω ↦ by simp [e.apply_eq_iff_eq]

private lemma condMutualInfoRVBits_pmfProd_split
    {Ω₁ Ω₂ α β γ₁ γ₂ : Type*} [Fintype α] [Fintype β] [Fintype γ₁] [Fintype γ₂]
    (P₁ : PMF Ω₁) (P₂ : PMF Ω₂)
    (u : Ω₁ → α) (v : Ω₂ → β) (w₁ : Ω₁ → γ₁) (w₂ : Ω₂ → γ₂) :
    condMutualInfoRVBits (pmfProd P₁ P₂)
      (fun ω ↦ u ω.1) (fun ω ↦ v ω.2) (fun ω ↦ (w₁ ω.1, w₂ ω.2)) = 0 := by
  rw [condMutualInfoRVBits_eq_zero_iff]
  intro x y ⟨c₁, c₂⟩
  have h12 := pmfProd_map_pair_apply P₁ P₂ (fun ω₁ ↦ (u ω₁, w₁ ω₁)) (fun ω₂ ↦ (v ω₂, w₂ ω₂))
    (x, c₁) (y, c₂)
  have hw := pmfProd_map_pair_apply P₁ P₂ w₁ w₂ c₁ c₂
  have huw := pmfProd_map_pair_apply P₁ P₂ (fun ω₁ ↦ (u ω₁, w₁ ω₁)) w₂ (x, c₁) c₂
  have hvw := pmfProd_map_pair_apply P₁ P₂ w₁ (fun ω₂ ↦ (v ω₂, w₂ ω₂)) c₁ (y, c₂)
  let e12 : (α × γ₁) × (β × γ₂) ≃ α × β × γ₁ × γ₂ :=
    { toFun := fun p ↦ (p.1.1, p.2.1, p.1.2, p.2.2),
      invFun := fun p ↦ ((p.1, p.2.2.1), (p.2.1, p.2.2.2)),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let euw : (α × γ₁) × γ₂ ≃ α × γ₁ × γ₂ :=
    { toFun := fun p ↦ (p.1.1, p.1.2, p.2), invFun := fun p ↦ ((p.1, p.2.1), p.2.2),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let evw : γ₁ × (β × γ₂) ≃ β × γ₁ × γ₂ :=
    { toFun := fun p ↦ (p.2.1, p.1, p.2.2), invFun := fun p ↦ (p.2.1, p.1, p.2.2),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hmap12 := pmf_map_equiv_apply (pmfProd P₁ P₂) e12
    (fun ω ↦ ((u ω.1, w₁ ω.1), (v ω.2, w₂ ω.2))) ((x, c₁), (y, c₂))
  have hmapuw := pmf_map_equiv_apply (pmfProd P₁ P₂) euw
    (fun ω ↦ ((u ω.1, w₁ ω.1), w₂ ω.2)) ((x, c₁), c₂)
  have hmapvw := pmf_map_equiv_apply (pmfProd P₁ P₂) evw
    (fun ω ↦ (w₁ ω.1, (v ω.2, w₂ ω.2))) (c₁, (y, c₂))
  change ((pmfProd P₁ P₂).map fun ω ↦ (u ω.1, v ω.2, w₁ ω.1, w₂ ω.2)) (x, y, c₁, c₂) = _ at hmap12
  change ((pmfProd P₁ P₂).map fun ω ↦ (u ω.1, w₁ ω.1, w₂ ω.2)) (x, c₁, c₂) = _ at hmapuw
  change ((pmfProd P₁ P₂).map fun ω ↦ (v ω.2, w₁ ω.1, w₂ ω.2)) (y, c₁, c₂) = _ at hmapvw
  rw [hmap12, hmapuw, hmapvw, h12, hw, huw, hvw]
  ring

private lemma pmfPi_split_at {m : ℕ} {α : Type*} (D : Fin (m + 1) → PMF α) (i : Fin (m + 1)) :
    pmfPi D =
      (pmfProd (D i) (pmfPi fun j : Fin m ↦ D (i.succAbove j))).map
        (fun p ↦ @Fin.insertNth m (fun _ ↦ α) i p.1 p.2) := by
  classical
  ext f
  rw [PMF.map_apply, pmfPi_apply, tsum_eq_single (f i, fun j ↦ f (i.succAbove j))]
  · have hcons : @Fin.insertNth m (fun _ ↦ α) i (f i) (fun j ↦ f (i.succAbove j)) = f := by
      ext k; exact Fin.succAboveCases i (by simp) (fun j ↦ by simp) k
    simp only [hcons, ↓reduceIte, pmfProd_apply, pmfPi_apply]
    rw [Fin.prod_univ_succAbove (fun k ↦ D k (f k)) i]
  · rintro ⟨a, g⟩ hne
    have hne' : f ≠ @Fin.insertNth m (fun _ ↦ α) i a g := fun h ↦ by
      apply hne; subst h; ext <;> simp
    simp [hne']

private def splitJointPMF {X Y Z : Type*} {m : ℕ}
    (prot : RandCommProtocol (Fin (m + 1) → X) (Fin (m + 1) → Y) Z)
    (D : Fin (m + 1) → PMF (X × Y)) (i : Fin (m + 1)) :
    PMF ((X × Y) × ((Fin m → X × Y) × (Fin prot.nPub × Fin prot.nAlice × Fin prot.nBob))) :=
  pmfProd (D i) (pmfProd (pmfPi fun j : Fin m ↦ D (i.succAbove j)) prot.coinPMF)

private def splitJointMap {X Y Z : Type*} {m : ℕ}
    (prot : RandCommProtocol (Fin (m + 1) → X) (Fin (m + 1) → Y) Z) (i : Fin (m + 1)) :
    (X × Y) × ((Fin m → X × Y) × (Fin prot.nPub × Fin prot.nAlice × Fin prot.nBob)) →
      ((Fin (m + 1) → X) × (Fin (m + 1) → Y)) ×
        (Fin prot.nPub × Fin prot.nAlice × Fin prot.nBob) :=
  fun p ↦ let f := @Fin.insertNth m (fun _ ↦ X × Y) i p.1 p.2.1
    ((fun k ↦ (f k).1, fun k ↦ (f k).2), p.2.2)

private lemma pmfPi_joint_split_at {X Y Z : Type*} {m : ℕ}
    (prot : RandCommProtocol (Fin (m + 1) → X) (Fin (m + 1) → Y) Z)
    (D : Fin (m + 1) → PMF (X × Y)) (i : Fin (m + 1)) :
    let Dprod := (pmfPi D).map fun f ↦ (fun k ↦ (f k).1, fun k ↦ (f k).2)
    (splitJointPMF prot D i).map (splitJointMap prot i) = prot.jointPMF Dprod := by
  classical
  intro Dprod
  let e : (X × Y) × (Fin m → X × Y) ≃ (Fin (m + 1) → X × Y) :=
    { toFun := fun p ↦ @Fin.insertNth m (fun _ ↦ X × Y) i p.1 p.2
      invFun := fun f ↦ (f i, fun j ↦ f (i.succAbove j))
      left_inv := fun ⟨a, g⟩ ↦ by ext <;> simp
      right_inv := fun f ↦ funext fun k ↦
        Fin.succAboveCases i (by simp) (fun j ↦ by simp) k }
  have hpi : pmfPi D =
      (pmfProd (D i) (pmfPi fun j : Fin m ↦ D (i.succAbove j))).map e :=
    pmfPi_split_at D i
  ext ⟨⟨x, y⟩, c⟩
  have hD : Dprod (x, y) =
      (pmfProd (D i) (pmfPi fun j : Fin m ↦ D (i.succAbove j))) (e.symm (fun k ↦ (x k, y k))) := by
    dsimp only [Dprod]
    rw [hpi, PMF.map_apply, tsum_eq_single (fun k ↦ (x k, y k))]
    · rw [PMF.map_apply, tsum_eq_single (e.symm (fun k ↦ (x k, y k)))]
      · simp [e.apply_symm_apply]
      · intro p hp
        have hne : (fun k ↦ (x k, y k)) ≠ e p := fun h ↦ hp (by rw [h, e.symm_apply_apply])
        simp [hne]
    · intro f hf
      have hne : (x, y) ≠ (fun k ↦ (f k).1, fun k ↦ (f k).2) := fun h ↦ by
        apply hf; ext k
        · exact (congrFun (congrArg Prod.fst h) k).symm
        · exact (congrFun (congrArg Prod.snd h) k).symm
      simp [hne]
  rw [RandCommProtocol.jointPMF_eq, pmfProd_apply, hD, PMF.map_apply,
    tsum_eq_single ((e.symm (fun k ↦ (x k, y k))).1, ((e.symm (fun k ↦ (x k, y k))).2, c))]
  · have hφ : splitJointMap prot i
        ((e.symm (fun k ↦ (x k, y k))).1, ((e.symm (fun k ↦ (x k, y k))).2, c)) =
        ((x, y), c) := by
      dsimp only [splitJointMap]
      change ((fun k ↦ (e (e.symm (fun k ↦ (x k, y k))) k).1,
        fun k ↦ (e (e.symm (fun k ↦ (x k, y k))) k).2), c) = ((x, y), c)
      simp [e.apply_symm_apply]
    simp only [splitJointPMF, hφ, ↓reduceIte]
    rw [pmfProd_apply, pmfProd_apply, pmfProd_apply, mul_assoc]
  · rintro ⟨q₁, q₂, c'⟩ hne
    have hne' : ((x, y), c) ≠ splitJointMap prot i (q₁, q₂, c') := fun h ↦ by
      apply hne
      rcases Prod.mk.inj h with ⟨hxy, hc⟩
      have hq : (q₁, q₂) = e.symm (fun k ↦ (x k, y k)) := by
        apply e.injective
        rw [e.apply_symm_apply]
        ext k
        · exact (congrFun (congrArg Prod.fst hxy) k).symm
        · exact (congrFun (congrArg Prod.snd hxy) k).symm
      have hq' := Prod.mk.inj hq
      exact Prod.ext hq'.1 (Prod.ext hq'.2 hc.symm)
    simp [hne']

private lemma internalIC_prod_coord_indep_X {X Y Z : Type*} [Fintype X] [Fintype Y] {n : ℕ}
    (prot : RandCommProtocol (Fin n → X) (Fin n → Y) Z) (D : Fin n → PMF (X × Y))
    (i : Fin n) :
    let Dprod := (pmfPi D).map fun f ↦ (fun k ↦ (f k).1, fun k ↦ (f k).2)
    let P := prot.jointPMF Dprod
    condMutualInfoRVBits P (fun ω ↦ ω.1.1 i)
      (fun ω ↦ fun j : Fin i.1 ↦ ω.1.2 ⟨j.1, by omega⟩)
      (fun ω ↦ (fun j : Fin i.1 ↦ ω.1.1 ⟨j.1, by omega⟩,
                fun j : Fin (n - i.1) ↦ ω.1.2 ⟨i.1 + j.1, by omega⟩, ω.2.1)) = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.2; omega⟩
  subst hm
  intro Dprod P
  let Psplit := splitJointPMF prot D i
  let φ := splitJointMap prot i
  have hmap : Psplit.map φ = P := pmfPi_joint_split_at prot D i
  let w₁ : X × Y → Y := fun xy ↦ xy.2
  let w₂ : (Fin m → X × Y) × (Fin prot.nPub × Fin prot.nAlice × Fin prot.nBob) →
      (Fin i.1 → X) × (Fin (m - i.1) → Y) × Fin prot.nPub :=
    fun q ↦ (fun j ↦ (q.1 ⟨j.1, by omega⟩).1, fun j ↦ (q.1 ⟨i.1 + j.1, by omega⟩).2, q.2.1)
  let v : (Fin m → X × Y) × (Fin prot.nPub × Fin prot.nAlice × Fin prot.nBob) → Fin i.1 → Y :=
    fun q j ↦ (q.1 ⟨j.1, by omega⟩).2
  have hsplit0 := condMutualInfoRVBits_pmfProd_split (D i)
    (pmfProd (pmfPi fun j : Fin m ↦ D (i.succAbove j)) prot.coinPMF)
    (fun xy ↦ xy.1) v w₁ w₂
  let eW : Y × ((Fin i.1 → X) × (Fin (m - i.1) → Y) × Fin prot.nPub) ≃
      (Fin i.1 → X) × (Fin (m + 1 - i.1) → Y) × Fin prot.nPub :=
    { toFun := fun p ↦ (p.2.1,
        (Fin.cons p.1 p.2.2.1) ∘ Fin.cast (by have := i.2; omega), p.2.2.2)
      invFun := fun p ↦ (p.2.1 ⟨0, by have := i.2; omega⟩,
        (p.1, fun j ↦ p.2.1 ⟨j.1 + 1, by omega⟩, p.2.2))
      left_inv := fun ⟨y, xlt, ygt, r⟩ ↦ by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun j ↦ ?_) rfl))
        exact Fin.cons_succ (α := fun _ ↦ Y) y ygt j
      right_inv := fun ⟨xlt, yge, r⟩ ↦ by
        refine Prod.ext rfl (Prod.ext (funext fun j ↦ ?_) rfl)
        by_cases hj : j.1 = 0
        · have hj0 : (Fin.cast (by have := i.2; omega) j : Fin ((m - i.1) + 1)) = 0 :=
            Fin.ext (by simp [hj])
          have hjeq : (⟨0, by have := i.2; omega⟩ : Fin (m + 1 - i.1)) = j := Fin.ext (by simp [hj])
          simp only [Function.comp_apply, hj0, Fin.cons_zero, hjeq]
        · rcases Nat.exists_eq_succ_of_ne_zero hj with ⟨k, hk⟩
          have hj' : (Fin.cast (by have := i.2; omega) j : Fin ((m - i.1) + 1)) =
              (⟨k, by omega⟩ : Fin (m - i.1)).succ := Fin.ext (by simp [hk])
          simp only [Function.comp_apply, hj', Fin.cons_succ]
          exact congrArg yge (Fin.ext (by simp [hk])) }
  have hsplit1 : condMutualInfoRVBits Psplit (fun p ↦ p.1.1) (fun p ↦ v p.2)
      (fun p ↦ eW (w₁ p.1, w₂ p.2)) = 0 := by
    have he := condMutualInfoRVBits_comp_equiv_right Psplit eW
      (fun p ↦ p.1.1) (fun p ↦ v p.2) (fun p ↦ (w₁ p.1, w₂ p.2))
    change condMutualInfoRVBits Psplit (fun p ↦ p.1.1) (fun p ↦ v p.2)
      (fun p ↦ eW (w₁ p.1, w₂ p.2)) = _ at he
    rw [he]; exact hsplit0
  rw [← hmap, condMutualInfoRVBits_map]
  have hU : ((fun ω ↦ ω.1.1 i) ∘ φ) = (fun p ↦ p.1.1) := by
    ext p; simp [φ, splitJointMap, Fin.insertNth_apply_same]
  have hV : ((fun ω ↦ fun j : Fin i.1 ↦ ω.1.2 ⟨j.1, by omega⟩) ∘ φ) = (fun p ↦ v p.2) := by
    ext p j
    have hj : (⟨j.1, by omega⟩ : Fin (m + 1)) = i.succAbove ⟨j.1, by omega⟩ := by
      ext; simp [Fin.succAbove, Fin.lt_def, j.2]
    simp [φ, splitJointMap, v, hj, Fin.insertNth_apply_succAbove]
  have hW : ((fun ω ↦ (fun j : Fin i.1 ↦ ω.1.1 ⟨j.1, by omega⟩,
      fun j : Fin (m + 1 - i.1) ↦ ω.1.2 ⟨i.1 + j.1, by omega⟩, ω.2.1)) ∘ φ) =
      (fun p ↦ eW (w₁ p.1, w₂ p.2)) := by
    refine funext fun p ↦ Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun j ↦ ?_) rfl)
    · have hj : (⟨j.1, by omega⟩ : Fin (m + 1)) = i.succAbove ⟨j.1, by omega⟩ := by
        ext; simp [Fin.succAbove, Fin.lt_def, j.2]
      simp [φ, splitJointMap, eW, w₂, hj, Fin.insertNth_apply_succAbove]
    · by_cases hj0 : j.1 = 0
      · have hi0 : (⟨i.1 + j.1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by simp [hj0])
        have hcast0 : (Fin.cast (by have := i.2; omega) j : Fin ((m - i.1) + 1)) = 0 :=
          Fin.ext (by simp [hj0])
        simp [φ, splitJointMap, eW, w₁, hi0, hcast0, Fin.insertNth_apply_same]
      · rcases Nat.exists_eq_succ_of_ne_zero hj0 with ⟨k, hk⟩
        have hcastk : (Fin.cast (by have := i.2; omega) j : Fin ((m - i.1) + 1)) =
            (⟨k, by omega⟩ : Fin (m - i.1)).succ := Fin.ext (by simp [hk])
        have hk' : (⟨i.1 + j.1, by omega⟩ : Fin (m + 1)) =
            i.succAbove ⟨i.1 + k, by omega⟩ := by
          ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
          split_ifs with hlt <;> [omega; (simp [hk]; omega)]
        dsimp only [Function.comp_apply, eW, Equiv.coe_fn_mk]
        rw [hcastk, Fin.cons_succ]
        simp [φ, splitJointMap, w₂, hk', Fin.insertNth_apply_succAbove]
  rw [hU, hV, hW]; exact hsplit1

private lemma internalIC_prod_coord_indep_Y {X Y Z : Type*} [Fintype X] [Fintype Y] {n : ℕ}
    (prot : RandCommProtocol (Fin n → X) (Fin n → Y) Z) (D : Fin n → PMF (X × Y))
    (i : Fin n) :
    let Dprod := (pmfPi D).map fun f ↦ (fun k ↦ (f k).1, fun k ↦ (f k).2)
    let P := prot.jointPMF Dprod
    condMutualInfoRVBits P (fun ω ↦ ω.1.2 i)
      (fun ω ↦ fun j : Fin (n - (i.1 + 1)) ↦ ω.1.1 ⟨i.1 + 1 + j.1, by omega⟩)
      (fun ω ↦ (fun j : Fin (i.1 + 1) ↦ ω.1.1 ⟨j.1, by omega⟩,
                fun j : Fin (n - (i.1 + 1)) ↦ ω.1.2 ⟨i.1 + 1 + j.1, by omega⟩, ω.2.1)) = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.2; omega⟩
  subst hm
  intro Dprod P
  let Psplit := splitJointPMF prot D i
  let φ := splitJointMap prot i
  have hmap : Psplit.map φ = P := pmfPi_joint_split_at prot D i
  let w₁ : X × Y → X := fun xy ↦ xy.1
  let w₂ : (Fin m → X × Y) × (Fin prot.nPub × Fin prot.nAlice × Fin prot.nBob) →
      (Fin i.1 → X) × (Fin (m + 1 - (i.1 + 1)) → Y) × Fin prot.nPub :=
    fun q ↦ (fun j ↦ (q.1 ⟨j.1, by omega⟩).1, fun j ↦ (q.1 ⟨i.1 + j.1, by omega⟩).2, q.2.1)
  let v : (Fin m → X × Y) × (Fin prot.nPub × Fin prot.nAlice × Fin prot.nBob) →
      Fin (m + 1 - (i.1 + 1)) → X :=
    fun q j ↦ (q.1 ⟨i.1 + j.1, by omega⟩).1
  have hsplit0 := condMutualInfoRVBits_pmfProd_split (D i)
    (pmfProd (pmfPi fun j : Fin m ↦ D (i.succAbove j)) prot.coinPMF)
    (fun xy ↦ xy.2) v w₁ w₂
  let eW : X × ((Fin i.1 → X) × (Fin (m + 1 - (i.1 + 1)) → Y) × Fin prot.nPub) ≃
      (Fin (i.1 + 1) → X) × (Fin (m + 1 - (i.1 + 1)) → Y) × Fin prot.nPub :=
    { toFun := fun p ↦ (Fin.snoc p.2.1 p.1, p.2.2.1, p.2.2.2)
      invFun := fun p ↦ (p.1 (Fin.last i.1), (Fin.init p.1, p.2.1, p.2.2))
      left_inv := fun ⟨x, xlt, ygt, r⟩ ↦
        Prod.ext (by simp) (Prod.ext (funext fun k ↦ by simp) rfl)
      right_inv := fun ⟨xle, ygt, r⟩ ↦ by
        refine Prod.ext (funext fun j ↦ ?_) rfl
        refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> [simp; simp [Fin.init]] }
  have hsplit1 : condMutualInfoRVBits Psplit (fun p ↦ p.1.2) (fun p ↦ v p.2)
      (fun p ↦ eW (w₁ p.1, w₂ p.2)) = 0 := by
    have he := condMutualInfoRVBits_comp_equiv_right Psplit eW
      (fun p ↦ p.1.2) (fun p ↦ v p.2) (fun p ↦ (w₁ p.1, w₂ p.2))
    change condMutualInfoRVBits Psplit (fun p ↦ p.1.2) (fun p ↦ v p.2)
      (fun p ↦ eW (w₁ p.1, w₂ p.2)) = _ at he
    rw [he]; exact hsplit0
  rw [← hmap, condMutualInfoRVBits_map]
  have hU : ((fun ω ↦ ω.1.2 i) ∘ φ) = (fun p ↦ p.1.2) := by
    ext p; simp [φ, splitJointMap, Fin.insertNth_apply_same]
  have hV : ((fun ω ↦ fun j : Fin (m + 1 - (i.1 + 1)) ↦
      ω.1.1 ⟨i.1 + 1 + j.1, by omega⟩) ∘ φ) = (fun p ↦ v p.2) := by
    ext p j
    have hj : (⟨i.1 + 1 + j.1, by omega⟩ : Fin (m + 1)) =
        i.succAbove ⟨i.1 + j.1, by omega⟩ := by
      ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split_ifs with hlt <;>
        [(simp only [Fin.val_castSucc] at *; omega); (simp only [Fin.val_succ]; omega)]
    simp [φ, splitJointMap, v, hj, Fin.insertNth_apply_succAbove]
  have hW : ((fun ω ↦ (fun j : Fin (i.1 + 1) ↦ ω.1.1 ⟨j.1, by omega⟩,
      fun j : Fin (m + 1 - (i.1 + 1)) ↦ ω.1.2 ⟨i.1 + 1 + j.1, by omega⟩, ω.2.1)) ∘ φ) =
      (fun p ↦ eW (w₁ p.1, w₂ p.2)) := by
    refine funext fun p ↦ Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun j ↦ ?_) rfl)
    · dsimp only [Function.comp_apply, eW, Equiv.coe_fn_mk]
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · simp [φ, splitJointMap, w₁]
      · have hj : (⟨k.1, by omega⟩ : Fin (m + 1)) = i.succAbove ⟨k.1, by omega⟩ := by
          ext; simp [Fin.succAbove, Fin.lt_def, k.2]
        simp [φ, splitJointMap, w₂, hj]
    · have hj : (⟨i.1 + 1 + j.1, by omega⟩ : Fin (m + 1)) =
          i.succAbove ⟨i.1 + j.1, by omega⟩ := by
        ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
        split_ifs with hlt <;>
          [(simp only [Fin.val_castSucc] at *; omega); (simp only [Fin.val_succ]; omega)]
      simp [φ, splitJointMap, eW, w₂, hj, Fin.insertNth_apply_succAbove]
  rw [hU, hV, hW]; exact hsplit1

/-- **Internal information-cost direct sum** (Lemma 9 / §4):
for a product distribution `Dprod` over `Fin n → X × Y`,
$\sum_{i=0}^{n-1} \bigl(I(\tau; X_i \mid X_{<i}, Y_{\ge i}, R^{\mathrm{pub}}) +
I(\tau; Y_i \mid X_{\le i}, Y_{>i}, R^{\mathrm{pub}})\bigr) \le IC^{D^{\mathrm{prod}}}(\Pi)$. -/
theorem sum_internalIC_coord_le_internalIC
    {X Y Z : Type*} [Fintype X] [Fintype Y] {n : ℕ}
    (prot : RandCommProtocol (Fin n → X) (Fin n → Y) Z)
    (D : Fin n → PMF (X × Y)) :
    let Dprod := (pmfPi D).map fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
    let P := prot.jointPMF Dprod
    ∑ i : Fin n,
      (condMutualInfoRVBits P prot.runTranscript (fun ω ↦ ω.1.1 i)
        (fun ω ↦ (fun j : Fin i.1 ↦ ω.1.1 ⟨j.1, by omega⟩,
                  fun j : Fin (n - i.1) ↦ ω.1.2 ⟨i.1 + j.1, by omega⟩, ω.2.1)) +
       condMutualInfoRVBits P prot.runTranscript (fun ω ↦ ω.1.2 i)
        (fun ω ↦ (fun j : Fin (i.1 + 1) ↦ ω.1.1 ⟨j.1, by omega⟩,
                  fun j : Fin (n - (i.1 + 1)) ↦ ω.1.2 ⟨i.1 + 1 + j.1, by omega⟩, ω.2.1)))
      ≤ prot.internalIC Dprod := by
  intro Dprod P
  have hX_chain := condMutualInfoRVBits_pi_prefix P prot.runTranscript
    (fun ω ↦ ω.1.1) (fun ω ↦ (ω.1.2, ω.2.1))
  have hY_chain := condMutualInfoRVBits_pi_suffix P prot.runTranscript
    (fun ω ↦ ω.1.2) (fun ω ↦ (ω.1.1, ω.2.1))
  have hX_le : ∀ i : Fin n,
      condMutualInfoRVBits P prot.runTranscript (fun ω ↦ ω.1.1 i)
        (fun ω ↦ (fun j : Fin i.1 ↦ ω.1.1 ⟨j.1, by omega⟩,
                  fun j : Fin (n - i.1) ↦ ω.1.2 ⟨i.1 + j.1, by omega⟩, ω.2.1)) ≤
      condMutualInfoRVBits P prot.runTranscript (fun ω ↦ ω.1.1 i)
        (fun ω ↦ (fun j : Fin i.1 ↦ ω.1.1 ⟨j.1, by omega⟩, (ω.1.2, ω.2.1))) := by
    intro i
    have hci := condMutualInfoRVBits_le_of_condIndep P prot.runTranscript (fun ω ↦ ω.1.1 i)
      (fun ω ↦ fun j : Fin i.1 ↦ ω.1.2 ⟨j.1, by omega⟩)
      (fun ω ↦ (fun j : Fin i.1 ↦ ω.1.1 ⟨j.1, by omega⟩,
                fun j : Fin (n - i.1) ↦ ω.1.2 ⟨i.1 + j.1, by omega⟩, ω.2.1))
      (internalIC_prod_coord_indep_X prot D i)
    refine hci.trans_eq ?_
    let e : (Fin i.1 → Y) × ((Fin i.1 → X) × (Fin (n - i.1) → Y) × Fin prot.nPub) ≃
        (Fin i.1 → X) × ((Fin n → Y) × Fin prot.nPub) :=
      { toFun := fun p ↦ (p.2.1,
          (fun k ↦ if hk : k.1 < i.1 then p.1 ⟨k.1, hk⟩
            else p.2.2.1 ⟨k.1 - i.1, by have := i.2; omega⟩, p.2.2.2))
        invFun := fun p ↦ (fun j ↦ p.2.1 ⟨j.1, by have := i.2; omega⟩,
          (p.1, fun j ↦ p.2.1 ⟨i.1 + j.1, by omega⟩, p.2.2))
        left_inv := fun ⟨ylt, xlt, yge, r⟩ ↦ by
          refine Prod.ext (funext fun k ↦ by simp [k.2])
            (Prod.ext rfl (Prod.ext (funext fun k ↦ ?_) rfl))
          have hnot : ¬ (i.1 + k.1 < i.1) := by omega
          simp [hnot]
        right_inv := fun ⟨xlt, y, r⟩ ↦ by
          refine Prod.ext rfl (Prod.ext (funext fun k ↦ ?_) rfl)
          by_cases hk : k.1 < i.1
          · simp only [hk, ↓reduceDIte]
          · simp only [hk, ↓reduceDIte]; exact congrArg y (Fin.ext (by dsimp; omega)) }
    have heq : (e ∘ fun ω : ((Fin n → X) × (Fin n → Y)) ×
          (Fin prot.nPub × Fin prot.nAlice × Fin prot.nBob) ↦
          (fun j : Fin i.1 ↦ ω.1.2 ⟨j.1, by omega⟩,
           (fun j : Fin i.1 ↦ ω.1.1 ⟨j.1, by omega⟩,
            fun j : Fin (n - i.1) ↦ ω.1.2 ⟨i.1 + j.1, by omega⟩, ω.2.1))) =
        (fun ω ↦ (fun j : Fin i.1 ↦ ω.1.1 ⟨j.1, by omega⟩, (ω.1.2, ω.2.1))) := by
      refine funext fun ω ↦ Prod.ext rfl (Prod.ext (funext fun k ↦ ?_) rfl)
      dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk]
      split_ifs with hlt
      · rfl
      · exact congrArg ω.1.2 (Fin.ext (by dsimp; omega))
    rw [← heq]
    exact (condMutualInfoRVBits_comp_equiv_right P e prot.runTranscript (fun ω ↦ ω.1.1 i) _).symm
  have hY_le : ∀ i : Fin n,
      condMutualInfoRVBits P prot.runTranscript (fun ω ↦ ω.1.2 i)
        (fun ω ↦ (fun j : Fin (i.1 + 1) ↦ ω.1.1 ⟨j.1, by omega⟩,
                  fun j : Fin (n - (i.1 + 1)) ↦ ω.1.2 ⟨i.1 + 1 + j.1, by omega⟩, ω.2.1)) ≤
      condMutualInfoRVBits P prot.runTranscript (fun ω ↦ ω.1.2 i)
        (fun ω ↦ (fun j : Fin (n - (i.1 + 1)) ↦ ω.1.2 ⟨i.1 + 1 + j.1, by omega⟩,
                  (ω.1.1, ω.2.1))) := by
    intro i
    have hci := condMutualInfoRVBits_le_of_condIndep P prot.runTranscript (fun ω ↦ ω.1.2 i)
      (fun ω ↦ fun j : Fin (n - (i.1 + 1)) ↦ ω.1.1 ⟨i.1 + 1 + j.1, by omega⟩)
      (fun ω ↦ (fun j : Fin (i.1 + 1) ↦ ω.1.1 ⟨j.1, by omega⟩,
                fun j : Fin (n - (i.1 + 1)) ↦ ω.1.2 ⟨i.1 + 1 + j.1, by omega⟩, ω.2.1))
      (internalIC_prod_coord_indep_Y prot D i)
    refine hci.trans_eq ?_
    let e : (Fin (n - (i.1 + 1)) → X) ×
        ((Fin (i.1 + 1) → X) × (Fin (n - (i.1 + 1)) → Y) × Fin prot.nPub) ≃
        (Fin (n - (i.1 + 1)) → Y) × ((Fin n → X) × Fin prot.nPub) :=
      { toFun := fun p ↦ (p.2.2.1,
          (fun k ↦ if hk : k.1 < i.1 + 1 then p.2.1 ⟨k.1, hk⟩
            else p.1 ⟨k.1 - (i.1 + 1), by have := i.2; omega⟩, p.2.2.2))
        invFun := fun p ↦ (fun j ↦ p.2.1 ⟨i.1 + 1 + j.1, by omega⟩,
          (fun j ↦ p.2.1 ⟨j.1, by have := i.2; omega⟩, p.1, p.2.2))
        left_inv := fun ⟨xgt, xle, ygt, r⟩ ↦ by
          refine Prod.ext (funext fun k ↦ ?_) (Prod.ext (funext fun k ↦ by simp [k.2]) rfl)
          have hnot : ¬ (i.1 + 1 + k.1 < i.1 + 1) := by omega
          simp [hnot]
        right_inv := fun ⟨ygt, x, r⟩ ↦ by
          refine Prod.ext rfl (Prod.ext (funext fun k ↦ ?_) rfl)
          by_cases hk : k.1 < i.1 + 1
          · simp only [hk, ↓reduceDIte]
          · simp only [hk, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega)) }
    have heq : (e ∘ fun ω : ((Fin n → X) × (Fin n → Y)) ×
          (Fin prot.nPub × Fin prot.nAlice × Fin prot.nBob) ↦
          (fun j : Fin (n - (i.1 + 1)) ↦ ω.1.1 ⟨i.1 + 1 + j.1, by omega⟩,
           (fun j : Fin (i.1 + 1) ↦ ω.1.1 ⟨j.1, by omega⟩,
            fun j : Fin (n - (i.1 + 1)) ↦ ω.1.2 ⟨i.1 + 1 + j.1, by omega⟩, ω.2.1))) =
        (fun ω ↦ (fun j : Fin (n - (i.1 + 1)) ↦ ω.1.2 ⟨i.1 + 1 + j.1, by omega⟩,
          (ω.1.1, ω.2.1))) := by
      refine funext fun ω ↦ Prod.ext rfl (Prod.ext (funext fun k ↦ ?_) rfl)
      dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk]
      split_ifs with hlt
      · rfl
      · exact congrArg ω.1.1 (Fin.ext (by dsimp; omega))
    rw [← heq]
    exact (condMutualInfoRVBits_comp_equiv_right P e prot.runTranscript (fun ω ↦ ω.1.2 i) _).symm
  rw [RandCommProtocol.internalIC_eq]
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [hX_chain]; exact Finset.sum_le_sum fun i _ ↦ hX_le i
  · rw [hY_chain]; exact Finset.sum_le_sum fun i _ ↦ hY_le i

/-! ### Internal information cost ≤ worst-case communication cost -/

private def markovProdPMF {X Y RA RB : Type*} (μ : PMF (X × Y))
    (pA : X → PMF RA) (pB : Y → PMF RB) : PMF (X × Y × RA × RB) :=
  μ.bind fun xy ↦ (pA xy.1).bind fun rA ↦ (pB xy.2).map fun rB ↦ (xy.1, xy.2, rA, rB)

@[simp]
private lemma markovProdPMF_apply {X Y RA RB : Type*} (μ : PMF (X × Y))
    (pA : X → PMF RA) (pB : Y → PMF RB) (x : X) (y : Y) (rA : RA) (rB : RB) :
    markovProdPMF μ pA pB (x, y, rA, rB) = μ (x, y) * pA x rA * pB y rB := by
  classical
  simp only [markovProdPMF, PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single (x, y)]
  · rw [tsum_eq_single rA]
    · rw [tsum_eq_single rB]
      · simp [mul_assoc]
      · intro rB' hrB'; simp [Ne.symm hrB']
    · intro rA' hrA'
      rw [mul_eq_zero]; right; rw [tsum_eq_zero_iff]; intro rB'; simp [Ne.symm hrA']
  · intro xy hxy
    rw [mul_eq_zero]; right; rw [tsum_eq_zero_iff]; intro rA'
    rw [mul_eq_zero]; right; rw [tsum_eq_zero_iff]; intro rB'
    have hne : (x, y, rA, rB) ≠ (xy.1, xy.2, rA', rB') := fun h ↦
      hxy (Prod.ext (Prod.mk.inj h).1.symm (Prod.mk.inj (Prod.mk.inj h).2).1.symm)
    simp [hne]

private lemma markovProdPMF_aliceBit_indep {X Y RA RB : Type*}
    [Fintype X] [Fintype Y] [Finite RA] [Finite RB]
    (μ : PMF (X × Y)) (pA : X → PMF RA) (pB : Y → PMF RB) (d : X × RA → Bool) :
    condMutualInfoRVBits (markovProdPMF μ pA pB)
      (fun ω ↦ d (ω.1, ω.2.2.1)) (fun ω ↦ ω.2.1) (fun ω ↦ ω.1) = 0 := by
  classical
  let _ : Fintype RA := Fintype.ofFinite RA
  let _ : Fintype RB := Fintype.ofFinite RB
  let P := markovProdPMF μ pA pB
  rw [condMutualInfoRVBits_eq_zero_iff]
  intro b y x
  let qA (x' : X) : ℝ≥0∞ := ∑ rA : RA, if d (x', rA) = b then pA x' rA else 0
  let mX (x' : X) : ℝ≥0∞ := ∑ y' : Y, μ (x', y')
  have h12 : (P.map fun ω ↦ (d (ω.1, ω.2.2.1), ω.2.1, ω.1)) (b, y, x) = μ (x, y) * qA x := by
    rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ) fun ω hω ↦ absurd (Finset.mem_univ ω) hω]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x _ (fun hx ↦ absurd (Finset.mem_univ x) hx),
      Finset.sum_eq_single y _ (fun hy ↦ absurd (Finset.mem_univ y) hy)]
    · simp only [P, markovProdPMF_apply, Prod.mk.injEq, and_true, qA]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun rA _ ↦ ?_
      by_cases hd : d (x, rA) = b
      · have hB := sum_pmf_coe_one (pB y)
        simp only [hd, ↓reduceIte]; simp_rw [← Finset.mul_sum, hB, mul_one]
      · simp [hd, Ne.symm hd]
    · intro y' _ hy'; simp [Ne.symm hy']
    · intro x' _ hx'; simp [Ne.symm hx']
  have hX : (P.map fun ω ↦ ω.1) x = mX x := by
    rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ) fun ω hω ↦ absurd (Finset.mem_univ ω) hω]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x _ (fun hx ↦ absurd (Finset.mem_univ x) hx)]
    · simp only [P, markovProdPMF_apply, ↓reduceIte, mX]
      refine Finset.sum_congr rfl fun y' _ ↦ ?_
      have hA := sum_pmf_coe_one (pA x); have hB := sum_pmf_coe_one (pB y')
      simp_rw [← Finset.mul_sum, hB, mul_one, ← Finset.mul_sum, hA, mul_one]
    · intro x' _ hx'; simp [Ne.symm hx']
  have h1X : (P.map fun ω ↦ (d (ω.1, ω.2.2.1), ω.1)) (b, x) = mX x * qA x := by
    rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ) fun ω hω ↦ absurd (Finset.mem_univ ω) hω]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x _ (fun hx ↦ absurd (Finset.mem_univ x) hx)]
    · simp only [P, markovProdPMF_apply, Prod.mk.injEq, and_true, mX, qA]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y' _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun rA _ ↦ ?_
      by_cases hd : d (x, rA) = b
      · have hB := sum_pmf_coe_one (pB y')
        simp only [hd, ↓reduceIte]; simp_rw [← Finset.mul_sum, hB, mul_one]
      · simp [hd, Ne.symm hd]
    · intro x' _ hx'; simp [Ne.symm hx']
  have h2X : (P.map fun ω ↦ (ω.2.1, ω.1)) (y, x) = μ (x, y) := by
    rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ) fun ω hω ↦ absurd (Finset.mem_univ ω) hω]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x _ (fun hx ↦ absurd (Finset.mem_univ x) hx),
      Finset.sum_eq_single y _ (fun hy ↦ absurd (Finset.mem_univ y) hy)]
    · simp only [P, markovProdPMF_apply, ↓reduceIte]
      have hA := sum_pmf_coe_one (pA x); have hB := sum_pmf_coe_one (pB y)
      simp_rw [← Finset.mul_sum, hB, mul_one, ← Finset.mul_sum, hA, mul_one]
    · intro y' _ hy'; simp [Ne.symm hy']
    · intro x' _ hx'; simp [Ne.symm hx']
  rw [h12, hX, h1X, h2X]; ring

private lemma markovProdPMF_swap_map {X Y RA RB : Type*}
    (μ : PMF (X × Y)) (pA : X → PMF RA) (pB : Y → PMF RB) :
    let e : X × Y × RA × RB ≃ Y × X × RB × RA :=
      { toFun := fun ω ↦ (ω.2.1, ω.1, ω.2.2.2, ω.2.2.1)
        invFun := fun ω ↦ (ω.2.1, ω.1, ω.2.2.2, ω.2.2.1)
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    (markovProdPMF μ pA pB).map e = markovProdPMF (μ.map Prod.swap) pB pA := by
  classical
  intro e; ext ⟨y, x, rB, rA⟩
  rw [PMF.map_apply, tsum_eq_single (x, y, rA, rB)]
  · dsimp only [e, Equiv.coe_fn_mk]; simp only [↓reduceIte, markovProdPMF_apply, pmf_map_swap_apply]
    ring
  · rintro ⟨x', y', rA', rB'⟩ hne
    have hneq : (y, x, rB, rA) ≠ e (x', y', rA', rB') := fun h ↦ by
      dsimp only [e] at h; cases h; exact hne rfl
    simp [hneq]

private lemma markovProdPMF_bobBit_indep {X Y RA RB : Type*}
    [Fintype X] [Fintype Y] [Finite RA] [Finite RB]
    (μ : PMF (X × Y)) (pA : X → PMF RA) (pB : Y → PMF RB) (d : Y × RB → Bool) :
    condMutualInfoRVBits (markovProdPMF μ pA pB)
      (fun ω ↦ d (ω.2.1, ω.2.2.2)) (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) = 0 := by
  have he := markovProdPMF_swap_map μ pA pB
  have h0 := markovProdPMF_aliceBit_indep (μ.map Prod.swap) pB pA d
  rw [← he, condMutualInfoRVBits_map] at h0
  exact h0

private lemma cond_markovProdPMF_alice {X Y RA RB : Type*}
    [Finite X] [Finite Y] [Finite RA] [Finite RB]
    (μ : PMF (X × Y)) (pA : X → PMF RA) (pB : Y → PMF RB) (d : X × RA → Bool) :
    let P := markovProdPMF μ pA pB
    let ν := P.map (fun ω ↦ d (ω.1, ω.2.2.1))
    ∃ Q : Bool → PMF (X × Y × RA × RB),
      (∀ b : Bool, ν b ≠ 0 →
        ∃ (μb : PMF (X × Y)) (pAb : X → PMF RA),
          Q b = markovProdPMF μb pAb pB ∧
          (∀ ω, Q b ω ≠ 0 → d (ω.1, ω.2.2.1) = b)) ∧
      ν.bind (fun b ↦ (Q b).map fun ω ↦ (b, ω)) =
        P.map (fun ω ↦ (d (ω.1, ω.2.2.1), ω)) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Y := Fintype.ofFinite Y
  let _ : Fintype RA := Fintype.ofFinite RA; let _ : Fintype RB := Fintype.ofFinite RB
  intro P ν
  let qA (x : X) (b : Bool) : ℝ≥0∞ := ∑ rA : RA, if d (x, rA) = b then pA x rA else 0
  let Z (b : Bool) : ℝ≥0∞ := ∑ xy : X × Y, μ xy * qA xy.1 b
  have hν : ∀ b : Bool, ν b = Z b := by
    intro b
    rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ) fun ω hω ↦ absurd (Finset.mem_univ ω) hω]
    simp only [Fintype.sum_prod_type, P, markovProdPMF_apply, Z, qA]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun rA _ ↦ ?_
    by_cases hd : d (x, rA) = b
    · have hB := sum_pmf_coe_one (pB y)
      simp only [hd, ↓reduceIte]; simp_rw [← Finset.mul_sum, hB, mul_one]
    · simp [hd, Ne.symm hd]
  have hqA_le : ∀ x b, qA x b ≤ 1 := fun x b ↦
    calc qA x b ≤ ∑ rA : RA, pA x rA := Finset.sum_le_sum fun rA _ ↦ by split_ifs <;> simp
      _ = 1 := sum_pmf_coe_one (pA x)
  have hZ_le : ∀ b, Z b ≤ 1 := fun b ↦ by rw [← hν b]; exact PMF.coe_le_one ν b
  let μbFn (b : Bool) (hb : Z b ≠ 0) : PMF (X × Y) :=
    PMF.ofFintype (fun xy ↦ (μ xy * qA xy.1 b) / Z b) (by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
      exact ENNReal.div_self hb (ne_top_of_le_ne_top ENNReal.one_ne_top (hZ_le b)))
  let pAbFn (b : Bool) (x : X) : PMF RA :=
    if hqx : qA x b = 0 then pA x
    else PMF.ofFintype (fun rA ↦ (if d (x, rA) = b then pA x rA else 0) / qA x b) (by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
      exact ENNReal.div_self hqx (ne_top_of_le_ne_top ENNReal.one_ne_top (hqA_le x b)))
  let Q : Bool → PMF (X × Y × RA × RB) := fun b ↦
    if hb : Z b = 0 then P else markovProdPMF (μbFn b hb) (pAbFn b) pB
  refine ⟨Q, ?_, ?_⟩
  · intro b hbν
    have hb : Z b ≠ 0 := by rwa [← hν b]
    refine ⟨μbFn b hb, pAbFn b, by simp [Q, hb], ?_⟩
    rintro ⟨x, y, rA, rB⟩ hQ
    simp only [Q, hb, ↓reduceDIte, markovProdPMF_apply] at hQ
    have hμ0 : (μbFn b hb (x, y)) ≠ 0 := fun h ↦ by simp [h] at hQ
    have hqA0 : qA x b ≠ 0 := fun h0 ↦ hμ0 (by simp [μbFn, h0])
    have hpA0 : pAbFn b x rA ≠ 0 := fun h ↦ by simp [h] at hQ
    simp only [pAbFn, hqA0, ↓reduceDIte, PMF.ofFintype_apply] at hpA0
    by_contra hne; simp [hne] at hpA0
  · ext ⟨b, ⟨x, y, rA, rB⟩⟩
    rw [bind_map_pair_apply]
    by_cases hν0 : ν b = 0
    · have hlhs : ν b * Q b (x, y, rA, rB) = 0 := by simp [hν0]
      have hle : (P.map fun ω ↦ (d (ω.1, ω.2.2.1), ω)) (b, (x, y, rA, rB)) ≤ ν b := by
        rw [PMF.map_apply, PMF.map_apply]
        refine tsum_le_tsum fun ω ↦ ?_
        by_cases h1 : (b, (x, y, rA, rB)) = (d (ω.1, ω.2.2.1), ω)
        · rcases Prod.mk.inj h1 with ⟨hb', rfl⟩; simp [hb']
        · simp [h1]
      rw [hlhs]
      exact (le_antisymm (hle.trans (le_of_eq hν0)) bot_le).symm
    · have hb : Z b ≠ 0 := by rwa [← hν b]
      have hZtop : Z b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hZ_le b)
      have hQeq : ν b * Q b (x, y, rA, rB) =
          if d (x, rA) = b then P (x, y, rA, rB) else 0 := by
        simp only [Q, hb, ↓reduceDIte, markovProdPMF_apply, μbFn, PMF.ofFintype_apply, hν b]
        by_cases hq0 : qA x b = 0
        · have hterm0 : (if d (x, rA) = b then pA x rA else 0) = 0 :=
            le_antisymm ((Finset.single_le_sum (f := fun r ↦ if d (x, r) = b then pA x r else 0)
              (fun _ _ ↦ bot_le) (Finset.mem_univ rA)).trans (le_of_eq hq0)) bot_le
          simp only [hq0, mul_zero, ENNReal.zero_div, zero_mul]
          by_cases hd : d (x, rA) = b
          · simp [hd] at hterm0; simp [P, markovProdPMF_apply, hd, hterm0]
          · simp [hd]
        · have hqtop : qA x b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hqA_le x b)
          simp only [pAbFn, hq0, ↓reduceDIte, PMF.ofFintype_apply]
          by_cases hd : d (x, rA) = b
          · simp only [hd, ↓reduceIte]
            calc Z b * (μ (x, y) * qA x b / Z b * (pA x rA / qA x b) * pB y rB)
                = (Z b * ((μ (x, y) * qA x b) / Z b)) * (pA x rA / qA x b) * pB y rB := by ring
              _ = (μ (x, y) * qA x b) * (pA x rA / qA x b) * pB y rB := by
                    rw [ENNReal.mul_div_cancel hb hZtop]
              _ = μ (x, y) * (qA x b * (pA x rA / qA x b)) * pB y rB := by ring
              _ = μ (x, y) * pA x rA * pB y rB := by rw [ENNReal.mul_div_cancel hq0 hqtop]
              _ = P (x, y, rA, rB) := (markovProdPMF_apply μ pA pB x y rA rB).symm
          · simp [hd]
      rw [hQeq, PMF.map_apply, tsum_eq_single (x, y, rA, rB)]
      · by_cases hd : d (x, rA) = b <;> simp [hd, Ne.symm]
      · intro ω hω; simp [show (b, (x, y, rA, rB)) ≠ (d (ω.1, ω.2.2.1), ω) from
          fun h ↦ hω (Prod.mk.inj h).2.symm]

private lemma cond_markovProdPMF_bob {X Y RA RB : Type*}
    [Finite X] [Finite Y] [Finite RA] [Finite RB]
    (μ : PMF (X × Y)) (pA : X → PMF RA) (pB : Y → PMF RB) (d : Y × RB → Bool) :
    let P := markovProdPMF μ pA pB
    let ν := P.map (fun ω ↦ d (ω.2.1, ω.2.2.2))
    ∃ Q : Bool → PMF (X × Y × RA × RB),
      (∀ b : Bool, ν b ≠ 0 →
        ∃ (μb : PMF (X × Y)) (pBb : Y → PMF RB),
          Q b = markovProdPMF μb pA pBb ∧
          (∀ ω, Q b ω ≠ 0 → d (ω.2.1, ω.2.2.2) = b)) ∧
      ν.bind (fun b ↦ (Q b).map fun ω ↦ (b, ω)) =
        P.map (fun ω ↦ (d (ω.2.1, ω.2.2.2), ω)) := by
  let e : X × Y × RA × RB ≃ Y × X × RB × RA :=
    { toFun := fun ω ↦ (ω.2.1, ω.1, ω.2.2.2, ω.2.2.1)
      invFun := fun ω ↦ (ω.2.1, ω.1, ω.2.2.2, ω.2.2.1)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have he := markovProdPMF_swap_map μ pA pB
  obtain ⟨Q', hQ'1, hQ'2⟩ := cond_markovProdPMF_alice (μ.map Prod.swap) pB pA d
  refine ⟨fun b ↦ (Q' b).map e.symm, ?_, ?_⟩
  · intro b hbν
    have hbν' : ((markovProdPMF (μ.map Prod.swap) pB pA).map fun ω ↦ d (ω.1, ω.2.2.1)) b ≠ 0 := by
      rw [← he, PMF.map_comp]; exact hbν
    obtain ⟨μb', pBb, hQb, hsupp⟩ := hQ'1 b hbν'
    refine ⟨μb'.map Prod.swap, pBb, ?_, ?_⟩
    · ext ⟨x, y, rA, rB⟩
      rw [PMF.map_apply, tsum_eq_single (y, x, rB, rA)]
      · simp only [e, Equiv.coe_fn_symm_mk, ↓reduceIte, hQb, markovProdPMF_apply,
          pmf_map_swap_apply]; ring
      · rintro ⟨y', x', rB', rA'⟩ hne
        have hneq : (x, y, rA, rB) ≠ e.symm (y', x', rB', rA') := fun h ↦ by
          dsimp only [e] at h; cases h; exact hne rfl
        simp [hneq]
    · intro ω hω
      rw [PMF.map_apply, tsum_eq_single (e ω)] at hω
      · simp only [Equiv.symm_apply_apply, ↓reduceIte] at hω; exact hsupp (e ω) hω
      · intro ω' hω'; simp [show ω ≠ e.symm ω' from fun h ↦ hω' (by simp [h])]
  · ext ⟨b, ω⟩
    have hνeq : (markovProdPMF μ pA pB).map (fun ω ↦ d (ω.2.1, ω.2.2.2)) =
        (markovProdPMF (μ.map Prod.swap) pB pA).map (fun ω ↦ d (ω.1, ω.2.2.1)) := by
      rw [← he, PMF.map_comp]; rfl
    have hQmap : ((Q' b).map e.symm) ω = Q' b (e ω) := by
      rw [PMF.map_apply, tsum_eq_single (e ω)]
      · simp
      · intro ω' hω'; simp [show ω ≠ e.symm ω' from fun h ↦ hω' (by simp [h])]
    have hL : ((markovProdPMF μ pA pB).map (fun ω ↦ d (ω.2.1, ω.2.2.2))).bind
        (fun b ↦ ((Q' b).map e.symm).map fun ω ↦ (b, ω)) (b, ω) =
        ((markovProdPMF (μ.map Prod.swap) pB pA).map fun ω ↦ d (ω.1, ω.2.2.1)).bind
          (fun b ↦ (Q' b).map fun ω ↦ (b, ω)) (b, e ω) := by
      rw [hνeq, bind_map_pair_apply, bind_map_pair_apply, hQmap]
    rw [hL, hQ'2, ← he, PMF.map_comp, PMF.map_apply, PMF.map_apply, tsum_eq_single ω,
      tsum_eq_single ω]
    · simp [e]
    · intro ω' hω'; simp only [Prod.mk.injEq, ite_eq_right_iff]
      rintro ⟨_, h⟩; exact absurd h.symm hω'
    · intro ω' hω'; simp only [ite_eq_right_iff]
      intro h; exact absurd (e.injective (Prod.mk.inj h).2.symm) hω'

private lemma commTree_split_bit {Ω α β : Type*} [Fintype α] [Fintype β]
    {nZ nO : ℕ} (P : PMF Ω) (τ : Ω → Fin (nZ + nO)) (B : Ω → Bool)
    (hB_τ : ∀ ω, decide (nZ ≤ (τ ω).1) = B ω) (U : Ω → α) (V : Ω → β) :
    condMutualInfoRVBits P τ U V =
      condMutualInfoRVBits P B U V + condMutualInfoRVBits P τ U (fun ω ↦ (B ω, V ω)) := by
  let emb : Fin (nZ + nO) → Bool × Fin (nZ + nO) := fun idx ↦ (decide (nZ ≤ idx.1), idx)
  have hemb : Function.Injective emb := fun i j h ↦ (Prod.mk.inj h).2
  have h1 := condMutualInfoRVBits_comp_inj_left P hemb τ U V
  have hcomp : emb ∘ τ = fun ω ↦ (B ω, τ ω) := funext fun ω ↦ Prod.ext (hB_τ ω) rfl
  rw [hcomp, condMutualInfoRVBits_prod_left] at h1
  exact h1.symm

private lemma commTree_cond_pull {Ω α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : PMF Ω) (B : Ω → Bool) (Q : Bool → PMF Ω)
    (hQ_bind : (P.map B).bind (fun b ↦ (Q b).map fun ω ↦ (b, ω)) = P.map (fun ω ↦ (B ω, ω)))
    (τ : Ω → α) (V : Ω → β) (U : Ω → γ) :
    condMutualInfoRVBits P τ U (fun ω ↦ (B ω, V ω)) =
      ∑ b : Bool, (P.map B b).toReal * condMutualInfoRVBits (Q b) τ U V := by
  have heq1 : condMutualInfoRVBits P τ U (fun ω ↦ (B ω, V ω)) =
      condMutualInfoRVBits (P.map fun ω ↦ (B ω, ω))
        (fun p ↦ τ p.2) (fun p ↦ U p.2) (fun p ↦ (p.1, V p.2)) := by
    simp only [condMutualInfoRVBits_def, condEntropyRVBits_def, PMF.map_comp]; rfl
  rw [heq1, ← hQ_bind]
  exact condMutualInfoRVBits_bind_right (P.map B) Q τ U V

private lemma commTree_branch_bound {X Y RA RB : Type*}
    [Fintype X] [Fintype Y] {nZ nO : ℕ}
    (P : PMF (X × Y × RA × RB))
    (τ : X × Y × RA × RB → Fin (nZ + nO))
    (B : X × Y × RA × RB → Bool)
    (hB_τ : ∀ ω, decide (nZ ≤ (τ ω).1) = B ω)
    (hB_bit : condMutualInfoRVBits P B (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) +
        condMutualInfoRVBits P B (fun ω ↦ ω.2.1) (fun ω ↦ ω.1) ≤ 1)
    (Q : Bool → PMF (X × Y × RA × RB))
    (hQ_bind : (P.map B).bind (fun b ↦ (Q b).map fun ω ↦ (b, ω)) =
        P.map (fun ω ↦ (B ω, ω)))
    (dZ dO : ℕ)
    (hQ_false : (P.map B) false ≠ 0 →
        condMutualInfoRVBits (Q false) τ (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) +
        condMutualInfoRVBits (Q false) τ (fun ω ↦ ω.2.1) (fun ω ↦ ω.1) ≤ (dZ : ℝ))
    (hQ_true : (P.map B) true ≠ 0 →
        condMutualInfoRVBits (Q true) τ (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) +
        condMutualInfoRVBits (Q true) τ (fun ω ↦ ω.2.1) (fun ω ↦ ω.1) ≤ (dO : ℝ)) :
    condMutualInfoRVBits P τ (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) +
    condMutualInfoRVBits P τ (fun ω ↦ ω.2.1) (fun ω ↦ ω.1) ≤ ((1 + max dZ dO : ℕ) : ℝ) := by
  let ν := P.map B
  have hterm : ∀ b : Bool,
      (ν b).toReal *
        (condMutualInfoRVBits (Q b) τ (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) +
         condMutualInfoRVBits (Q b) τ (fun ω ↦ ω.2.1) (fun ω ↦ ω.1)) ≤
      (ν b).toReal * (max dZ dO : ℝ) := by
    intro b
    by_cases hν0 : ν b = 0
    · simp [hν0]
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      cases b
      · exact (hQ_false hν0).trans (by exact_mod_cast le_max_left dZ dO)
      · exact (hQ_true hν0).trans (by exact_mod_cast le_max_right dZ dO)
  have havg : condMutualInfoRVBits P τ (fun ω ↦ ω.1) (fun ω ↦ (B ω, ω.2.1)) +
      condMutualInfoRVBits P τ (fun ω ↦ ω.2.1) (fun ω ↦ (B ω, ω.1)) ≤ (max dZ dO : ℝ) := by
    rw [commTree_cond_pull P B Q hQ_bind τ (fun ω ↦ ω.2.1) (fun ω ↦ ω.1),
      commTree_cond_pull P B Q hQ_bind τ (fun ω ↦ ω.1) (fun ω ↦ ω.2.1),
      ← Finset.sum_add_distrib]
    have hrew : ∑ b : Bool, ((ν b).toReal *
          condMutualInfoRVBits (Q b) τ (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) +
          (ν b).toReal *
          condMutualInfoRVBits (Q b) τ (fun ω ↦ ω.2.1) (fun ω ↦ ω.1)) =
        ∑ b : Bool, (ν b).toReal *
          (condMutualInfoRVBits (Q b) τ (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) +
           condMutualInfoRVBits (Q b) τ (fun ω ↦ ω.2.1) (fun ω ↦ ω.1)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew]
    calc ∑ b : Bool, (ν b).toReal *
            (condMutualInfoRVBits (Q b) τ (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) +
             condMutualInfoRVBits (Q b) τ (fun ω ↦ ω.2.1) (fun ω ↦ ω.1))
        ≤ ∑ b : Bool, (ν b).toReal * (max dZ dO : ℝ) := Finset.sum_le_sum fun b _ ↦ hterm b
      _ = (∑ b : Bool, (ν b).toReal) * (max dZ dO : ℝ) := (Finset.sum_mul ..).symm
      _ = (max dZ dO : ℝ) := by rw [sum_pmf_toReal ν, one_mul]
  rw [commTree_split_bit P τ B hB_τ (fun ω ↦ ω.1) (fun ω ↦ ω.2.1),
    commTree_split_bit P τ B hB_τ (fun ω ↦ ω.2.1) (fun ω ↦ ω.1)]
  have hcast : ((1 + max dZ dO : ℕ) : ℝ) = 1 + (max dZ dO : ℝ) := by push_cast; rfl
  linarith

private lemma commTree_sub_ic_le {X Y RA RB α : Type*}
    [Fintype X] [Fintype Y] [Fintype α]
    (Q Psub : PMF (X × Y × RA × RB)) (τ : X × Y × RA × RB → α)
    {β : Type*} [Fintype β] (f : β → α) (hf : Function.Injective f)
    (τsub : X × Y × RA × RB → β) (d : ℕ)
    (hτ : ∀ ω, Q ω ≠ 0 → τ ω = f (τsub ω)) (hQ : Q = Psub)
    (hIH : condMutualInfoRVBits Psub τsub (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) +
      condMutualInfoRVBits Psub τsub (fun ω ↦ ω.2.1) (fun ω ↦ ω.1) ≤ (d : ℝ)) :
    condMutualInfoRVBits Q τ (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) +
    condMutualInfoRVBits Q τ (fun ω ↦ ω.2.1) (fun ω ↦ ω.1) ≤ (d : ℝ) := by
  rw [condMutualInfoRVBits_congr_support_left Q (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) hτ,
    condMutualInfoRVBits_congr_support_left Q (fun ω ↦ ω.2.1) (fun ω ↦ ω.1) hτ]
  change condMutualInfoRVBits Q (f ∘ τsub) (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) +
    condMutualInfoRVBits Q (f ∘ τsub) (fun ω ↦ ω.2.1) (fun ω ↦ ω.1) ≤ (d : ℝ)
  rw [condMutualInfoRVBits_comp_inj_left Q hf, condMutualInfoRVBits_comp_inj_left Q hf, hQ]
  exact hIH

private lemma commTree_internalIC_le_depth {X Y RA RB Z : Type*}
    [Fintype X] [Fintype Y] [Finite RA] [Finite RB]
    (T : CommTree (X × RA) (Y × RB) Z) :
    ∀ (μ : PMF (X × Y)) (pA : X → PMF RA) (pB : Y → PMF RB),
      let P := markovProdPMF μ pA pB
      condMutualInfoRVBits P (fun ω ↦ T.leafIndex (ω.1, ω.2.2.1) (ω.2.1, ω.2.2.2))
        (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) +
      condMutualInfoRVBits P (fun ω ↦ T.leafIndex (ω.1, ω.2.2.1) (ω.2.1, ω.2.2.2))
        (fun ω ↦ ω.2.1) (fun ω ↦ ω.1) ≤ (T.depth : ℝ) := by
  induction T with
  | leaf l =>
    intro μ pA pB P
    have : Subsingleton (Fin (CommTree.leaf l : CommTree (X × RA) (Y × RB) Z).numLeaves) := by
      simp only [CommTree.numLeaves_leaf]; infer_instance
    rw [condMutualInfoRVBits_of_subsingleton_left, condMutualInfoRVBits_of_subsingleton_left]; simp
  | alice d z o ihz iho =>
    intro μ pA pB P
    let τ : X × Y × RA × RB → Fin (z.numLeaves + o.numLeaves) :=
      fun ω ↦ (CommTree.alice d z o).leafIndex (ω.1, ω.2.2.1) (ω.2.1, ω.2.2.2)
    let B : X × Y × RA × RB → Bool := fun ω ↦ d (ω.1, ω.2.2.1)
    obtain ⟨Q, hQ_markov, hQ_bind⟩ := cond_markovProdPMF_alice μ pA pB d
    refine commTree_branch_bound P τ B ?_ ?_ Q hQ_bind z.depth o.depth ?_ ?_
    · intro ω; simp only [τ, CommTree.leafIndex_alice, B]
      by_cases h : d (ω.1, ω.2.2.1) = true
      · simp [h, Fin.val_natAdd]
      · simp [h, Fin.val_castAdd, Nat.not_le_of_lt (Fin.isLt _)]
    · have hBX : condMutualInfoRVBits P B (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) ≤ 1 := by
        simpa [Fintype.card_bool, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
          condMutualInfoRVBits_le_logb_card_left P B (fun ω ↦ ω.1) (fun ω ↦ ω.2.1)
      have hBY := markovProdPMF_aliceBit_indep μ pA pB d
      linarith
    · intro hν0; obtain ⟨μb, pAb, hQb, hsupp⟩ := hQ_markov false hν0
      exact commTree_sub_ic_le (Q false) (markovProdPMF μb pAb pB) τ
        (Fin.castAdd o.numLeaves) (Fin.castAdd_injective _ _)
        (fun ω ↦ z.leafIndex (ω.1, ω.2.2.1) (ω.2.1, ω.2.2.2)) z.depth
        (fun ω hω ↦ by simp [τ, CommTree.leafIndex_alice, hsupp ω hω]) hQb (ihz μb pAb pB)
    · intro hν0; obtain ⟨μb, pAb, hQb, hsupp⟩ := hQ_markov true hν0
      exact commTree_sub_ic_le (Q true) (markovProdPMF μb pAb pB) τ
        (Fin.natAdd z.numLeaves) (Fin.natAdd_injective _ _)
        (fun ω ↦ o.leafIndex (ω.1, ω.2.2.1) (ω.2.1, ω.2.2.2)) o.depth
        (fun ω hω ↦ by simp [τ, CommTree.leafIndex_alice, hsupp ω hω]) hQb (iho μb pAb pB)
  | bob d z o ihz iho =>
    intro μ pA pB P
    let τ : X × Y × RA × RB → Fin (z.numLeaves + o.numLeaves) :=
      fun ω ↦ (CommTree.bob d z o).leafIndex (ω.1, ω.2.2.1) (ω.2.1, ω.2.2.2)
    let B : X × Y × RA × RB → Bool := fun ω ↦ d (ω.2.1, ω.2.2.2)
    obtain ⟨Q, hQ_markov, hQ_bind⟩ := cond_markovProdPMF_bob μ pA pB d
    refine commTree_branch_bound P τ B ?_ ?_ Q hQ_bind z.depth o.depth ?_ ?_
    · intro ω; simp only [τ, CommTree.leafIndex_bob, B]
      by_cases h : d (ω.2.1, ω.2.2.2) = true
      · simp [h, Fin.val_natAdd]
      · simp [h, Fin.val_castAdd, Nat.not_le_of_lt (Fin.isLt _)]
    · have hBX := markovProdPMF_bobBit_indep μ pA pB d
      have hBY : condMutualInfoRVBits P B (fun ω ↦ ω.2.1) (fun ω ↦ ω.1) ≤ 1 := by
        simpa [Fintype.card_bool, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
          condMutualInfoRVBits_le_logb_card_left P B (fun ω ↦ ω.2.1) (fun ω ↦ ω.1)
      linarith
    · intro hν0; obtain ⟨μb, pBb, hQb, hsupp⟩ := hQ_markov false hν0
      exact commTree_sub_ic_le (Q false) (markovProdPMF μb pA pBb) τ
        (Fin.castAdd o.numLeaves) (Fin.castAdd_injective _ _)
        (fun ω ↦ z.leafIndex (ω.1, ω.2.2.1) (ω.2.1, ω.2.2.2)) z.depth
        (fun ω hω ↦ by simp [τ, CommTree.leafIndex_bob, hsupp ω hω]) hQb (ihz μb pA pBb)
    · intro hν0; obtain ⟨μb, pBb, hQb, hsupp⟩ := hQ_markov true hν0
      exact commTree_sub_ic_le (Q true) (markovProdPMF μb pA pBb) τ
        (Fin.natAdd z.numLeaves) (Fin.natAdd_injective _ _)
        (fun ω ↦ o.leafIndex (ω.1, ω.2.2.1) (ω.2.1, ω.2.2.2)) o.depth
        (fun ω hω ↦ by simp [τ, CommTree.leafIndex_bob, hsupp ω hω]) hQb (iho μb pA pBb)

private lemma prot_condMutualInfo_bind_pub {X Y Z α β : Type*} [Fintype α] [Fintype β]
    (prot : RandCommProtocol X Y Z) (D : PMF (X × Y))
    (U : X × Y × Fin prot.nAlice × Fin prot.nBob → α)
    (V : X × Y × Fin prot.nAlice × Fin prot.nBob → β) :
    let P₀ := markovProdPMF D (fun _ ↦ prot.aliceDist) (fun _ ↦ prot.bobDist)
    condMutualInfoRVBits (prot.jointPMF D) prot.runTranscript
      (fun ω ↦ U (ω.1.1, ω.1.2, ω.2.2.1, ω.2.2.2))
      (fun ω ↦ (V (ω.1.1, ω.1.2, ω.2.2.1, ω.2.2.2), ω.2.1)) =
      ∑ r : Fin prot.nPub, (prot.pubDist r).toReal *
        condMutualInfoRVBits P₀
          (fun ω ↦ (prot.tree r).leafIndex (ω.1, ω.2.2.1) (ω.2.1, ω.2.2.2)) U V := by
  intro P₀
  let M : PMF (Fin prot.nPub × (X × Y × Fin prot.nAlice × Fin prot.nBob)) :=
    prot.pubDist.bind fun r ↦ P₀.map fun ω ↦ (r, ω)
  let ψ : Fin prot.nPub × (X × Y × Fin prot.nAlice × Fin prot.nBob) →
      (X × Y) × (Fin prot.nPub × Fin prot.nAlice × Fin prot.nBob) :=
    fun p ↦ ((p.2.1, p.2.2.1), (p.1, p.2.2.2.1, p.2.2.2.2))
  have hM : M.map ψ = prot.jointPMF D := by
    ext ⟨⟨x, y⟩, r, rA, rB⟩
    classical
    simp only [RandCommProtocol.jointPMF_eq, RandCommProtocol.coinPMF_eq, pmfProd_apply]
    rw [PMF.map_apply, tsum_eq_single (r, (x, y, rA, rB))]
    · simp only [M, bind_map_pair_apply, P₀, markovProdPMF_apply, ψ, ↓reduceIte]; ring
    · rintro ⟨r', x', y', rA', rB'⟩ hne
      have hneq : ((x, y), r, rA, rB) ≠ ψ (r', x', y', rA', rB') := fun h ↦ by
        dsimp only [ψ] at h; cases h; exact hne rfl
      simp [hneq]
  let e : β × Fin prot.nPub ≃ Fin prot.nPub × β := Equiv.prodComm β (Fin prot.nPub)
  rw [← hM]
  have he := condMutualInfoRVBits_comp_equiv_right (M.map ψ) e prot.runTranscript
    (fun ω ↦ U (ω.1.1, ω.1.2, ω.2.2.1, ω.2.2.2))
    (fun ω ↦ (V (ω.1.1, ω.1.2, ω.2.2.1, ω.2.2.2), ω.2.1))
  rw [← he, condMutualInfoRVBits_map]
  have hpull : condMutualInfoRVBits M (prot.runTranscript ∘ ψ)
      ((fun ω ↦ U (ω.1.1, ω.1.2, ω.2.2.1, ω.2.2.2)) ∘ ψ)
      ((⇑e ∘ fun ω ↦ (V (ω.1.1, ω.1.2, ω.2.2.1, ω.2.2.2), ω.2.1)) ∘ ψ) =
      condMutualInfoRVBits M
        (fun p ↦ (⟨p.1, (prot.tree p.1).leafIndex (p.2.1, p.2.2.2.1)
          (p.2.2.1, p.2.2.2.2)⟩ : prot.Transcript))
        (fun p ↦ U p.2) (fun p ↦ (p.1, V p.2)) := by
    simp only [Function.comp_def, RandCommProtocol.runTranscript_apply, ψ, e,
      Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [hpull]
  have hbind := condMutualInfoRVBits_bind_right_dep prot.pubDist (fun _ ↦ P₀)
    (fun r ω ↦ (⟨r, (prot.tree r).leafIndex (ω.1, ω.2.2.1) (ω.2.1, ω.2.2.2)⟩ : prot.Transcript))
    (fun _ ω ↦ U ω) (fun _ ω ↦ V ω)
  change condMutualInfoRVBits M
      (fun p ↦ (⟨p.1, (prot.tree p.1).leafIndex (p.2.1, p.2.2.2.1)
        (p.2.2.1, p.2.2.2.2)⟩ : prot.Transcript))
      (fun p ↦ U p.2) (fun p ↦ (p.1, V p.2)) = _ at hbind
  rw [hbind]
  refine Finset.sum_congr rfl fun r _ ↦ congrArg ((prot.pubDist r).toReal * ·) ?_
  have hinj : Function.Injective (fun idx : Fin (prot.tree r).numLeaves ↦
      (⟨r, idx⟩ : prot.Transcript)) :=
    fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2
  exact condMutualInfoRVBits_comp_inj_left P₀ hinj _ _ _

/-- Internal information cost is at most the worst-case communication cost:
$IC^D(\Pi) \le CC(\Pi)$ (§4). -/
theorem internalIC_le_worstCaseCost {X Y Z : Type*} [Fintype X] [Fintype Y]
    (prot : RandCommProtocol X Y Z) (D : PMF (X × Y)) :
    prot.internalIC D ≤ (prot.worstCaseCost : ℝ) := by
  let P₀ : PMF (X × Y × Fin prot.nAlice × Fin prot.nBob) :=
    markovProdPMF D (fun _ ↦ prot.aliceDist) (fun _ ↦ prot.bobDist)
  have hIX := prot_condMutualInfo_bind_pub prot D (fun ω ↦ ω.1) (fun ω ↦ ω.2.1)
  have hIY := prot_condMutualInfo_bind_pub prot D (fun ω ↦ ω.2.1) (fun ω ↦ ω.1)
  rw [RandCommProtocol.internalIC_eq]
  rw [hIX, hIY, ← Finset.sum_add_distrib]
  calc ∑ r : Fin prot.nPub,
          ((prot.pubDist r).toReal *
            condMutualInfoRVBits P₀
              (fun ω ↦ (prot.tree r).leafIndex (ω.1, ω.2.2.1) (ω.2.1, ω.2.2.2))
              (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) +
           (prot.pubDist r).toReal *
            condMutualInfoRVBits P₀
              (fun ω ↦ (prot.tree r).leafIndex (ω.1, ω.2.2.1) (ω.2.1, ω.2.2.2))
              (fun ω ↦ ω.2.1) (fun ω ↦ ω.1))
      = ∑ r : Fin prot.nPub, (prot.pubDist r).toReal *
          (condMutualInfoRVBits P₀
            (fun ω ↦ (prot.tree r).leafIndex (ω.1, ω.2.2.1) (ω.2.1, ω.2.2.2))
            (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) +
           condMutualInfoRVBits P₀
            (fun ω ↦ (prot.tree r).leafIndex (ω.1, ω.2.2.1) (ω.2.1, ω.2.2.2))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.1)) :=
        Finset.sum_congr rfl fun r _ ↦ by ring
    _ ≤ ∑ r : Fin prot.nPub, (prot.pubDist r).toReal * (prot.worstCaseCost : ℝ) := by
        refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        exact (commTree_internalIC_le_depth (prot.tree r) D _ _).trans
          (by exact_mod_cast prot.depth_le_worstCaseCost r)
    _ = (∑ r : Fin prot.nPub, (prot.pubDist r).toReal) * (prot.worstCaseCost : ℝ) :=
        (Finset.sum_mul ..).symm
    _ = (prot.worstCaseCost : ℝ) := by rw [sum_pmf_toReal prot.pubDist, one_mul]

/-! ### Protocol entropy bound (§2.1) -/

/-- The conditional entropy of the protocol transcript given `(W, R^pub)` is at most the
worst-case communication cost `prot.worstCaseCost` (§2.1). -/
theorem condEntropy_leafIndex_le_worstCaseCost {X Y Z W : Type*}
    [Fintype W] (prot : RandCommProtocol X Y Z) (P : PMF ((X × Y) × W)) :
    condEntropyRVBits (pmfProd P prot.coinPMF)
      (fun ω ↦ prot.runTranscript (ω.1.1, ω.2))
      (fun ω ↦ (ω.1.2, ω.2.1)) ≤ (prot.worstCaseCost : ℝ) := by
  let P₀ : PMF (((X × Y) × W) × (Fin prot.nAlice × Fin prot.nBob)) :=
    pmfProd P (pmfProd prot.aliceDist prot.bobDist)
  let M : PMF (Fin prot.nPub × (((X × Y) × W) × (Fin prot.nAlice × Fin prot.nBob))) :=
    prot.pubDist.bind fun r ↦ P₀.map fun p ↦ (r, p)
  let ψ : Fin prot.nPub × (((X × Y) × W) × (Fin prot.nAlice × Fin prot.nBob)) →
      ((X × Y) × W) × (Fin prot.nPub × Fin prot.nAlice × Fin prot.nBob) :=
    fun p ↦ (p.2.1, (p.1, p.2.2.1, p.2.2.2))
  have hM : M.map ψ = pmfProd P prot.coinPMF := by
    ext ⟨xyw, r, rA, rB⟩
    classical
    simp only [pmfProd_apply, RandCommProtocol.coinPMF_eq]
    rw [PMF.map_apply, tsum_eq_single (r, (xyw, rA, rB))]
    · simp only [M, bind_map_pair_apply, P₀, pmfProd_apply, ψ, ↓reduceIte]; ring
    · rintro ⟨r', xyw', rA', rB'⟩ hne
      have hneq : (xyw, r, rA, rB) ≠ ψ (r', xyw', rA', rB') := fun h ↦ by
        dsimp only [ψ] at h; cases h; exact hne rfl
      simp [hneq]
  let eW : W × Fin prot.nPub ≃ Fin prot.nPub × W := Equiv.prodComm W (Fin prot.nPub)
  have hpull : condEntropyRVBits (M.map ψ) (fun ω ↦ prot.runTranscript (ω.1.1, ω.2))
      (fun ω ↦ (ω.1.2, ω.2.1)) =
      condEntropyRVBits M
        (fun p ↦ (⟨p.1, (prot.tree p.1).leafIndex (p.2.1.1.1, p.2.2.1)
          (p.2.1.1.2, p.2.2.2)⟩ : prot.Transcript))
        (fun p ↦ (p.1, p.2.1.2)) := by
    have he := condEntropyRVBits_comp_equiv_right (M.map ψ) eW
      (fun ω ↦ prot.runTranscript (ω.1.1, ω.2)) (fun ω ↦ (ω.1.2, ω.2.1))
    rw [← he, condEntropyRVBits_map]
    simp only [Function.comp_def, RandCommProtocol.runTranscript_apply, ψ, eW,
      Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [← hM, hpull]
  have hbind := condEntropyRVBits_bind_right_dep prot.pubDist (fun _ ↦ P₀)
    (fun r p ↦ (⟨r, (prot.tree r).leafIndex (p.1.1.1, p.2.1) (p.1.1.2, p.2.2)⟩ : prot.Transcript))
    (fun _ p ↦ p.1.2)
  rw [hbind]
  have hterm : ∀ r : Fin prot.nPub,
      condEntropyRVBits P₀
        (fun p ↦ (⟨r, (prot.tree r).leafIndex (p.1.1.1, p.2.1) (p.1.1.2, p.2.2)⟩ : prot.Transcript))
        (fun p ↦ p.1.2) ≤ (prot.worstCaseCost : ℝ) := by
    intro r
    have hinj : Function.Injective (fun idx : Fin (prot.tree r).numLeaves ↦
        (⟨r, idx⟩ : prot.Transcript)) :=
      fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2
    have hinj_eq := condEntropyRVBits_comp_inj_left P₀ hinj
      (fun p ↦ (prot.tree r).leafIndex (p.1.1.1, p.2.1) (p.1.1.2, p.2.2)) (fun p ↦ p.1.2)
    change condEntropyRVBits P₀
        (fun p ↦ (⟨r, (prot.tree r).leafIndex (p.1.1.1, p.2.1) (p.1.1.2, p.2.2)⟩ : prot.Transcript))
        (fun p ↦ p.1.2) = _ at hinj_eq
    rw [hinj_eq]
    have h1 := (condEntropyRVBits_le_entropyRVBits P₀
        (fun p ↦ (prot.tree r).leafIndex (p.1.1.1, p.2.1) (p.1.1.2, p.2.2))
        (fun p ↦ p.1.2)).trans
      (entropyRVBits_le_logb_card P₀
        (fun p ↦ (prot.tree r).leafIndex (p.1.1.1, p.2.1) (p.1.1.2, p.2.2)))
    rw [Fintype.card_fin] at h1
    refine h1.trans ?_
    have hpos : (0 : ℝ) < ((prot.tree r).numLeaves : ℝ) := by
      exact_mod_cast (prot.tree r).one_le_numLeaves
    have hpow : ((prot.tree r).numLeaves : ℝ) ≤ (2 : ℝ) ^ prot.worstCaseCost := by
      exact_mod_cast ((prot.tree r).numLeaves_le_two_pow.trans
        (Nat.pow_le_pow_right (by norm_num) (prot.depth_le_worstCaseCost r)))
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  calc ∑ r : Fin prot.nPub, (prot.pubDist r).toReal *
          condEntropyRVBits P₀
            (fun p ↦ (⟨r, (prot.tree r).leafIndex (p.1.1.1, p.2.1)
              (p.1.1.2, p.2.2)⟩ : prot.Transcript))
            (fun p ↦ p.1.2)
      ≤ ∑ r : Fin prot.nPub, (prot.pubDist r).toReal * (prot.worstCaseCost : ℝ) :=
        Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hterm r) ENNReal.toReal_nonneg
    _ = (∑ r : Fin prot.nPub, (prot.pubDist r).toReal) * (prot.worstCaseCost : ℝ) :=
        (Finset.sum_mul ..).symm
    _ = (prot.worstCaseCost : ℝ) := by rw [sum_pmf_toReal prot.pubDist, one_mul]

end Papers.lipics_ccc_2018_9

end
end

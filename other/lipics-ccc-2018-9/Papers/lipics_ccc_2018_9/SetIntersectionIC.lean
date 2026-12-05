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

import Papers.lipics_ccc_2018_9.TranscriptInequalities
import Papers.lipics_ccc_2018_9.InfoCostBasics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Set-Intersection Information Complexity (§4.1)

This module formalizes the Braverman–Moitra internal information complexity lower bound for
unambiguous trit-equality (`unambigThreeEq`) from Section 4.1 of Thomas Watson's
*Communication Complexity with Small Advantage* (LIPIcs CCC 2018):

1. **Input distributions**: `threeEqZeroDist`, `threeEqOneDist`, `pmfMixHalf`,
   `unambigThreeEqZeroDist`, `unambigThreeEqOneDist`, `unambigThreeEqBalancedDist`, and their
   support properties (`unambigThreeEqZeroDist_support`, `unambigThreeEqOneDist_support`).
2. **Braverman–Moitra internal IC lower bound**: single-coordinate private-coin and public-coin
   information bounds (`threeEq_private_ic_lower`, `threeEq_rand_ic_lower`), the direct-sum
   embedding (`braverman_moitra_unambigThreeEq_ic`), and the resulting communication lower bound
   (`randCC_unambigThreeEq_lower`).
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

private lemma pmf_map_equiv_apply {α β : Type*} (P : PMF α) (e : α ≃ β) (b : β) :
    (P.map e) b = P (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a ha; simp [show b ≠ e a from fun h ↦ ha (by simp [h])]

private def pmfUnifFin (n : ℕ) (hn : 0 < n) : PMF (Fin n) :=
  PMF.ofFintype (fun _ : Fin n ↦ (n : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n))

private lemma pmfUnifFin_apply (n : ℕ) (hn : 0 < n) (i : Fin n) :
    pmfUnifFin n hn i = (n : ℝ≥0∞)⁻¹ := by simp [pmfUnifFin]

private def pmfUnifTritVec (n : ℕ) : PMF (Fin n → Fin 3) :=
  pmfPi fun _ : Fin n ↦ pmfUnifFin 3 (by decide)

private lemma pmfUnifTritVec_apply (n : ℕ) (v : Fin n → Fin 3) :
    pmfUnifTritVec n v = ((3 : ℝ≥0∞)⁻¹) ^ n := by
  simp [pmfUnifTritVec, pmfPi_apply, pmfUnifFin_apply]

private def pmfUnifBoolVec (n : ℕ) : PMF (Fin n → Bool) :=
  pmfPi fun _ : Fin n ↦ pmfUnifBool

private lemma pmfUnifBoolVec_apply (n : ℕ) (v : Fin n → Bool) :
    pmfUnifBoolVec n v = ((2 : ℝ≥0∞)⁻¹) ^ n := by
  simp [pmfUnifBoolVec, pmfPi_apply, pmfUnifBool_apply]

private lemma condMutualInfoRVBits_map {Ω Ω' α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : PMF Ω) (φ : Ω → Ω') (U : Ω' → α) (V : Ω' → β) (W : Ω' → γ) :
    condMutualInfoRVBits (P.map φ) U V W = condMutualInfoRVBits P (U ∘ φ) (V ∘ φ) (W ∘ φ) := by
  simp only [condMutualInfoRVBits_def, condEntropyRVBits_def, PMF.map_comp]; rfl

private lemma condEntropyRVBits_comp_inj_left {Ω α α' β : Type*}
    [Fintype α] [Fintype α'] [Fintype β] (P : PMF Ω) {f : α → α'} (hf : Function.Injective f)
    (U : Ω → α) (V : Ω → β) :
    condEntropyRVBits P (f ∘ U) V = condEntropyRVBits P U V := by
  classical
  rw [condEntropyRVBits_def, condEntropyRVBits_def]; congr 1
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
      rw [PMF.map_apply, tsum_eq_zero_iff]; rintro ⟨a, b'⟩
      simp only [ite_eq_right_iff, Prod.map_apply, id_eq, Prod.mk.injEq]
      rintro ⟨h1, _⟩; exact False.elim (ha' (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h1.symm⟩))
    simp [hq0]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) hzero,
    Finset.sum_image (fun _ _ _ _ hxy ↦ hf hxy)]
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
  exact congrArg (condEntropyRVBits P U W + condEntropyRVBits P V W - ·)
    (condEntropyRVBits_comp_inj_left P (hf.prodMap Function.injective_id)
      (fun ω ↦ (U ω, V ω)) W)

private lemma condMutualInfoRVBits_comp_inj_snd {Ω α β β' γ : Type*}
    [Fintype α] [Fintype β] [Fintype β'] [Fintype γ] (P : PMF Ω) {f : β → β'}
    (hf : Function.Injective f) (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    condMutualInfoRVBits P U (f ∘ V) W = condMutualInfoRVBits P U V W := by
  rw [condMutualInfoRVBits_comm P U (f ∘ V) W, condMutualInfoRVBits_comp_inj_left P hf V U W,
    condMutualInfoRVBits_comm P V U W]

private lemma bind_map_pair_apply {ι Ω : Type*} (μ : PMF ι) (Q : ι → PMF Ω) (i : ι) (ω : Ω) :
    (μ.bind fun j ↦ (Q j).map fun ω' ↦ (j, ω')) (i, ω) = μ i * Q i ω := by
  classical
  simp only [PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single i]
  · congr 1; rw [tsum_eq_single ω]; · simp
    · intro ω' hω'; simp [Ne.symm hω']
  · intro j hj
    rw [mul_eq_zero]; right; rw [tsum_eq_zero_iff]; intro ω'; simp [Ne.symm hj]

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
        have hneq : (i, i, ω) ≠ (j', j', ω') := fun h ↦ hne (Prod.mk.inj h).2.symm
        simp [hneq]
    · have hR : Q' i (j, ω) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]; intro ω'; simp [Ne.symm hij]
      rw [hR, mul_zero, tsum_eq_zero_iff]
      rintro ⟨j', ω'⟩
      have hneq : (i, j, ω) ≠ (j', j', ω') := fun h ↦ by
        rcases Prod.mk.inj h with ⟨h1, h2⟩; exact hij (h1.trans (Prod.mk.inj h2).1.symm)
      simp [hneq]
  have h := condMutualInfoRVBits_bind_right μ Q'
    (fun p ↦ U p.1 p.2) (fun p ↦ V p.1 p.2) (fun p ↦ W p.1 p.2)
  rw [← hM, condMutualInfoRVBits_map] at h
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ congrArg ((μ i).toReal * ·) ?_)
  exact condMutualInfoRVBits_map (Q i) (fun ω ↦ (i, ω))
    (fun p ↦ U p.1 p.2) (fun p ↦ V p.1 p.2) (fun p ↦ W p.1 p.2)

private lemma privateCoin_cmi_eq {X Y Z α β : Type*} [Fintype α] [Fintype β]
    (Q : PrivateCoinProtocol X Y Z) (D : PMF (X × Y)) (U : X × Y → α) (V : X × Y → β) :
    condMutualInfoRVBits (Q.toRandCommProtocol.jointPMF D) Q.toRandCommProtocol.runTranscript
      (fun ω ↦ U ω.1) (fun ω ↦ (V ω.1, ω.2.1)) =
    condMutualInfoRVBits (pmfProd D (pmfProd Q.aliceDist Q.bobDist))
      (fun u ↦ Q.tree.leafIndex (u.1.1, u.2.1) (u.1.2, u.2.2))
      (fun u ↦ U u.1) (fun u ↦ V u.1) := by
  let P₀ := pmfProd D (pmfProd Q.aliceDist Q.bobDist)
  let r0 : Fin Q.toRandCommProtocol.nPub := ⟨0, Q.toRandCommProtocol.nPub_pos⟩
  have hr0_uniq : ∀ r : Fin Q.toRandCommProtocol.nPub, r = r0 := fun r ↦
    Fin.ext (Nat.lt_one_iff.mp r.2)
  let φ : ((X × Y) × Fin Q.nAlice × Fin Q.nBob) ≃
      ((X × Y) × Fin Q.toRandCommProtocol.nPub × Fin Q.toRandCommProtocol.nAlice ×
        Fin Q.toRandCommProtocol.nBob) :=
    { toFun := fun u ↦ (u.1, (r0, u.2.1, u.2.2))
      invFun := fun ω ↦ (ω.1, (ω.2.2.1, ω.2.2.2))
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, r, _, _⟩ ↦ by rw [hr0_uniq r] }
  have hmap : P₀.map φ = Q.toRandCommProtocol.jointPMF D := by
    ext ⟨xy, r, rA, rB⟩
    rw [hr0_uniq r, pmf_map_equiv_apply, RandCommProtocol.jointPMF_apply]
    have hpub : Q.toRandCommProtocol.pubDist r0 = 1 := by
      change (PMF.pure (0 : Fin 1)) (0 : Fin 1) = 1; simp
    rw [hpub, one_mul]
    change pmfProd D (pmfProd Q.aliceDist Q.bobDist) (xy, rA, rB) =
      D xy * (Q.aliceDist rA * Q.bobDist rB)
    rw [pmfProd_apply]
    exact congrArg (D xy * ·) (pmfProd_apply Q.aliceDist Q.bobDist rA rB)
  rw [← hmap, condMutualInfoRVBits_map]
  have hinj : Function.Injective (fun idx : Fin Q.tree.numLeaves ↦
      (⟨r0, idx⟩ : Q.toRandCommProtocol.Transcript)) :=
    fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2
  have hT : (Q.toRandCommProtocol.runTranscript ∘ φ) =
      (fun idx : Fin Q.tree.numLeaves ↦ (⟨r0, idx⟩ : Q.toRandCommProtocol.Transcript)) ∘
      (fun u : (X × Y) × Fin Q.nAlice × Fin Q.nBob ↦
        Q.tree.leafIndex (u.1.1, u.2.1) (u.1.2, u.2.2)) := rfl
  rw [hT, condMutualInfoRVBits_comp_inj_left P₀ hinj]
  let eβ : β ≃ β × Fin Q.toRandCommProtocol.nPub :=
    { toFun := fun b ↦ (b, r0), invFun := Prod.fst
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, r⟩ ↦ by rw [hr0_uniq r] }
  exact condMutualInfoRVBits_comp_equiv_right P₀ eβ _ (fun u ↦ U u.1) (fun u ↦ V u.1)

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

/-! ### 1. Distributions for `3EQ` and `unambigThreeEq` -/

/-- Uniform distribution over the 6 unequal trit pairs `{(a, b) : Fin 3 × Fin 3 | a ≠ b}`. -/
def threeEqZeroDist : PMF (Fin 3 × Fin 3) :=
  PMF.ofFintype (fun p : Fin 3 × Fin 3 ↦ if p.1 ≠ p.2 then (6 : ℝ≥0∞)⁻¹ else 0) (by
    have hsum : ∑ p : Fin 3 × Fin 3, (if p.1 ≠ p.2 then (6 : ℝ≥0∞)⁻¹ else 0) =
        6 * (6 : ℝ≥0∞)⁻¹ := by
      simp [Fintype.sum_prod_type, Fin.sum_univ_three]; ring
    rw [hsum]; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- Pointwise evaluation of `threeEqZeroDist`. -/
lemma threeEqZeroDist_apply (p : Fin 3 × Fin 3) :
    threeEqZeroDist p = if p.1 ≠ p.2 then (6 : ℝ≥0∞)⁻¹ else 0 := by simp [threeEqZeroDist]

/-- Uniform distribution over the 3 equal trit pairs `{(a, a) : Fin 3 × Fin 3}`. -/
def threeEqOneDist : PMF (Fin 3 × Fin 3) :=
  PMF.ofFintype (fun p : Fin 3 × Fin 3 ↦ if p.1 = p.2 then (3 : ℝ≥0∞)⁻¹ else 0) (by
    have hsum : ∑ p : Fin 3 × Fin 3, (if p.1 = p.2 then (3 : ℝ≥0∞)⁻¹ else 0) =
        3 * (3 : ℝ≥0∞)⁻¹ := by simp [Fintype.sum_prod_type]
    rw [hsum]; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- Pointwise evaluation of `threeEqOneDist`. -/
lemma threeEqOneDist_apply (p : Fin 3 × Fin 3) :
    threeEqOneDist p = if p.1 = p.2 then (3 : ℝ≥0∞)⁻¹ else 0 := by simp [threeEqOneDist]

/-- Equal-weight mixture `(1 / 2) D0 + (1 / 2) D1` of two probability mass functions. -/
def pmfMixHalf {α : Type*} (D0 D1 : PMF α) : PMF α :=
  pmfUnifBool.bind fun b ↦ if b then D1 else D0

/-- Real-valued pointwise evaluation of `pmfMixHalf`. -/
@[simp]
lemma pmfMixHalf_apply {α : Type*} (D0 D1 : PMF α) (a : α) :
    (pmfMixHalf D0 D1 a).toReal = (1 / 2 : ℝ) * (D0 a).toReal + (1 / 2 : ℝ) * (D1 a).toReal := by
  have hcoe : pmfMixHalf D0 D1 a = (2 : ℝ≥0∞)⁻¹ * D0 a + (2 : ℝ≥0∞)⁻¹ * D1 a := by
    simp only [pmfMixHalf, PMF.bind_apply, tsum_fintype, Fintype.sum_bool, pmfUnifBool_apply]
    simp [add_comm]
  rw [hcoe, ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top D0 a))
    (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top D1 a)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

/-- Product distribution of `m` independent copies of `threeEqZeroDist` on `unambigThreeEq m`
$0$-inputs. -/
def unambigThreeEqZeroDist (m : ℕ) : PMF ((Fin m → Fin 3) × (Fin m → Fin 3)) :=
  (pmfPi fun _ : Fin m ↦ threeEqZeroDist).map fun f ↦ (fun j ↦ (f j).1, fun j ↦ (f j).2)

private def unambigThreeEqCoordDist (m : ℕ) (j : Fin m) (Dj : PMF (Fin 3 × Fin 3)) :
    PMF ((Fin m → Fin 3) × (Fin m → Fin 3)) :=
  (pmfPi fun k : Fin m ↦ if k = j then Dj else threeEqZeroDist).map
    fun f ↦ (fun k ↦ (f k).1, fun k ↦ (f k).2)

private lemma pmfPi_pair_map_apply {m : ℕ} {X Y : Type*} (D : Fin m → PMF (X × Y))
    (x : Fin m → X) (y : Fin m → Y) :
    ((pmfPi D).map fun f ↦ (fun k ↦ (f k).1, fun k ↦ (f k).2)) (x, y) =
      ∏ k : Fin m, D k (x k, y k) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (fun k ↦ (x k, y k))]
  · simp [pmfPi_apply]
  · intro f hf
    have hne : (x, y) ≠ (fun k ↦ (f k).1, fun k ↦ (f k).2) := fun h ↦ by
      apply hf; ext k
      · exact (congrFun (congrArg Prod.fst h) k).symm
      · exact (congrFun (congrArg Prod.snd h) k).symm
    simp [hne]

/-- Pointwise evaluation of `unambigThreeEqZeroDist`. -/
lemma unambigThreeEqZeroDist_apply (m : ℕ) (x y : Fin m → Fin 3) :
    unambigThreeEqZeroDist m (x, y) = ∏ j : Fin m, threeEqZeroDist (x j, y j) :=
  pmfPi_pair_map_apply (fun _ ↦ threeEqZeroDist) x y

/-- Distribution on `unambigThreeEq m` $1$-inputs: pick a uniform coordinate `j : Fin m` from
`threeEqOneDist`, and draw all other coordinates independently from `threeEqZeroDist`. -/
def unambigThreeEqOneDist (m : ℕ) (hm : 0 < m) : PMF ((Fin m → Fin 3) × (Fin m → Fin 3)) :=
  (pmfUnifFin m hm).bind fun j ↦ unambigThreeEqCoordDist m j threeEqOneDist

/-- Balanced mixture `(1 / 2) D0 + (1 / 2) D1` for `unambigThreeEq m`. -/
def unambigThreeEqBalancedDist (m : ℕ) (hm : 0 < m) : PMF ((Fin m → Fin 3) × (Fin m → Fin 3)) :=
  pmfMixHalf (unambigThreeEqZeroDist m) (unambigThreeEqOneDist m hm)

/-- Every input in the support of `unambigThreeEqZeroDist m` lies in the domain of
`unambigThreeEq m` and evaluates to `false`. -/
lemma unambigThreeEqZeroDist_support (m : ℕ) (xy : (Fin m → Fin 3) × (Fin m → Fin 3))
    (h : unambigThreeEqZeroDist m xy ≠ 0) :
    xy ∈ (unambigThreeEq m).dom ∧ (unambigThreeEq m).eval xy = false := by
  rcases xy with ⟨x, y⟩
  rw [unambigThreeEqZeroDist_apply] at h
  have hne : ∀ j : Fin m, x j ≠ y j := fun j heq ↦ h <|
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp [threeEqZeroDist_apply, heq])
  constructor
  · rw [unambigThreeEq_dom, Set.mem_ofPred_eq]
    have hempty : (Finset.univ.filter fun j : Fin m ↦ x j = y j) = ∅ := by ext j; simp [hne j]
    simp only [decide_eq_true_eq, hempty, Finset.card_empty, Nat.zero_le]
  · rw [unambigThreeEq_eval]; simp [hne]

/-- Every input in the support of `unambigThreeEqOneDist m hm` lies in the domain of
`unambigThreeEq m` and evaluates to `true`. -/
lemma unambigThreeEqOneDist_support (m : ℕ) (hm : 0 < m)
    (xy : (Fin m → Fin 3) × (Fin m → Fin 3)) (h : unambigThreeEqOneDist m hm xy ≠ 0) :
    xy ∈ (unambigThreeEq m).dom ∧ (unambigThreeEq m).eval xy = true := by
  rcases xy with ⟨x, y⟩
  simp only [unambigThreeEqOneDist, PMF.bind_apply, tsum_fintype] at h
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hcoord : unambigThreeEqCoordDist m j threeEqOneDist (x, y) ≠ 0 :=
    fun h0 ↦ hj (by simp [h0])
  rw [unambigThreeEqCoordDist, pmfPi_pair_map_apply] at hcoord
  have hj_eq : x j = y j := by
    by_contra hne; apply hcoord
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [threeEqOneDist_apply, hne])
  have hk_ne : ∀ k : Fin m, k ≠ j → x k ≠ y k := fun k hkj heq ↦ hcoord <|
    Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hkj, threeEqZeroDist_apply, heq])
  constructor
  · rw [unambigThreeEq_dom, Set.mem_ofPred_eq]
    have hsing : (Finset.univ.filter fun k : Fin m ↦ x k = y k) = {j} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hk ↦ by by_contra hkj; exact hk_ne k hkj hk, fun hk ↦ hk ▸ hj_eq⟩
    simp only [decide_eq_true_eq, hsing, Finset.card_singleton, le_rfl]
  · rw [unambigThreeEq_eval]; simp only [decide_eq_true_eq]; exact ⟨j, hj_eq⟩

/-! ### 2. Braverman–Moitra Internal IC Lower Bound for `unambigThreeEq` (§4.1) -/

private def boolNotEquiv : Bool ≃ Bool :=
  ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩

private lemma cmi_unifBool_swap {α ι : Type*} [Fintype ι] (Q : PMF α) (f : Bool → α → ι) :
    condMutualInfoRVBits (pmfProd pmfUnifBool Q) (fun ω ↦ f ω.1 ω.2) (fun ω ↦ ω.1) (fun _ ↦ ()) =
    condMutualInfoRVBits (pmfProd pmfUnifBool Q) (fun ω ↦ f (!ω.1) ω.2) (fun ω ↦ ω.1)
      (fun _ ↦ ()) := by
  let e : Bool × α ≃ Bool × α := Equiv.prodCongr boolNotEquiv (Equiv.refl α)
  have hμ : (pmfProd pmfUnifBool Q).map e = pmfProd pmfUnifBool Q := by
    ext ⟨b, a⟩; rw [pmf_map_equiv_apply]
    simp [e, boolNotEquiv, pmfProd_apply, pmfUnifBool_apply]
  conv_lhs => rw [← hμ, condMutualInfoRVBits_map]
  have h1 := condMutualInfoRVBits_comp_equiv_snd (pmfProd pmfUnifBool Q) boolNotEquiv
    (fun ω ↦ f (!ω.1) ω.2) (fun ω ↦ ω.1) (fun _ ↦ ())
  have hL : ((fun ω : Bool × α ↦ f ω.1 ω.2) ∘ e) = fun ω ↦ f (!ω.1) ω.2 := rfl
  have hR : ((fun ω : Bool × α ↦ ω.1) ∘ e) = boolNotEquiv ∘ fun ω ↦ ω.1 := rfl
  rw [hL, hR]; exact h1

private lemma rowMutualInfo_symm {X Y Z : Type*} (P : PrivateCoinProtocol X Y Z)
    (u : X) (v w : Y) : P.rowMutualInfo u v w = P.rowMutualInfo u w v := by
  rw [P.rowMutualInfo_eq, P.rowMutualInfo_eq]
  have h := cmi_unifBool_swap (pmfProd P.aliceDist P.bobDist)
    (fun b r ↦ P.tree.leafIndex (u, r.1) (if b then w else v, r.2))
  have hf : (fun ω : Bool × Fin P.nAlice × Fin P.nBob ↦
      P.tree.leafIndex (u, ω.2.1) (if !ω.1 then w else v, ω.2.2)) =
      fun ω ↦ P.tree.leafIndex (u, ω.2.1) (if ω.1 then v else w, ω.2.2) := by
    ext ⟨b, _, _⟩; cases b <;> rfl
  rw [hf] at h; exact h

private lemma colMutualInfo_symm {X Y Z : Type*} (P : PrivateCoinProtocol X Y Z)
    (v w : X) (u : Y) : P.colMutualInfo v w u = P.colMutualInfo w v u := by
  rw [P.colMutualInfo_eq, P.colMutualInfo_eq]
  have h := cmi_unifBool_swap (pmfProd P.aliceDist P.bobDist)
    (fun b r ↦ P.tree.leafIndex (if b then w else v, r.1) (u, r.2))
  have hf : (fun ω : Bool × Fin P.nAlice × Fin P.nBob ↦
      P.tree.leafIndex (if !ω.1 then w else v, ω.2.1) (u, ω.2.2)) =
      fun ω ↦ P.tree.leafIndex (if ω.1 then v else w, ω.2.1) (u, ω.2.2) := by
    ext ⟨b, _, _⟩; cases b <;> rfl
  rw [hf] at h; exact h

private lemma private_triple_bound {X Y : Type*} (P : PrivateCoinProtocol X Y Bool)
    (a b : X) (c d : Y) :
    P.acceptProb b d + P.acceptProb a c - P.acceptProb a d - P.acceptProb b c ≤
      8 * (P.rowMutualInfo a c d + P.colMutualInfo a b c) := by
  let rej : Finset (Fin P.tree.numLeaves) :=
    Finset.univ.filter fun τ ↦ (P.tree.leafRegions τ).2.2 = false
  have hsum : -(1 - P.acceptProb a c) + (1 - P.acceptProb a d) +
      (1 - P.acceptProb b c) - (1 - P.acceptProb b d) =
      ∑ τ ∈ rej,
        (-P.aliceLeafProb τ a * P.bobLeafProb τ c + P.aliceLeafProb τ a * P.bobLeafProb τ d +
         P.aliceLeafProb τ b * P.bobLeafProb τ c - P.aliceLeafProb τ b * P.bobLeafProb τ d) := by
    simp only [P.one_sub_acceptProb_eq_sum_rejecting, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun τ _ ↦ by ring
  have h7 : ∑ τ ∈ rej,
      (-P.aliceLeafProb τ a * P.bobLeafProb τ c + P.aliceLeafProb τ a * P.bobLeafProb τ d +
       P.aliceLeafProb τ b * P.bobLeafProb τ c - P.aliceLeafProb τ b * P.bobLeafProb τ d) ≤
      2 * ∑ τ ∈ rej,
        (infoContrib (P.aliceLeafProb τ a) (P.bobLeafProb τ c) (P.bobLeafProb τ d) +
         infoContrib (P.bobLeafProb τ c) (P.aliceLeafProb τ a) (P.aliceLeafProb τ b)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun τ _ ↦ lemma_7 (P.aliceLeafProb_nonneg τ a)
      (P.aliceLeafProb_nonneg τ b) (P.bobLeafProb_nonneg τ c) (P.bobLeafProb_nonneg τ d)
  have hall : ∑ τ ∈ rej,
      (infoContrib (P.aliceLeafProb τ a) (P.bobLeafProb τ c) (P.bobLeafProb τ d) +
       infoContrib (P.bobLeafProb τ c) (P.aliceLeafProb τ a) (P.aliceLeafProb τ b)) ≤
      (∑ τ, infoContrib (P.aliceLeafProb τ a) (P.bobLeafProb τ c) (P.bobLeafProb τ d)) +
      (∑ τ, infoContrib (P.bobLeafProb τ c) (P.aliceLeafProb τ a) (P.aliceLeafProb τ b)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_univ_sum_of_nonneg fun τ ↦ add_nonneg
      (infoContrib_nonneg (P.aliceLeafProb_nonneg τ a) (P.bobLeafProb_nonneg τ c)
        (P.bobLeafProb_nonneg τ d))
      (infoContrib_nonneg (P.bobLeafProb_nonneg τ c) (P.aliceLeafProb_nonneg τ a)
        (P.aliceLeafProb_nonneg τ b))
  have h6r := lemma_6_row P a c d; have h6c := lemma_6_col P a b c
  linarith

private def tritShift (u : Fin 3) (b : Bool) : Fin 3 := u + if b then 2 else 1

private lemma tritShift_ne (u : Fin 3) (b : Bool) : tritShift u b ≠ u := by
  fin_cases u <;> cases b <;> decide

private lemma tritShift_inj (u : Fin 3) : Function.Injective (tritShift u) := by
  intro b₁ b₂ h; fin_cases u <;> cases b₁ <;> cases b₂ <;> simp_all [tritShift]

private lemma exists_tritShift_of_ne {u v : Fin 3} (h : u ≠ v) :
    ∃ b : Bool, tritShift u b = v := by
  fin_cases u <;> fin_cases v <;> simp_all [tritShift]

private lemma private_internalIC_threeEqZeroDist (P : PrivateCoinProtocol (Fin 3) (Fin 3) Bool) :
    P.toRandCommProtocol.internalIC threeEqZeroDist =
      (1 / 3 : ℝ) * ∑ a : Fin 3, P.rowMutualInfo a (a + 1) (a + 2) +
      (1 / 3 : ℝ) * ∑ c : Fin 3, P.colMutualInfo (c + 1) (c + 2) c := by
  let Q := pmfProd pmfUnifBool (pmfProd P.aliceDist P.bobDist)
  let M := (pmfUnifFin 3 (by decide)).bind fun a ↦ Q.map fun u ↦ (a, u)
  let P₀ := pmfProd threeEqZeroDist (pmfProd P.aliceDist P.bobDist)
  let eU : Fin 3 ≃ Fin 3 × Unit := (Equiv.prodUnique (Fin 3) Unit).symm
  have hM_apply : ∀ a b rA rB, M (a, (b, rA, rB)) =
    (6 : ℝ≥0∞)⁻¹ * (P.aliceDist rA * P.bobDist rB) := by
    intro a b rA rB; rw [bind_map_pair_apply, pmfUnifFin_apply, Nat.cast_ofNat]
    simp only [Q, pmfProd_apply, pmfUnifBool_apply]
    have h6 : (3 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (6 : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
    rw [← mul_assoc, h6]
  have htrit : ∀ (a : Fin 3) (b : Bool), tritShift a b = if b then a + 2 else a + 1 := fun a b ↦ by
    cases b <;> simp [tritShift]
  have hrow : condMutualInfoRVBits P₀ (fun u ↦ P.tree.leafIndex (u.1.1, u.2.1) (u.1.2, u.2.2))
      (fun u ↦ u.1.2) (fun u ↦ u.1.1) =
        (1 / 3 : ℝ) * ∑ a : Fin 3, P.rowMutualInfo a (a + 1) (a + 2) := by
    let ψ : Fin 3 × (Bool × Fin P.nAlice × Fin P.nBob) →
      (Fin 3 × Fin 3) × Fin P.nAlice × Fin P.nBob :=
      fun p ↦ ((p.1, tritShift p.1 p.2.1), (p.2.2.1, p.2.2.2))
    have hmap : M.map ψ = P₀ := by
      classical
      ext ⟨⟨x, y⟩, rA, rB⟩; simp only [P₀, pmfProd_apply, threeEqZeroDist_apply]
      by_cases hxy : x ≠ y
      · obtain ⟨b, hb⟩ := exists_tritShift_of_ne hxy
        rw [PMF.map_apply, tsum_eq_single (x, (b, rA, rB))]
        · simp [ψ, hb, hxy, hM_apply]
        · rintro ⟨a', b', rA', rB'⟩ hne
          have hneq : ((x, y), rA, rB) ≠ ψ (a', b', rA', rB') := fun h ↦ by
            apply hne; simp only [ψ, Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, hy⟩, rfl, rfl⟩
            exact Prod.ext rfl (Prod.ext (tritShift_inj x (hb.trans hy)).symm rfl)
          simp [hneq]
      · simp only [hxy, ↓reduceIte, zero_mul]; rw [PMF.map_apply, tsum_eq_zero_iff]
        rintro ⟨a', b', rA', rB'⟩
        have hneq : ((x, y), rA, rB) ≠ ψ (a', b', rA', rB') := fun h ↦ by
          simp only [ψ, Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, hy⟩, _⟩
          exact hxy (hy ▸ (tritShift_ne x b').symm)
        simp [hneq]
    rw [← hmap, condMutualInfoRVBits_map, ← condMutualInfoRVBits_comp_equiv_right M eU]
    have hbind := condMutualInfoRVBits_bind_right_dep (pmfUnifFin 3 (by decide)) (fun _ ↦ Q)
      (fun a u ↦ P.tree.leafIndex (a, u.2.1) (tritShift a u.1, u.2.2))
      (fun a u ↦ tritShift a u.1) (fun _ _ ↦ ())
    change condMutualInfoRVBits M (fun p ↦ P.tree.leafIndex (p.1, p.2.2.1) (tritShift p.1 p.2.1,
      p.2.2.2))
      (fun p ↦ tritShift p.1 p.2.1) (fun p ↦ (p.1, ())) = _
    rw [show condMutualInfoRVBits M _ _ _ = _ from hbind, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [pmfUnifFin_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_ofNat, one_div]
    congr 1; rw [P.rowMutualInfo_eq]
    simpa only [Function.comp_def,
      htrit] using condMutualInfoRVBits_comp_inj_snd Q (tritShift_inj a)
      (fun u ↦ P.tree.leafIndex (a, u.2.1) (tritShift a u.1, u.2.2)) (fun u ↦ u.1) (fun _ ↦ ())
  have hcol : condMutualInfoRVBits P₀ (fun u ↦ P.tree.leafIndex (u.1.1, u.2.1) (u.1.2, u.2.2))
      (fun u ↦ u.1.1) (fun u ↦ u.1.2) =
        (1 / 3 : ℝ) * ∑ c : Fin 3, P.colMutualInfo (c + 1) (c + 2) c := by
    let ψ : Fin 3 × (Bool × Fin P.nAlice × Fin P.nBob) →
      (Fin 3 × Fin 3) × Fin P.nAlice × Fin P.nBob :=
      fun p ↦ ((tritShift p.1 p.2.1, p.1), (p.2.2.1, p.2.2.2))
    have hmap : M.map ψ = P₀ := by
      classical
      ext ⟨⟨x, y⟩, rA, rB⟩; simp only [P₀, pmfProd_apply, threeEqZeroDist_apply]
      by_cases hxy : x ≠ y
      · obtain ⟨b, hb⟩ := exists_tritShift_of_ne (Ne.symm hxy)
        rw [PMF.map_apply, tsum_eq_single (y, (b, rA, rB))]
        · simp [ψ, hb, hxy, hM_apply]
        · rintro ⟨a', b', rA', rB'⟩ hne
          have hneq : ((x, y), rA, rB) ≠ ψ (a', b', rA', rB') := fun h ↦ by
            apply hne; simp only [ψ, Prod.mk.injEq] at h; rcases h with ⟨⟨hx, rfl⟩, rfl, rfl⟩
            exact Prod.ext rfl (Prod.ext (tritShift_inj y (hb.trans hx)).symm rfl)
          simp [hneq]
      · simp only [hxy, ↓reduceIte, zero_mul]; rw [PMF.map_apply, tsum_eq_zero_iff]
        rintro ⟨a', b', rA', rB'⟩
        have hneq : ((x, y), rA, rB) ≠ ψ (a', b', rA', rB') := fun h ↦ by
          simp only [ψ, Prod.mk.injEq] at h; rcases h with ⟨⟨hx, rfl⟩, _⟩
          exact hxy (hx ▸ tritShift_ne y b')
        simp [hneq]
    rw [← hmap, condMutualInfoRVBits_map, ← condMutualInfoRVBits_comp_equiv_right M eU]
    have hbind := condMutualInfoRVBits_bind_right_dep (pmfUnifFin 3 (by decide)) (fun _ ↦ Q)
      (fun c u ↦ P.tree.leafIndex (tritShift c u.1, u.2.1) (c, u.2.2))
      (fun c u ↦ tritShift c u.1) (fun _ _ ↦ ())
    change condMutualInfoRVBits M (fun p ↦ P.tree.leafIndex (tritShift p.1 p.2.1, p.2.2.1) (p.1,
      p.2.2.2))
      (fun p ↦ tritShift p.1 p.2.1) (fun p ↦ (p.1, ())) = _
    rw [show condMutualInfoRVBits M _ _ _ = _ from hbind, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [pmfUnifFin_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_ofNat, one_div]
    congr 1; rw [P.colMutualInfo_eq]
    simpa only [Function.comp_def,
      htrit] using condMutualInfoRVBits_comp_inj_snd Q (tritShift_inj c)
      (fun u ↦ P.tree.leafIndex (tritShift c u.1, u.2.1) (c, u.2.2)) (fun u ↦ u.1) (fun _ ↦ ())
  rw [RandCommProtocol.internalIC_eq,
    privateCoin_cmi_eq P threeEqZeroDist Prod.fst Prod.snd,
    privateCoin_cmi_eq P threeEqZeroDist Prod.snd Prod.fst, hcol, hrow, add_comm]

/-- Single-coordinate Braverman–Moitra information bound for a private-coin protocol on
`Fin 3 × Fin 3`: the advantage distinguishing `threeEqOneDist` from `threeEqZeroDist` is at most
$8 \cdot IC^{\mu_0}(P)$. -/
theorem threeEq_private_ic_lower (P : PrivateCoinProtocol (Fin 3) (Fin 3) Bool) :
    (∑ a : Fin 3, (1 / 3 : ℝ) * P.acceptProb a a) -
      (∑ p : Fin 3 × Fin 3, (threeEqZeroDist p).toReal * P.acceptProb p.1 p.2) ≤
      8 * P.toRandCommProtocol.internalIC threeEqZeroDist := by
  have hsum_le : ∑ a : Fin 3,
      (P.acceptProb (a + 1) (a + 1) + P.acceptProb (a + 2) (a + 2) -
        P.acceptProb (a + 1) (a + 2) - P.acceptProb (a + 2) (a + 1)) ≤
      ∑ a : Fin 3,
        (8 * (P.rowMutualInfo a (a + 2) (a + 1) + P.colMutualInfo a (a + 1) (a + 2)) +
         8 * (P.rowMutualInfo a (a + 1) (a + 2) + P.colMutualInfo a (a + 2) (a + 1))) :=
    Finset.sum_le_sum fun a _ ↦ by
      linarith [private_triple_bound P a (a + 1) (a + 2) (a + 1),
        private_triple_bound P a (a + 2) (a + 1) (a + 2)]
  have hlhs : ∑ a : Fin 3,
      (P.acceptProb (a + 1) (a + 1) + P.acceptProb (a + 2) (a + 2) -
        P.acceptProb (a + 1) (a + 2) - P.acceptProb (a + 2) (a + 1)) =
      6 * ((∑ a : Fin 3, (1 / 3 : ℝ) * P.acceptProb a a) -
        (∑ p : Fin 3 × Fin 3, (threeEqZeroDist p).toReal * P.acceptProb p.1 p.2)) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, threeEqZeroDist_apply]; norm_num; ring
  have hrhs : ∑ a : Fin 3,
      (8 * (P.rowMutualInfo a (a + 2) (a + 1) + P.colMutualInfo a (a + 1) (a + 2)) +
       8 * (P.rowMutualInfo a (a + 1) (a + 2) + P.colMutualInfo a (a + 2) (a + 1))) =
      48 * P.toRandCommProtocol.internalIC threeEqZeroDist := by
    rw [private_internalIC_threeEqZeroDist]; simp only [Fin.sum_univ_three]
    have hr0 := rowMutualInfo_symm P 0 2 1; have hr1 := rowMutualInfo_symm P 1 0 2
    have hr2 := rowMutualInfo_symm P 2 1 0; have hc0 := colMutualInfo_symm P 1 2 0
    have hc1 := colMutualInfo_symm P 2 0 1; have hc2 := colMutualInfo_symm P 0 1 2
    have h01 : (0 : Fin 3) + 1 = 1 := rfl; have h02 : (0 : Fin 3) + 2 = 2 := rfl
    have h11 : (1 : Fin 3) + 1 = 2 := rfl; have h12 : (1 : Fin 3) + 2 = 0 := rfl
    have h21 : (2 : Fin 3) + 1 = 0 := rfl; have h22 : (2 : Fin 3) + 2 = 1 := rfl
    simp only [h01, h02, h11, h12, h21, h22] at hr0 hr1 hr2 hc0 hc1 hc2 ⊢
    linarith
  linarith

private def RandCommProtocol.fixPub {X Y Z : Type*} (P : RandCommProtocol X Y Z)
    (r : Fin P.nPub) : PrivateCoinProtocol X Y Z where
  nAlice := P.nAlice; nAlice_pos := P.nAlice_pos; aliceDist := P.aliceDist
  nBob := P.nBob; nBob_pos := P.nBob_pos; bobDist := P.bobDist; tree := P.tree r

private lemma RandCommProtocol.acceptProb_eq_sum_fixPub {X Y : Type*}
    (P : RandCommProtocol X Y Bool) (x : X) (y : Y) :
    P.acceptProb x y = ∑ r : Fin P.nPub, (P.pubDist r).toReal * (P.fixPub r).acceptProb x y := by
  rw [RandCommProtocol.acceptProb_eq, RandCommProtocol.outputProb_eq_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← (P.fixPub r).toRandCommProtocol_acceptProb, RandCommProtocol.acceptProb_eq,
    RandCommProtocol.outputProb_eq_sum]
  change (∑ rA, ∑ rB, if (P.tree r).reachLabel (x, rA) (y, rB) = true then
      (P.pubDist r).toReal * (P.aliceDist rA).toReal * (P.bobDist rB).toReal else 0) =
    (P.pubDist r).toReal * ∑ _ : Fin 1, ∑ rA, ∑ rB,
      if (P.tree r).reachLabel (x, rA) (y, rB) = true then
        ((PMF.pure (0 : Fin 1)) 0).toReal * (P.aliceDist rA).toReal * (P.bobDist rB).toReal else 0
  simp only [Fin.sum_univ_one, PMF.pure_apply_self, ENNReal.toReal_one, one_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun rA _ ↦ Finset.sum_congr rfl fun rB _ ↦ by split_ifs <;> ring

private lemma RandCommProtocol.cmi_eq_sum_fixPub {X Y Z α β : Type*}
    [Fintype α] [Fintype β] (P : RandCommProtocol X Y Z) (D : PMF (X × Y))
    (U : X × Y → α) (V : X × Y → β) :
    condMutualInfoRVBits (P.jointPMF D) P.runTranscript (fun ω ↦ U ω.1)
        (fun ω ↦ (V ω.1, ω.2.1)) =
      ∑ r : Fin P.nPub, (P.pubDist r).toReal *
        condMutualInfoRVBits ((P.fixPub r).toRandCommProtocol.jointPMF D)
          (P.fixPub r).toRandCommProtocol.runTranscript (fun ω ↦ U ω.1)
          (fun ω ↦ (V ω.1, ω.2.1)) := by
  let P₀ : PMF ((X × Y) × Fin P.nAlice × Fin P.nBob) := pmfProd D (pmfProd P.aliceDist P.bobDist)
  let M : PMF (Fin P.nPub × ((X × Y) × Fin P.nAlice × Fin P.nBob)) :=
    P.pubDist.bind fun r ↦ P₀.map fun ω ↦ (r, ω)
  let ψ : Fin P.nPub × ((X × Y) × Fin P.nAlice × Fin P.nBob) ≃
      (X × Y) × Fin P.nPub × Fin P.nAlice × Fin P.nBob :=
    { toFun := fun p ↦ (p.2.1, (p.1, p.2.2.1, p.2.2.2))
      invFun := fun ω ↦ (ω.2.1, (ω.1, ω.2.2.1, ω.2.2.2))
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hM : M.map ψ = P.jointPMF D := by
    ext ⟨xy, r, rA, rB⟩
    rw [pmf_map_equiv_apply, RandCommProtocol.jointPMF_apply]
    simp only [ψ, Equiv.coe_fn_symm_mk, M, bind_map_pair_apply, P₀, pmfProd_apply]; ring
  let eV : β × Fin P.nPub ≃ Fin P.nPub × β := Equiv.prodComm β (Fin P.nPub)
  rw [← hM, ← condMutualInfoRVBits_comp_equiv_right (M.map ψ) eV P.runTranscript
    (fun ω ↦ U ω.1) (fun ω ↦ (V ω.1, ω.2.1)), condMutualInfoRVBits_map]
  have hbind := condMutualInfoRVBits_bind_right_dep P.pubDist (fun _ ↦ P₀)
    (fun r u ↦ (⟨r, (P.tree r).leafIndex (u.1.1, u.2.1) (u.1.2, u.2.2)⟩ : P.Transcript))
    (fun _ u ↦ U u.1) (fun _ u ↦ V u.1)
  rw [show condMutualInfoRVBits M (P.runTranscript ∘ ψ)
      ((fun ω ↦ U ω.1) ∘ ψ) ((⇑eV ∘ fun ω ↦ (V ω.1, ω.2.1)) ∘ ψ) = _ from hbind]
  refine Finset.sum_congr rfl fun r _ ↦ congrArg ((P.pubDist r).toReal * ·) ?_
  rw [privateCoin_cmi_eq (P.fixPub r) D U V]
  have hinj : Function.Injective (fun idx : Fin (P.tree r).numLeaves ↦
      (⟨r, idx⟩ : P.Transcript)) := fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2
  exact condMutualInfoRVBits_comp_inj_left P₀ hinj _ _ _

private lemma RandCommProtocol.internalIC_eq_sum_fixPub {X Y Z : Type*} [Fintype X] [Fintype Y]
    (P : RandCommProtocol X Y Z) (D : PMF (X × Y)) :
    P.internalIC D =
      ∑ r : Fin P.nPub, (P.pubDist r).toReal * (P.fixPub r).toRandCommProtocol.internalIC D := by
  have hX := P.cmi_eq_sum_fixPub D Prod.fst Prod.snd
  have hY := P.cmi_eq_sum_fixPub D Prod.snd Prod.fst
  rw [RandCommProtocol.internalIC_eq, hX, hY, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [RandCommProtocol.internalIC_eq]; ring

/-- Single-coordinate Braverman–Moitra information bound for any randomized protocol on
`Fin 3 × Fin 3` with public and private coins. -/
theorem threeEq_rand_ic_lower (P : RandCommProtocol (Fin 3) (Fin 3) Bool) :
    (∑ a : Fin 3, (1 / 3 : ℝ) * P.acceptProb a a) -
      (∑ p : Fin 3 × Fin 3, (threeEqZeroDist p).toReal * P.acceptProb p.1 p.2) ≤
      8 * P.internalIC threeEqZeroDist := by
  have h1 : (∑ a : Fin 3, (1 / 3 : ℝ) * P.acceptProb a a) =
      ∑ r : Fin P.nPub, (P.pubDist r).toReal *
        (∑ a : Fin 3, (1 / 3 : ℝ) * (P.fixPub r).acceptProb a a) := by
    simp_rw [P.acceptProb_eq_sum_fixPub, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have h0 : (∑ p : Fin 3 × Fin 3, (threeEqZeroDist p).toReal * P.acceptProb p.1 p.2) =
      ∑ r : Fin P.nPub, (P.pubDist r).toReal *
        (∑ p : Fin 3 × Fin 3, (threeEqZeroDist p).toReal * (P.fixPub r).acceptProb p.1 p.2) := by
    simp_rw [P.acceptProb_eq_sum_fixPub, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  rw [h1, h0, ← Finset.sum_sub_distrib, P.internalIC_eq_sum_fixPub, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hr := threeEq_private_ic_lower (P.fixPub r)
  have hnn : 0 ≤ (P.pubDist r).toReal := ENNReal.toReal_nonneg
  nlinarith

/-! ### Direct-sum embedding for `unambigThreeEq` -/

private def embAliceInput {m : ℕ} (i : Fin m) (xPref : Fin i.1 → Fin 3)
    (ySuff : Fin (m - (i.1 + 1)) → Fin 3) (x : Fin 3)
    (bA : Fin (m - (i.1 + 1)) → Bool) : Fin m → Fin 3 :=
  fun k ↦
    if hk : k.1 < i.1 then xPref ⟨k.1, hk⟩
    else if hke : k.1 = i.1 then x
    else tritShift (ySuff ⟨k.1 - (i.1 + 1), by have := k.2; omega⟩)
      (bA ⟨k.1 - (i.1 + 1), by have := k.2; omega⟩)

private def embBobInput {m : ℕ} (i : Fin m) (xPref : Fin i.1 → Fin 3)
    (ySuff : Fin (m - (i.1 + 1)) → Fin 3) (y : Fin 3)
    (bB : Fin i.1 → Bool) : Fin m → Fin 3 :=
  fun k ↦
    if hk : k.1 < i.1 then tritShift (xPref ⟨k.1, hk⟩) (bB ⟨k.1, hk⟩)
    else if hke : k.1 = i.1 then y
    else ySuff ⟨k.1 - (i.1 + 1), by have := k.2; omega⟩

private def embedPrivate {m : ℕ}
    (P : RandCommProtocol (Fin m → Fin 3) (Fin m → Fin 3) Bool) (i : Fin m)
    (xPref : Fin i.1 → Fin 3) (ySuff : Fin (m - (i.1 + 1)) → Fin 3) (rPub : Fin P.nPub) :
    PrivateCoinProtocol (Fin 3) (Fin 3) Bool :=
  let eA := Fintype.equivFin (Fin P.nAlice × (Fin (m - (i.1 + 1)) → Bool))
  let eB := Fintype.equivFin (Fin P.nBob × (Fin i.1 → Bool))
  { nAlice := Fintype.card (Fin P.nAlice × (Fin (m - (i.1 + 1)) → Bool))
    nAlice_pos := by have : Nonempty (Fin P.nAlice) := ⟨⟨0, P.nAlice_pos⟩⟩; exact Fintype.card_pos
    aliceDist := (pmfProd P.aliceDist (pmfUnifBoolVec (m - (i.1 + 1)))).map eA
    nBob := Fintype.card (Fin P.nBob × (Fin i.1 → Bool))
    nBob_pos := by have : Nonempty (Fin P.nBob) := ⟨⟨0, P.nBob_pos⟩⟩; exact Fintype.card_pos
    bobDist := (pmfProd P.bobDist (pmfUnifBoolVec i.1)).map eB
    tree := (P.tree rPub).restrict
      (fun p ↦ (embAliceInput i xPref ySuff p.1 (eA.symm p.2).2, (eA.symm p.2).1))
      (fun q ↦ (embBobInput i xPref ySuff q.1 (eB.symm q.2).2, (eB.symm q.2).1)) }

private abbrev EmbOuter {m : ℕ}
    (P : RandCommProtocol (Fin m → Fin 3) (Fin m → Fin 3) Bool) (i : Fin m) : Type :=
  (Fin i.1 → Fin 3) × (Fin (m - (i.1 + 1)) → Fin 3) × Fin P.nPub

private abbrev EmbInner {m : ℕ}
    (P : RandCommProtocol (Fin m → Fin 3) (Fin m → Fin 3) Bool) (i : Fin m) : Type :=
  (Fin 3 × Fin 3) × (Fin P.nAlice × (Fin (m - (i.1 + 1)) → Bool)) ×
    (Fin P.nBob × (Fin i.1 → Bool))

private def embOuterPMF {m : ℕ}
    (P : RandCommProtocol (Fin m → Fin 3) (Fin m → Fin 3) Bool) (i : Fin m) :
    PMF (EmbOuter P i) :=
  pmfProd (pmfUnifTritVec i.1) (pmfProd (pmfUnifTritVec (m - (i.1 + 1))) P.pubDist)

private def embInnerPMF {m : ℕ}
    (P : RandCommProtocol (Fin m → Fin 3) (Fin m → Fin 3) Bool) (i : Fin m)
    (Di : PMF (Fin 3 × Fin 3)) : PMF (EmbInner P i) :=
  pmfProd Di (pmfProd (pmfProd P.aliceDist (pmfUnifBoolVec (m - (i.1 + 1))))
    (pmfProd P.bobDist (pmfUnifBoolVec i.1)))

private def embAssemble {m : ℕ}
    (P : RandCommProtocol (Fin m → Fin 3) (Fin m → Fin 3) Bool) (i : Fin m) :
    EmbOuter P i × EmbInner P i →
      ((Fin m → Fin 3) × (Fin m → Fin 3)) × (Fin P.nPub × Fin P.nAlice × Fin P.nBob) :=
  fun p ↦
    ((embAliceInput i p.1.1 p.1.2.1 p.2.1.1 p.2.2.1.2,
      embBobInput i p.1.1 p.1.2.1 p.2.1.2 p.2.2.2.2),
     (p.1.2.2, p.2.2.1.1, p.2.2.2.1))

private lemma embAssemble_map_eq {m : ℕ}
    (P : RandCommProtocol (Fin m → Fin 3) (Fin m → Fin 3) Bool) (i : Fin m)
    (Di : PMF (Fin 3 × Fin 3)) :
    (pmfProd (embOuterPMF P i) (embInnerPMF P i Di)).map (embAssemble P i) =
      P.jointPMF (unambigThreeEqCoordDist m i Di) := by
  classical
  ext ⟨⟨X, Y⟩, rPub, rA, rB⟩
  rw [RandCommProtocol.jointPMF_apply, unambigThreeEqCoordDist, pmfPi_pair_map_apply]
  by_cases hne : ∀ k : Fin m, k ≠ i → X k ≠ Y k
  · let xPref : Fin i.1 → Fin 3 := fun k ↦ X ⟨k.1, by omega⟩
    let ySuff : Fin (m - (i.1 + 1)) → Fin 3 := fun k ↦ Y ⟨i.1 + 1 + k.1, by omega⟩
    have hlt_ne : ∀ k : Fin i.1, (⟨k.1, by omega⟩ : Fin m) ≠ i := fun k h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hgt_ne : ∀ k : Fin (m - (i.1 + 1)), (⟨i.1 + 1 + k.1, by omega⟩ : Fin m) ≠ i := fun k h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    let bB : Fin i.1 → Bool := fun k ↦ Classical.choose (exists_tritShift_of_ne (hne _ (hlt_ne k)))
    let bA : Fin (m - (i.1 + 1)) → Bool := fun k ↦
      Classical.choose (exists_tritShift_of_ne (Ne.symm (hne _ (hgt_ne k))))
    have hbB : ∀ k, tritShift (xPref k) (bB k) = Y ⟨k.1, by omega⟩ := fun k ↦
      Classical.choose_spec (exists_tritShift_of_ne (hne _ (hlt_ne k)))
    have hbA : ∀ k, tritShift (ySuff k) (bA k) = X ⟨i.1 + 1 + k.1, by omega⟩ := fun k ↦
      Classical.choose_spec (exists_tritShift_of_ne (Ne.symm (hne _ (hgt_ne k))))
    let p₀ : EmbOuter P i × EmbInner P i := ((xPref, ySuff, rPub), ((X i, Y i), (rA, bA), (rB, bB)))
    have hp₀ : embAssemble P i p₀ = ((X, Y), rPub, rA, rB) := by
      refine Prod.ext (Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)) rfl
      · dsimp only [embAssemble, embAliceInput, p₀]
        by_cases h1 : k.1 < i.1
        · simp [h1, xPref]
        · by_cases h2 : k.1 = i.1
          · simp only [h2, lt_irrefl, ↓reduceDIte]; exact congrArg X (Fin.ext h2.symm)
          · simp only [h1, h2, ↓reduceDIte]; rw [hbA]; exact congrArg X (Fin.ext (by dsimp; omega))
      · dsimp only [embAssemble, embBobInput, p₀]
        by_cases h1 : k.1 < i.1
        · simp only [h1, ↓reduceDIte]; rw [hbB]
        · by_cases h2 : k.1 = i.1
          · simp only [h2, lt_irrefl, ↓reduceDIte]; exact congrArg Y (Fin.ext h2.symm)
          · simp only [h1, h2, ↓reduceDIte]; exact congrArg Y (Fin.ext (by dsimp; omega))
    rw [PMF.map_apply, tsum_eq_single p₀]
    · simp only [hp₀, ↓reduceIte, p₀, pmfProd_apply, embOuterPMF, embInnerPMF,
        pmfUnifTritVec_apply, pmfUnifBoolVec_apply]
      have hprod : (∏ k : Fin m, (if k = i then Di else threeEqZeroDist) (X k, Y k)) =
          Di (X i, Y i) * ((6 : ℝ≥0∞)⁻¹) ^ (m - 1) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]; congr 1
        have hval : ∀ k ∈ Finset.univ.erase i,
            (if k = i then Di else threeEqZeroDist) (X k, Y k) = (6 : ℝ≥0∞)⁻¹ := fun k hk ↦ by
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          simp [hki, threeEqZeroDist_apply, hne k hki]
        rw [Finset.prod_congr rfl hval, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [hprod]
      have h6 : ((3 : ℝ≥0∞)⁻¹) ^ i.1 * ((3 : ℝ≥0∞)⁻¹) ^ (m - (i.1 + 1)) *
          (((2 : ℝ≥0∞)⁻¹) ^ (m - (i.1 + 1)) * ((2 : ℝ≥0∞)⁻¹) ^ i.1) = ((6 : ℝ≥0∞)⁻¹) ^ (m - 1) := by
        have hexp : i.1 + (m - (i.1 + 1)) = m - 1 := by have := i.2; omega
        have h32 : (3 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (6 : ℝ≥0∞)⁻¹ := by
          rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
        rw [← h32, mul_pow, ← hexp, pow_add, pow_add]; ring
      rw [← h6]; ring
    · rintro ⟨⟨xP', yS', rP'⟩, ⟨⟨x', y'⟩, ⟨rA', bA'⟩, ⟨rB', bB'⟩⟩⟩ hne_p
      have hneq : ((X, Y), rPub, rA, rB) ≠
          embAssemble P i ((xP', yS', rP'), ((x', y'), (rA', bA'), (rB', bB'))) := by
        intro h; apply hne_p
        rcases Prod.mk.inj h with ⟨hXY, hC⟩; rcases Prod.mk.inj hC with ⟨hrP, hAB⟩
        rcases Prod.mk.inj hAB with ⟨hrA, hrB⟩; rcases Prod.mk.inj hXY with ⟨hX, hY⟩
        have hxP : xP' = xPref := funext fun k ↦ by
          simpa [embAliceInput, k.2] using (congrFun hX ⟨k.1, by omega⟩).symm
        have hyS : yS' = ySuff := funext fun k ↦ by
          have hk := (congrFun hY ⟨i.1 + 1 + k.1, by omega⟩).symm
          have h1 : ¬ (i.1 + 1 + k.1 < i.1) := by omega
          have h2 : i.1 + 1 + k.1 ≠ i.1 := by omega
          have hidx : (⟨i.1 + 1 + k.1 - (i.1 + 1), by have := k.2; omega⟩ :
              Fin (m - (i.1 + 1))) = k := Fin.ext (by dsimp; omega)
          simp only [embBobInput, h1, h2, ↓reduceDIte, hidx] at hk; exact hk
        have hx' : x' = X i := by simpa [embAliceInput] using (congrFun hX i).symm
        have hy' : y' = Y i := by simpa [embBobInput] using (congrFun hY i).symm
        have hbB' : bB' = bB := funext fun k ↦ by
          have hk := (congrFun hY ⟨k.1, by omega⟩).symm
          simp only [embBobInput, k.2, ↓reduceDIte, hxP] at hk
          exact tritShift_inj (xPref k) (hk.trans (hbB k).symm)
        have hbA' : bA' = bA := funext fun k ↦ by
          have hk := (congrFun hX ⟨i.1 + 1 + k.1, by omega⟩).symm
          have h1 : ¬ (i.1 + 1 + k.1 < i.1) := by omega
          have h2 : i.1 + 1 + k.1 ≠ i.1 := by omega
          have hidx : (⟨i.1 + 1 + k.1 - (i.1 + 1), by have := k.2; omega⟩ :
              Fin (m - (i.1 + 1))) = k := Fin.ext (by dsimp; omega)
          simp only [embAliceInput, h1, h2, ↓reduceDIte, hidx, hyS] at hk
          exact tritShift_inj (ySuff k) (hk.trans (hbA k).symm)
        subst hxP hyS hx' hy' hbB' hbA' hrP hrA hrB; rfl
      simp [hneq]
  · push Not at hne; obtain ⟨k, hki, hkeq⟩ := hne
    have hprod0 : (∏ j : Fin m, (if j = i then Di else threeEqZeroDist) (X j, Y j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hki, threeEqZeroDist_apply, hkeq])
    rw [hprod0, zero_mul, PMF.map_apply, tsum_eq_zero_iff]
    rintro ⟨⟨xP', yS', rP'⟩, ⟨⟨x', y'⟩, ⟨rA', bA'⟩, ⟨rB', bB'⟩⟩⟩
    have hneq : ((X, Y), rPub, rA, rB) ≠
        embAssemble P i ((xP', yS', rP'), ((x', y'), (rA', bA'), (rB', bB'))) := by
      intro h; rcases Prod.mk.inj h with ⟨hXY, _⟩; rcases Prod.mk.inj hXY with ⟨hX, hY⟩
      have hXk := congrFun hX k; have hYk := congrFun hY k
      dsimp only [embAssemble, embAliceInput, embBobInput] at hXk hYk
      by_cases hlt : k.1 < i.1
      · simp only [hlt, ↓reduceDIte] at hXk hYk
        exact tritShift_ne (xP' ⟨k.1, hlt⟩) (bB' ⟨k.1, hlt⟩) (hYk.symm.trans (hkeq.symm.trans hXk))
      · have hne_val : k.1 ≠ i.1 := fun he ↦ hki (Fin.ext he)
        simp only [hlt, hne_val, ↓reduceDIte] at hXk hYk
        exact tritShift_ne (yS' ⟨k.1 - (i.1 + 1), by have := k.2; omega⟩)
          (bA' ⟨k.1 - (i.1 + 1), by have := k.2; omega⟩) (hXk.symm.trans (hkeq.trans hYk))
    simp [hneq]

private lemma embedPrivate_acceptProb_eq {m : ℕ}
    (P : RandCommProtocol (Fin m → Fin 3) (Fin m → Fin 3) Bool) (i : Fin m)
    (w : EmbOuter P i) (x y : Fin 3) :
    (embedPrivate P i w.1 w.2.1 w.2.2).acceptProb x y =
      ∑ rAB : (Fin P.nAlice × (Fin (m - (i.1 + 1)) → Bool)) × (Fin P.nBob × (Fin i.1 → Bool)),
        if (P.tree w.2.2).reachLabel
            (embAliceInput i w.1 w.2.1 x rAB.1.2, rAB.1.1)
            (embBobInput i w.1 w.2.1 y rAB.2.2, rAB.2.1) = true then
          ((pmfProd P.aliceDist (pmfUnifBoolVec (m - (i.1 + 1)))) rAB.1).toReal *
          ((pmfProd P.bobDist (pmfUnifBoolVec i.1)) rAB.2).toReal
        else 0 := by
  classical
  let Q := embedPrivate P i w.1 w.2.1 w.2.2
  let eA := Fintype.equivFin (Fin P.nAlice × (Fin (m - (i.1 + 1)) → Bool))
  let eB := Fintype.equivFin (Fin P.nBob × (Fin i.1 → Bool))
  let eAB : (Fin P.nAlice × (Fin (m - (i.1 + 1)) → Bool)) × (Fin P.nBob × (Fin i.1 → Bool)) ≃
      Fin Q.nAlice × Fin Q.nBob := Equiv.prodCongr eA eB
  change Q.acceptProb x y = _
  rw [PrivateCoinProtocol.acceptProb_eq, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun r _ ↦ by
      split_ifs; · exact PMF.apply_ne_top _ r
      · exact ENNReal.zero_ne_top), ← Equiv.sum_comp eAB]
  refine Finset.sum_congr rfl fun rAB _ ↦ ?_
  have hA : Q.aliceDist (eA rAB.1) =
    (pmfProd P.aliceDist (pmfUnifBoolVec (m - (i.1 + 1)))) rAB.1 := by
    change ((pmfProd P.aliceDist (pmfUnifBoolVec (m - (i.1 + 1)))).map eA) (eA rAB.1) = _
    rw [pmf_map_equiv_apply, Equiv.symm_apply_apply]
  have hB : Q.bobDist (eB rAB.2) = (pmfProd P.bobDist (pmfUnifBoolVec i.1)) rAB.2 := by
    change ((pmfProd P.bobDist (pmfUnifBoolVec i.1)).map eB) (eB rAB.2) = _
    rw [pmf_map_equiv_apply, Equiv.symm_apply_apply]
  have hreach : Q.tree.reachLabel (x, eA rAB.1) (y, eB rAB.2) = (P.tree w.2.2).reachLabel
      (embAliceInput i w.1 w.2.1 x rAB.1.2, rAB.1.1)
      (embBobInput i w.1 w.2.1 y rAB.2.2, rAB.2.1) := by simp [Q, embedPrivate, eA, eB]
  have hprod : (pmfProd Q.aliceDist Q.bobDist) (eAB rAB) =
      (pmfProd P.aliceDist (pmfUnifBoolVec (m - (i.1 + 1)))) rAB.1 *
      (pmfProd P.bobDist (pmfUnifBoolVec i.1)) rAB.2 := by
    change (pmfProd Q.aliceDist Q.bobDist) (eA rAB.1, eB rAB.2) = _
    rw [pmfProd_apply Q.aliceDist Q.bobDist (eA rAB.1) (eB rAB.2), hA, hB]
  have hreach' : Q.tree.reachLabel (x, (eAB rAB).1) (y, (eAB rAB).2) =
      (P.tree w.2.2).reachLabel
        (embAliceInput i w.1 w.2.1 x rAB.1.2, rAB.1.1)
        (embBobInput i w.1 w.2.1 y rAB.2.2, rAB.2.1) := hreach
  rw [hreach', hprod]
  by_cases h : (P.tree w.2.2).reachLabel (embAliceInput i w.1 w.2.1 x rAB.1.2, rAB.1.1)
      (embBobInput i w.1 w.2.1 y rAB.2.2, rAB.2.1) = true
  · simp [h, ENNReal.toReal_mul]
  · rw [Bool.eq_false_iff.mpr h]; simp

private lemma embedPrivate_avg_acceptProb {m : ℕ}
    (P : RandCommProtocol (Fin m → Fin 3) (Fin m → Fin 3) Bool) (i : Fin m)
    (Di : PMF (Fin 3 × Fin 3)) :
    ∑ w : EmbOuter P i, (embOuterPMF P i w).toReal *
        (∑ xy : Fin 3 × Fin 3, (Di xy).toReal *
          (embedPrivate P i w.1 w.2.1 w.2.2).acceptProb xy.1 xy.2) =
      ∑ XY : (Fin m → Fin 3) × (Fin m → Fin 3),
        (unambigThreeEqCoordDist m i Di XY).toReal * P.acceptProb XY.1 XY.2 := by
  let M := pmfProd (embOuterPMF P i) (embInnerPMF P i Di)
  have h1 : (M.map fun p ↦ (P.tree (embAssemble P i p).2.1).reachLabel
      ((embAssemble P i p).1.1, (embAssemble P i p).2.2.1)
      ((embAssemble P i p).1.2, (embAssemble P i p).2.2.2)) true =
      ((P.jointPMF (unambigThreeEqCoordDist m i Di)).map fun ω ↦
        (P.tree ω.2.1).reachLabel (ω.1.1, ω.2.2.1) (ω.1.2, ω.2.2.2)) true := by
    rw [← embAssemble_map_eq P i Di, PMF.map_comp]; rfl
  have hR : (((P.jointPMF (unambigThreeEqCoordDist m i Di)).map fun ω ↦
      (P.tree ω.2.1).reachLabel (ω.1.1, ω.2.2.1) (ω.1.2, ω.2.2.2)) true).toReal =
      ∑ XY : (Fin m → Fin 3) × (Fin m → Fin 3),
        (unambigThreeEqCoordDist m i Di XY).toReal * P.acceptProb XY.1 XY.2 := by
    simp only [PMF.map_apply, tsum_fintype]
    rw [ENNReal.toReal_sum (fun ω _ ↦ by
      split_ifs; · exact PMF.apply_ne_top _ ω
      · exact ENNReal.zero_ne_top), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun XY _ ↦ ?_
    rw [RandCommProtocol.acceptProb_eq, RandCommProtocol.outputProb_eq_sum]
    simp_rw [Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun rPub _ ↦ Finset.sum_congr rfl fun rA _ ↦
      Finset.sum_congr rfl fun rB _ ↦ ?_
    by_cases h : (P.tree rPub).reachLabel (XY.1, rA) (XY.2, rB) = true
    · simp [h, RandCommProtocol.jointPMF_apply, ENNReal.toReal_mul, mul_assoc]
    · simp [h]
  have hL : ((M.map fun p ↦ (P.tree (embAssemble P i p).2.1).reachLabel
      ((embAssemble P i p).1.1, (embAssemble P i p).2.2.1)
      ((embAssemble P i p).1.2, (embAssemble P i p).2.2.2)) true).toReal =
      ∑ w : EmbOuter P i, (embOuterPMF P i w).toReal *
        (∑ xy : Fin 3 × Fin 3, (Di xy).toReal *
          (embedPrivate P i w.1 w.2.1 w.2.2).acceptProb xy.1 xy.2) := by
    simp only [PMF.map_apply, tsum_fintype]
    rw [ENNReal.toReal_sum (fun p _ ↦ by
      split_ifs; · exact PMF.apply_ne_top M p
      · exact ENNReal.zero_ne_top), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun xy _ ↦ ?_
    rw [embedPrivate_acceptProb_eq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨rA', rB'⟩ _ ↦ ?_
    by_cases h : (P.tree w.2.2).reachLabel
        (embAliceInput i w.1 w.2.1 xy.1 rA'.2, rA'.1)
        (embBobInput i w.1 w.2.1 xy.2 rB'.2, rB'.1) = true
    · simp only [M, embInnerPMF, embAssemble, pmfProd_apply, h, ↓reduceIte, ENNReal.toReal_mul]
    · simp [embAssemble, h]
  rw [← hL, ← hR, h1]

private lemma embedPrivate_inner_cmi {m : ℕ}
    (P : RandCommProtocol (Fin m → Fin 3) (Fin m → Fin 3) Bool) (i : Fin m)
    (w : EmbOuter P i) {α β : Type*} [Fintype α] [Fintype β]
    (U : Fin 3 × Fin 3 → α) (V : Fin 3 × Fin 3 → β) :
    condMutualInfoRVBits (embInnerPMF P i threeEqZeroDist)
      (fun u ↦ (⟨w.2.2, (P.tree w.2.2).leafIndex
        (embAliceInput i w.1 w.2.1 u.1.1 u.2.1.2, u.2.1.1)
        (embBobInput i w.1 w.2.1 u.1.2 u.2.2.2, u.2.2.1)⟩ : P.Transcript))
      (fun u ↦ U u.1) (fun u ↦ V u.1) =
    condMutualInfoRVBits ((embedPrivate P i w.1 w.2.1 w.2.2).toRandCommProtocol.jointPMF
        threeEqZeroDist)
      (embedPrivate P i w.1 w.2.1 w.2.2).toRandCommProtocol.runTranscript
      (fun ω ↦ U ω.1) (fun ω ↦ (V ω.1, ω.2.1)) := by
  let Q := embedPrivate P i w.1 w.2.1 w.2.2
  rw [privateCoin_cmi_eq Q threeEqZeroDist U V]
  let eA := Fintype.equivFin (Fin P.nAlice × (Fin (m - (i.1 + 1)) → Bool))
  let eB := Fintype.equivFin (Fin P.nBob × (Fin i.1 → Bool))
  let φw : EmbInner P i ≃ (Fin 3 × Fin 3) × (Fin Q.nAlice × Fin Q.nBob) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr eA eB)
  have hmapw : (embInnerPMF P i threeEqZeroDist).map φw =
      pmfProd threeEqZeroDist (pmfProd Q.aliceDist Q.bobDist) := by
    ext ⟨xy, rA', rB'⟩
    rw [pmf_map_equiv_apply, pmfProd_apply, pmfProd_apply]
    have hA : Q.aliceDist rA' =
        (pmfProd P.aliceDist (pmfUnifBoolVec (m - (i.1 + 1)))) (eA.symm rA') :=
      pmf_map_equiv_apply _ eA rA'
    have hB : Q.bobDist rB' = (pmfProd P.bobDist (pmfUnifBoolVec i.1)) (eB.symm rB') :=
      pmf_map_equiv_apply _ eB rB'
    have hφ : φw.symm (xy, rA', rB') = (xy, (eA.symm rA', eB.symm rB')) := rfl
    rw [hφ, embInnerPMF, pmfProd_apply, pmfProd_apply, hA, hB]
  rw [← hmapw, condMutualInfoRVBits_map]
  have hinj1 : Function.Injective (fun idx : Fin (P.tree w.2.2).numLeaves ↦
      (⟨w.2.2, idx⟩ : P.Transcript)) := fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2
  have h1 := condMutualInfoRVBits_comp_inj_left (embInnerPMF P i threeEqZeroDist) hinj1
    (fun u ↦ (P.tree w.2.2).leafIndex
      (embAliceInput i w.1 w.2.1 u.1.1 u.2.1.2, u.2.1.1)
      (embBobInput i w.1 w.2.1 u.1.2 u.2.2.2, u.2.2.1))
    (fun u ↦ U u.1) (fun u ↦ V u.1)
  have hcast : ∀ u : EmbInner P i,
      Fin.cast ((P.tree w.2.2).numLeaves_restrict _ _)
        (Q.tree.leafIndex (u.1.1, eA u.2.1) (u.1.2, eB u.2.2)) =
      (P.tree w.2.2).leafIndex
        (embAliceInput i w.1 w.2.1 u.1.1 u.2.1.2, u.2.1.1)
        (embBobInput i w.1 w.2.1 u.1.2 u.2.2.2, u.2.2.1) := fun u ↦ Fin.ext <| by
    change (Q.tree.leafIndex (u.1.1, eA u.2.1) (u.1.2, eB u.2.2)).1 = _
    simpa [Q, embedPrivate, eA, eB] using commTree_leafIndex_restrict_val (P.tree w.2.2)
      (fun p : Fin 3 × Fin Q.nAlice ↦
        (embAliceInput i w.1 w.2.1 p.1 (eA.symm p.2).2, (eA.symm p.2).1))
      (fun q : Fin 3 × Fin Q.nBob ↦
        (embBobInput i w.1 w.2.1 q.1 (eB.symm q.2).2, (eB.symm q.2).1))
      (u.1.1, eA u.2.1) (u.1.2, eB u.2.2)
  have h3 := condMutualInfoRVBits_comp_inj_left (embInnerPMF P i threeEqZeroDist)
    (Fin.cast_injective ((P.tree w.2.2).numLeaves_restrict _ _))
    (fun u ↦ Q.tree.leafIndex (u.1.1, eA u.2.1) (u.1.2, eB u.2.2))
    (fun u ↦ U u.1) (fun u ↦ V u.1)
  rw [show (Fin.cast ((P.tree w.2.2).numLeaves_restrict _ _) ∘
      fun u : EmbInner P i ↦ Q.tree.leafIndex (u.1.1, eA u.2.1) (u.1.2, eB u.2.2)) = _
    from funext hcast] at h3
  exact h1.trans h3

private lemma embedPrivate_avg_internalIC {m : ℕ}
    (P : RandCommProtocol (Fin m → Fin 3) (Fin m → Fin 3) Bool) (i : Fin m) :
    let Pjoint := P.jointPMF (unambigThreeEqZeroDist m)
    ∑ w : EmbOuter P i, (embOuterPMF P i w).toReal *
        (embedPrivate P i w.1 w.2.1 w.2.2).toRandCommProtocol.internalIC threeEqZeroDist =
      condMutualInfoRVBits Pjoint P.runTranscript (fun ω ↦ ω.1.1 i)
        (fun ω ↦ (fun j : Fin i.1 ↦ ω.1.1 ⟨j.1, by omega⟩,
                  fun j : Fin (m - i.1) ↦ ω.1.2 ⟨i.1 + j.1, by omega⟩, ω.2.1)) +
      condMutualInfoRVBits Pjoint P.runTranscript (fun ω ↦ ω.1.2 i)
        (fun ω ↦ (fun j : Fin (i.1 + 1) ↦ ω.1.1 ⟨j.1, by omega⟩,
                  fun j : Fin (m - (i.1 + 1)) ↦ ω.1.2 ⟨i.1 + 1 + j.1, by omega⟩, ω.2.1)) := by
  intro Pjoint
  have hD0 : unambigThreeEqCoordDist m i threeEqZeroDist = unambigThreeEqZeroDist m := by
    ext ⟨x, y⟩; rw [unambigThreeEqCoordDist, pmfPi_pair_map_apply, unambigThreeEqZeroDist_apply]
    exact Finset.prod_congr rfl fun k _ ↦ by split_ifs <;> rfl
  let M : PMF (EmbOuter P i × EmbInner P i) :=
    pmfProd (embOuterPMF P i) (embInnerPMF P i threeEqZeroDist)
  have hmap : M.map (embAssemble P i) = Pjoint := by
    simpa [Pjoint, hD0] using embAssemble_map_eq P i threeEqZeroDist
  have hX : ∑ w : EmbOuter P i, (embOuterPMF P i w).toReal *
        condMutualInfoRVBits ((embedPrivate P i w.1 w.2.1 w.2.2).toRandCommProtocol.jointPMF
            threeEqZeroDist)
          (embedPrivate P i w.1 w.2.1 w.2.2).toRandCommProtocol.runTranscript
          (fun ω ↦ ω.1.1) (fun ω ↦ (ω.1.2, ω.2.1)) =
      condMutualInfoRVBits Pjoint P.runTranscript (fun ω ↦ ω.1.1 i)
        (fun ω ↦ (fun j : Fin i.1 ↦ ω.1.1 ⟨j.1, by omega⟩,
                  fun j : Fin (m - i.1) ↦ ω.1.2 ⟨i.1 + j.1, by omega⟩, ω.2.1)) := by
    have hbind := condMutualInfoRVBits_bind_right_dep (embOuterPMF P i)
      (fun _ ↦ embInnerPMF P i threeEqZeroDist)
      (fun w u ↦ P.runTranscript (embAssemble P i (w, u))) (fun _ u ↦ u.1.1) (fun _ u ↦ u.1.2)
    have hL : (∑ w : EmbOuter P i, (embOuterPMF P i w).toReal *
          condMutualInfoRVBits ((embedPrivate P i w.1 w.2.1 w.2.2).toRandCommProtocol.jointPMF
              threeEqZeroDist)
            (embedPrivate P i w.1 w.2.1 w.2.2).toRandCommProtocol.runTranscript
            (fun ω ↦ ω.1.1) (fun ω ↦ (ω.1.2, ω.2.1))) =
        condMutualInfoRVBits M (fun p ↦ P.runTranscript (embAssemble P i p))
          (fun p ↦ p.2.1.1) (fun p ↦ (p.1, p.2.1.2)) := by
      rw [show condMutualInfoRVBits M _ _ _ = _ from hbind]
      exact Finset.sum_congr rfl fun w _ ↦
        congrArg ((embOuterPMF P i w).toReal * ·)
          (embedPrivate_inner_cmi P i w Prod.fst Prod.snd).symm
    rw [hL, ← hmap, condMutualInfoRVBits_map]
    let eW : EmbOuter P i × Fin 3 ≃
        (Fin i.1 → Fin 3) × (Fin (m - i.1) → Fin 3) × Fin P.nPub :=
      { toFun := fun p ↦ (p.1.1,
          fun j ↦ if hj : j.1 = 0 then p.2
            else p.1.2.1 ⟨j.1 - 1, by have := j.2; have := i.2; omega⟩, p.1.2.2)
        invFun := fun q ↦ ((q.1, fun j ↦ q.2.1 ⟨j.1 + 1, by have := j.2; have := i.2; omega⟩,
          q.2.2), q.2.1 ⟨0, by have := i.2; omega⟩)
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦
          Prod.ext (Prod.ext rfl (Prod.ext (funext fun j ↦ by
            dsimp only
            simp only [Nat.add_one_ne_zero, ↓reduceDIte]
            exact congrArg _ (Fin.ext (Nat.add_sub_cancel j.1 1))) rfl)) (by simp)
        right_inv := fun ⟨_, yge, _⟩ ↦ Prod.ext rfl (Prod.ext (funext fun j ↦ by
          by_cases hj : j.1 = 0
          · simp only [hj, ↓reduceDIte]; exact congrArg yge (Fin.ext hj.symm)
          · simp only [hj, ↓reduceDIte]; exact congrArg yge (Fin.ext (by dsimp; omega))) rfl) }
    have hU : ((fun ω ↦ ω.1.1 i) ∘ embAssemble P i) = fun p ↦ p.2.1.1 := by
      ext p; simp [embAssemble, embAliceInput]
    have hW : ((fun ω ↦ (fun j : Fin i.1 ↦ ω.1.1 ⟨j.1, by omega⟩,
        fun j : Fin (m - i.1) ↦ ω.1.2 ⟨i.1 + j.1, by omega⟩, ω.2.1)) ∘ embAssemble P i) =
        eW ∘ fun p ↦ (p.1, p.2.1.2) := by
      refine funext fun p ↦ Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun j ↦ ?_) rfl)
      · simp [embAssemble, embAliceInput, eW]
      · dsimp only [Function.comp_apply, embAssemble, embBobInput, eW, Equiv.coe_fn_mk]
        by_cases hj : j.1 = 0
        · simp [hj]
        · have h1 : ¬ (i.1 + j.1 < i.1) := by omega
          have h2 : i.1 + j.1 ≠ i.1 := by omega
          simp only [hj, h1, h2, ↓reduceDIte]; exact congrArg p.1.2.1 (Fin.ext (by dsimp; omega))
    rw [hU, hW, condMutualInfoRVBits_comp_equiv_right]; rfl
  have hY : ∑ w : EmbOuter P i, (embOuterPMF P i w).toReal *
        condMutualInfoRVBits ((embedPrivate P i w.1 w.2.1 w.2.2).toRandCommProtocol.jointPMF
            threeEqZeroDist)
          (embedPrivate P i w.1 w.2.1 w.2.2).toRandCommProtocol.runTranscript
          (fun ω ↦ ω.1.2) (fun ω ↦ (ω.1.1, ω.2.1)) =
      condMutualInfoRVBits Pjoint P.runTranscript (fun ω ↦ ω.1.2 i)
        (fun ω ↦ (fun j : Fin (i.1 + 1) ↦ ω.1.1 ⟨j.1, by omega⟩,
                  fun j : Fin (m - (i.1 + 1)) ↦ ω.1.2 ⟨i.1 + 1 + j.1, by omega⟩, ω.2.1)) := by
    have hbind := condMutualInfoRVBits_bind_right_dep (embOuterPMF P i)
      (fun _ ↦ embInnerPMF P i threeEqZeroDist)
      (fun w u ↦ P.runTranscript (embAssemble P i (w, u))) (fun _ u ↦ u.1.2) (fun _ u ↦ u.1.1)
    have hL : (∑ w : EmbOuter P i, (embOuterPMF P i w).toReal *
          condMutualInfoRVBits ((embedPrivate P i w.1 w.2.1 w.2.2).toRandCommProtocol.jointPMF
              threeEqZeroDist)
            (embedPrivate P i w.1 w.2.1 w.2.2).toRandCommProtocol.runTranscript
            (fun ω ↦ ω.1.2) (fun ω ↦ (ω.1.1, ω.2.1))) =
        condMutualInfoRVBits M (fun p ↦ P.runTranscript (embAssemble P i p))
          (fun p ↦ p.2.1.2) (fun p ↦ (p.1, p.2.1.1)) := by
      rw [show condMutualInfoRVBits M _ _ _ = _ from hbind]
      exact Finset.sum_congr rfl fun w _ ↦
        congrArg ((embOuterPMF P i w).toReal * ·)
          (embedPrivate_inner_cmi P i w Prod.snd Prod.fst).symm
    rw [hL, ← hmap, condMutualInfoRVBits_map]
    let eW : EmbOuter P i × Fin 3 ≃
        (Fin (i.1 + 1) → Fin 3) × (Fin (m - (i.1 + 1)) → Fin 3) × Fin P.nPub :=
      { toFun := fun p ↦ (Fin.snoc p.1.1 p.2, p.1.2.1, p.1.2.2)
        invFun := fun q ↦ ((Fin.init q.1, q.2.1, q.2.2), q.1 (Fin.last i.1))
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ Prod.ext (Prod.ext (funext fun _ ↦ by simp) rfl) (by simp)
        right_inv := fun ⟨_, _, _⟩ ↦ Prod.ext (funext fun j ↦
          Fin.lastCases (by simp) (fun _ ↦ by simp [Fin.init]) j) rfl }
    have hV : ((fun ω ↦ ω.1.2 i) ∘ embAssemble P i) = fun p ↦ p.2.1.2 := by
      ext p; simp [embAssemble, embBobInput]
    have hW : ((fun ω ↦ (fun j : Fin (i.1 + 1) ↦ ω.1.1 ⟨j.1, by omega⟩,
        fun j : Fin (m - (i.1 + 1)) ↦ ω.1.2 ⟨i.1 + 1 + j.1, by omega⟩, ω.2.1)) ∘
        embAssemble P i) = eW ∘ fun p ↦ (p.1, p.2.1.1) := by
      refine funext fun p ↦ Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun j ↦ ?_) rfl)
      · dsimp only [Function.comp_apply, embAssemble, embAliceInput, eW, Equiv.coe_fn_mk]
        refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · simp
        · simp [k.2]
      · dsimp only [Function.comp_apply, embAssemble, embBobInput, eW, Equiv.coe_fn_mk]
        have h1 : ¬ (i.1 + 1 + j.1 < i.1) := by omega
        have h2 : i.1 + 1 + j.1 ≠ i.1 := by omega
        simp only [h1, h2, ↓reduceDIte]; exact congrArg p.1.2.1 (Fin.ext (by dsimp; omega))
    rw [hV, hW, condMutualInfoRVBits_comp_equiv_right]; rfl
  rw [← hX, ← hY, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [RandCommProtocol.internalIC_eq]; ring

/-- **Braverman–Moitra internal information complexity lower bound for `unambigThreeEq`** (§4.1):
any protocol with distributional accuracy $1 / 2 + \varepsilon$ on `unambigThreeEqBalancedDist m`
has internal information cost at least $\frac{1}{4} \varepsilon m$ under
`unambigThreeEqZeroDist m`. -/
theorem braverman_moitra_unambigThreeEq_ic (m : ℕ) (hm : 0 < m) {ε : ℝ}
    (_hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    (1 / 4 : ℝ) * ε * (m : ℝ) ≤
      distInfoComplexity (1 / 2 + ε) (unambigThreeEqBalancedDist m hm)
        (unambigThreeEqZeroDist m) (unambigThreeEq m) := by
  refine le_distInfoComplexity_of_forall (by linarith) fun P hP ↦ ?_
  have hadv : 2 * ε ≤
      (∑ XY : (Fin m → Fin 3) × (Fin m → Fin 3),
        (unambigThreeEqOneDist m hm XY).toReal * P.acceptProb XY.1 XY.2) -
      (∑ XY : (Fin m → Fin 3) × (Fin m → Fin 3),
        (unambigThreeEqZeroDist m XY).toReal * P.acceptProb XY.1 XY.2) := by
    rw [RandCommProtocol.isDistCorrect_iff] at hP
    have hsplit : ∑ XY : (Fin m → Fin 3) × (Fin m → Fin 3),
        (unambigThreeEqBalancedDist m hm XY).toReal *
          P.outputProb XY.1 XY.2 ((unambigThreeEq m).eval XY) =
        (1 / 2 : ℝ) * (∑ XY, (unambigThreeEqZeroDist m XY).toReal * (1 - P.acceptProb XY.1 XY.2)) +
        (1 / 2 : ℝ) * (∑ XY, (unambigThreeEqOneDist m hm XY).toReal * P.acceptProb XY.1 XY.2) := by
      simp only [unambigThreeEqBalancedDist, pmfMixHalf_apply, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum]
      congr 1
      · congr 1; refine Finset.sum_congr rfl fun XY _ ↦ ?_
        by_cases h0 : unambigThreeEqZeroDist m XY = 0
        · simp [h0]
        · rw [(unambigThreeEqZeroDist_support m XY h0).2, P.outputProb_false_eq_one_sub]
      · congr 1; refine Finset.sum_congr rfl fun XY _ ↦ ?_
        by_cases h1 : unambigThreeEqOneDist m hm XY = 0
        · simp [h1]
        · rw [(unambigThreeEqOneDist_support m hm XY h1).2, RandCommProtocol.acceptProb_eq]
    have h0sub : ∑ XY : (Fin m → Fin 3) × (Fin m → Fin 3),
        (unambigThreeEqZeroDist m XY).toReal * (1 - P.acceptProb XY.1 XY.2) =
        1 - ∑ XY, (unambigThreeEqZeroDist m XY).toReal * P.acceptProb XY.1 XY.2 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_pmf_toReal]
    linarith
  have hone_avg : (∑ XY : (Fin m → Fin 3) × (Fin m → Fin 3),
      (unambigThreeEqOneDist m hm XY).toReal * P.acceptProb XY.1 XY.2) =
      (1 / (m : ℝ)) * ∑ i : Fin m,
        ∑ XY : (Fin m → Fin 3) × (Fin m → Fin 3),
          (unambigThreeEqCoordDist m i threeEqOneDist XY).toReal * P.acceptProb XY.1 XY.2 := by
    have hpt : ∀ XY : (Fin m → Fin 3) × (Fin m → Fin 3),
        (unambigThreeEqOneDist m hm XY).toReal =
          (1 / (m : ℝ)) * ∑ i : Fin m, (unambigThreeEqCoordDist m i threeEqOneDist XY).toReal := by
      intro XY
      simp only [unambigThreeEqOneDist, PMF.bind_apply, tsum_fintype, pmfUnifFin_apply]
      rw [ENNReal.toReal_sum (fun i _ ↦ ENNReal.mul_ne_top (by simp [hm.ne'])
        (PMF.apply_ne_top _ XY)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
    simp_rw [hpt, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  have hcoord_le : ∀ i : Fin m,
      (∑ XY, (unambigThreeEqCoordDist m i threeEqOneDist XY).toReal * P.acceptProb XY.1 XY.2) -
      (∑ XY, (unambigThreeEqZeroDist m XY).toReal * P.acceptProb XY.1 XY.2) ≤
      8 * (condMutualInfoRVBits (P.jointPMF (unambigThreeEqZeroDist m)) P.runTranscript
            (fun ω ↦ ω.1.1 i)
            (fun ω ↦ (fun j : Fin i.1 ↦ ω.1.1 ⟨j.1, by omega⟩,
                      fun j : Fin (m - i.1) ↦ ω.1.2 ⟨i.1 + j.1, by omega⟩, ω.2.1)) +
           condMutualInfoRVBits (P.jointPMF (unambigThreeEqZeroDist m)) P.runTranscript
            (fun ω ↦ ω.1.2 i)
            (fun ω ↦ (fun j : Fin (i.1 + 1) ↦ ω.1.1 ⟨j.1, by omega⟩,
                      fun j : Fin (m - (i.1 + 1)) ↦ ω.1.2 ⟨i.1 + 1 + j.1, by omega⟩, ω.2.1))) := by
    intro i
    have hD0 : unambigThreeEqCoordDist m i threeEqZeroDist = unambigThreeEqZeroDist m := by
      ext ⟨x, y⟩; rw [unambigThreeEqCoordDist, pmfPi_pair_map_apply, unambigThreeEqZeroDist_apply]
      exact Finset.prod_congr rfl fun k _ ↦ by split_ifs <;> rfl
    rw [← embedPrivate_avg_internalIC P i, ← embedPrivate_avg_acceptProb P i threeEqOneDist,
      ← hD0, ← embedPrivate_avg_acceptProb P i threeEqZeroDist,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    have hdiag : (∑ xy : Fin 3 × Fin 3, (threeEqOneDist xy).toReal *
        (embedPrivate P i w.1 w.2.1 w.2.2).acceptProb xy.1 xy.2) =
        ∑ a : Fin 3, (1 / 3 : ℝ) * (embedPrivate P i w.1 w.2.1 w.2.2).acceptProb a a := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, threeEqOneDist_apply]; norm_num
    rw [hdiag]
    have hpriv := threeEq_private_ic_lower (embedPrivate P i w.1 w.2.1 w.2.2)
    have hnn : 0 ≤ (embOuterPMF P i w).toReal := ENNReal.toReal_nonneg
    nlinarith
  have hsum_coord := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord_le i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_coord
  have hds : ∑ i : Fin m,
      (condMutualInfoRVBits (P.jointPMF (unambigThreeEqZeroDist m)) P.runTranscript
        (fun ω ↦ ω.1.1 i)
        (fun ω ↦ (fun j : Fin i.1 ↦ ω.1.1 ⟨j.1, by omega⟩,
                  fun j : Fin (m - i.1) ↦ ω.1.2 ⟨i.1 + j.1, by omega⟩, ω.2.1)) +
       condMutualInfoRVBits (P.jointPMF (unambigThreeEqZeroDist m)) P.runTranscript
        (fun ω ↦ ω.1.2 i)
        (fun ω ↦ (fun j : Fin (i.1 + 1) ↦ ω.1.1 ⟨j.1, by omega⟩,
                  fun j : Fin (m - (i.1 + 1)) ↦ ω.1.2 ⟨i.1 + 1 + j.1, by omega⟩, ω.2.1))) ≤
      P.internalIC (unambigThreeEqZeroDist m) :=
    sum_internalIC_coord_le_internalIC P (fun _ : Fin m ↦ threeEqZeroDist)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsum_zero : (∑ _ : Fin m, ∑ XY : (Fin m → Fin 3) × (Fin m → Fin 3),
      (unambigThreeEqZeroDist m XY).toReal * P.acceptProb XY.1 XY.2) =
      (m : ℝ) * ∑ XY, (unambigThreeEqZeroDist m XY).toReal * P.acceptProb XY.1 XY.2 := by simp
  have hone_mul : (∑ i : Fin m, ∑ XY : (Fin m → Fin 3) × (Fin m → Fin 3),
      (unambigThreeEqCoordDist m i threeEqOneDist XY).toReal * P.acceptProb XY.1 XY.2) =
      (m : ℝ) * ∑ XY, (unambigThreeEqOneDist m hm XY).toReal * P.acceptProb XY.1 XY.2 := by
    rw [hone_avg]; field_simp [hm_pos.ne']
  rw [hsum_zero, hone_mul] at hsum_coord
  nlinarith

/-- Randomized communication complexity lower bound for `unambigThreeEq m` (§4.1):
$\mathrm{R}_{1/2 + \varepsilon}(\mathrm{UNAMBIG\text{-}OR}_m \circ \mathrm{3EQ}^m) \ge
\frac{1}{4} \varepsilon m$. -/
theorem randCC_unambigThreeEq_lower (m : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    (1 / 4 : ℝ) * ε * (m : ℝ) ≤ (randCC (1 / 2 + ε) (unambigThreeEq m) : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · refine le_randCC_of_forall (by linarith) fun P hP ↦ ?_
    have hdist : P.IsDistCorrect (1 / 2 + ε) (unambigThreeEqBalancedDist m hm)
        (unambigThreeEq m) := by
      rw [RandCommProtocol.isDistCorrect_iff]
      calc 1 / 2 + ε = (∑ xy : (Fin m → Fin 3) × (Fin m → Fin 3),
              (unambigThreeEqBalancedDist m hm xy).toReal) * (1 / 2 + ε) := by
            rw [sum_pmf_toReal, one_mul]
        _ = ∑ xy, (unambigThreeEqBalancedDist m hm xy).toReal * (1 / 2 + ε) := Finset.sum_mul ..
        _ ≤ ∑ xy, (unambigThreeEqBalancedDist m hm xy).toReal *
              P.outputProb xy.1 xy.2 ((unambigThreeEq m).eval xy) := by
            refine Finset.sum_le_sum fun xy _ ↦ ?_
            by_cases h0 : (unambigThreeEqBalancedDist m hm xy).toReal = 0
            · simp [h0]
            · refine mul_le_mul_of_nonneg_left (hP xy ?_) ENNReal.toReal_nonneg
              rw [unambigThreeEqBalancedDist, pmfMixHalf_apply] at h0
              by_cases hz : unambigThreeEqZeroDist m xy = 0
              · have ho : unambigThreeEqOneDist m hm xy ≠ 0 :=
                  fun ho ↦ h0 (by simp [hz, ho])
                exact (unambigThreeEqOneDist_support m hm xy ho).1
              · exact (unambigThreeEqZeroDist_support m xy hz).1
    exact ((braverman_moitra_unambigThreeEq_ic m hm hε0 hε).trans
      (distInfoComplexity_le_of_isDistCorrect P hdist)).trans
      (internalIC_le_worstCaseCost P (unambigThreeEqZeroDist m))

end Papers.lipics_ccc_2018_9

end
end

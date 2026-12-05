module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Kenny, "Dugundji systems and a
   retract characterization of effective zero-dimensionality", arXiv:1801.10280 (v5),
   https://arxiv.org/abs/1801.10280. Original paper copyright (c) 2018-2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1801_10280.BaireContGDelta

/-!
# Canonical Representation `η` of Partial Continuous Functions on Baire Space

This module formalizes the canonical total representation `η : (ℕ → ℕ) → F` (`eta`) of partial
continuous functions on Baire space with `Gδ` domain, together with both the `utm` and `smn`
properties from Section 2 of Robert Kenny, *"Dugundji systems and a retract characterization of
effective zero-dimensionality"* (`arXiv:1801.10280v5`).

## Main declarations

- `Papers.arxiv_1801_10280.eta`, `Papers.arxiv_1801_10280.etaRep`,
  `Papers.arxiv_1801_10280.eta_surjective`: canonical total representation `η : (ℕ → ℕ) → F`.
- `Papers.arxiv_1801_10280.exists_utm_eta`,
  `Papers.arxiv_1801_10280.exists_utm_eta_dom_get`: universal Turing machine (`utm`) property.
- `Papers.arxiv_1801_10280.exists_smn_eta`: `smn` (currying) property of `η`.

## Source correspondence

- `short5crev2.tex`, Section 2, L687–710.
-/

public section

open Weihrauch Computability

namespace Papers.arxiv_1801_10280

/-! ### Canonical total representation `η : (ℕ → ℕ) → F`, `utm`, and `smn` -/

section CanonicalEta

private def decodeEtaInstr (c : ℕ) : Option (List ℕ × ℕ × ℕ) :=
  if c = 0 then none else Encodable.decode (c - 1)

private theorem primrec_decodeEtaInstr : Primrec decodeEtaInstr :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const none)
    (Primrec.decode.comp Primrec.pred)

@[simp] private lemma decodeEtaInstr_zero : decodeEtaInstr 0 = none := rfl

@[simp] private lemma decodeEtaInstr_encode_succ (ukb : List ℕ × ℕ × ℕ) :
    decodeEtaInstr (Encodable.encode ukb + 1) = some ukb := by
  dsimp only [decodeEtaInstr]
  rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, Encodable.encodek]

private def etaReady (pList w : List ℕ) (k m : ℕ) : Bool :=
  (decodeEtaInstr (pList.getD m 0)).casesOn true fun ukb ↦
    bif decide (ukb.2.1 = k) then decide (ukb.1.length ≤ w.length) else true

private def etaMatch (pList w : List ℕ) (k m : ℕ) : Bool :=
  (decodeEtaInstr (pList.getD m 0)).casesOn false fun ukb ↦
    decide (ukb.2.1 = k) && decide (ukb.1 <+: w)

private def etaFinite (pList w : List ℕ) (k : ℕ) : Option ℕ :=
  let bound := min pList.length w.length
  let m := (List.range bound).findIdx (etaMatch pList w k)
  bif decide (m < bound) &&
      decide (((List.range (m + 1)).findIdx fun j ↦ !(etaReady pList w k j)) = m + 1) then
    (decodeEtaInstr (pList.getD m 0)).map fun ukb ↦ ukb.2.2
  else none

private lemma findIdx_range_le_of_true {n i : ℕ} {p : ℕ → Bool} (hi : i < n) (hp : p i = true) :
    (List.range n).findIdx p ≤ i := by
  by_contra hgt
  push Not at hgt
  have hnot := List.not_of_lt_findIdx hgt
  have hlen : i < (List.range n).length := by simpa using hi
  rw [List.getElem_range] at hnot
  simp [hp] at hnot

private lemma findIdx_range_eq_of_forall_false {n : ℕ} {p : ℕ → Bool}
    (hall : ∀ j < n, p j = false) : (List.range n).findIdx p = n := by
  have hlen : ((List.range n).findIdx p = (List.range n).length) ↔
      ∀ j ∈ List.range n, p j = false := List.findIdx_eq_length
  simpa using hlen.mpr fun j hj ↦ hall j (List.mem_range.mp hj)

private lemma etaFinite_congr_prefix {p₁ p₂ w₁ w₂ : List ℕ} {k b : ℕ}
    (hp : p₁ <+: p₂) (hw : w₁ <+: w₂) (h : etaFinite p₁ w₁ k = some b) :
    etaFinite p₂ w₂ k = some b := by
  dsimp only [etaFinite] at h ⊢
  set bound₁ := min p₁.length w₁.length
  set bound₂ := min p₂.length w₂.length
  have hb_le : bound₁ ≤ bound₂ := min_le_min hp.length_le hw.length_le
  set m := (List.range bound₁).findIdx (etaMatch p₁ w₁ k)
  cases hcond₁ : (decide (m < bound₁) &&
      decide (((List.range (m + 1)).findIdx fun j ↦ !(etaReady p₁ w₁ k j)) = m + 1)) with
  | false => rw [hcond₁] at h; simp at h
  | true =>
    rw [hcond₁, Bool.cond_true] at h
    have hm_lt₁ : m < bound₁ := of_decide_eq_true (Bool.and_eq_true_iff.mp hcond₁).1
    have hall_idx₁ : ((List.range (m + 1)).findIdx fun j ↦ !(etaReady p₁ w₁ k j)) = m + 1 :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp hcond₁).2
    have hm_match₁ : etaMatch p₁ w₁ k m = true := by
      have hlt : m < (List.range bound₁).length := List.length_range.symm ▸ hm_lt₁
      have hget := List.findIdx_getElem (xs := List.range bound₁) (p := etaMatch p₁ w₁ k) (w := hlt)
      rwa [List.getElem_range] at hget
    have hm_min₁ : ∀ j < m, etaMatch p₁ w₁ k j = false := by
      intro j hj
      have hj_len : j < (List.range bound₁).length := by simp; omega
      have hnot := List.not_of_lt_findIdx hj
      simpa [hj_len] using hnot
    have hready₁ : ∀ j ≤ m, etaReady p₁ w₁ k j = true := by
      intro j hj
      have hj_len : j < (List.range (m + 1)).length := by simp; omega
      have hj_lt : j < (List.range (m + 1)).findIdx fun i ↦ !(etaReady p₁ w₁ k i) := by
        rw [hall_idx₁]; omega
      have hnot := List.not_of_lt_findIdx hj_lt
      simpa [hj_len] using hnot
    have hget_eq : ∀ j ≤ m, p₂.getD j 0 = p₁.getD j 0 := fun j hj ↦ by
      have hj_p₁ : j < p₁.length := lt_of_le_of_lt hj (lt_of_lt_of_le hm_lt₁ (min_le_left _ _))
      have hj_p₂ : j < p₂.length := lt_of_lt_of_le hj_p₁ hp.length_le
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_p₁,
        List.getElem?_eq_getElem hj_p₂, hp.getElem hj_p₁]
    have hready₂ : ∀ j ≤ m, etaReady p₂ w₂ k j = true := by
      intro j hj
      have hr1 := hready₁ j hj
      dsimp only [etaReady] at hr1 ⊢
      rw [hget_eq j hj]
      cases hdec : decodeEtaInstr (p₁.getD j 0) with
      | none => rfl
      | some ukb =>
        rw [hdec] at hr1
        dsimp only at hr1 ⊢
        cases hkk : decide (ukb.2.1 = k)
        · rfl
        · rw [hkk, Bool.cond_true] at hr1
          rw [Bool.cond_true]
          exact decide_eq_true ((of_decide_eq_true hr1).trans hw.length_le)
    have hmatch_eq : ∀ j ≤ m, etaMatch p₂ w₂ k j = etaMatch p₁ w₁ k j := by
      intro j hj
      have hr1 := hready₁ j hj
      dsimp only [etaMatch, etaReady] at hr1 ⊢
      rw [hget_eq j hj]
      cases hdec : decodeEtaInstr (p₁.getD j 0) with
      | none => rfl
      | some ukb =>
        rw [hdec] at hr1
        dsimp only at hr1 ⊢
        cases hkk : decide (ukb.2.1 = k)
        · simp
        · rw [hkk, Bool.cond_true] at hr1
          have hulen : ukb.1.length ≤ w₁.length := of_decide_eq_true hr1
          simp only [Bool.true_and]
          congr 1
          exact propext ⟨fun hu ↦ by
            rcases hw with ⟨t, rfl⟩
            rcases hu with ⟨s, hs⟩
            have htake := congrArg (List.take ukb.1.length) hs
            rw [List.take_left, List.take_append_of_le_length hulen] at htake
            exact List.prefix_iff_eq_take.mpr htake, fun hu ↦ hu.trans hw⟩
    have hfind₂ : (List.range bound₂).findIdx (etaMatch p₂ w₂ k) = m := by
      refine le_antisymm ?_ ?_
      · exact findIdx_range_le_of_true (lt_of_lt_of_le hm_lt₁ hb_le)
          (by rw [hmatch_eq m le_rfl]; exact hm_match₁)
      · by_contra hlt
        push Not at hlt
        set j := (List.range bound₂).findIdx (etaMatch p₂ w₂ k)
        have hj_lt : j < (List.range bound₂).length := by simp; omega
        have hj_true : etaMatch p₂ w₂ k j = true := by
          have hget := List.findIdx_getElem (xs := List.range bound₂)
            (p := etaMatch p₂ w₂ k) (w := hj_lt)
          rwa [List.getElem_range] at hget
        rw [hmatch_eq j hlt.le, hm_min₁ j hlt] at hj_true
        exact Bool.false_ne_true hj_true
    have hall_idx₂ : ((List.range (m + 1)).findIdx fun j ↦ !(etaReady p₂ w₂ k j)) = m + 1 :=
      findIdx_range_eq_of_forall_false fun j hj ↦ by simp [hready₂ j (Nat.lt_succ_iff.mp hj)]
    have hcond₂ : (decide (m < bound₂) &&
        decide (((List.range (m + 1)).findIdx fun j ↦ !(etaReady p₂ w₂ k j)) = m + 1)) = true := by
      simp [lt_of_lt_of_le hm_lt₁ hb_le, hall_idx₂]
    rw [hfind₂, hcond₂, Bool.cond_true, hget_eq m le_rfl]
    exact h

private def etaStep (p : ℕ → ℕ) (w : List ℕ) (k : ℕ) : Option ℕ :=
  etaFinite (prefixWord p w.length) w k

private lemma isPrefixConsistent_etaStep (p : ℕ → ℕ) : IsPrefixConsistent (etaStep p) := by
  rw [isPrefixConsistent_iff]
  intro u v huv k b hb
  exact etaFinite_congr_prefix (prefixWord_isPrefix_iff.mpr huv.length_le) huv hb

/-- The canonical total representation `η : (ℕ → ℕ) → F` of partial continuous maps on Baire space
with `Gδ` domain (Section 2, L695). -/
noncomputable def eta (p : ℕ → ℕ) : BaireContGDelta :=
  ⟨evalWordMachine (wordMachineOfStep (etaStep p)),
    isBaireContGDelta_iff_isType2Continuous.mpr
      (IsType2Continuous.of_step (isPrefixConsistent_etaStep p) fun _ _ ↦
        (isPrefixConsistent_etaStep p).mem_evalWordMachine_wordMachineOfStep_iff)⟩

private lemma mem_eta_iff_step {p q r : ℕ → ℕ} :
    r ∈ (eta p).1 q ↔ ∀ k : ℕ, ∃ n : ℕ, etaStep p (prefixWord q n) k = some (r k) :=
  (isPrefixConsistent_etaStep p).mem_evalWordMachine_wordMachineOfStep_iff

private def codeOfWordMachine (φ : List ℕ → List ℕ) (m : ℕ) : ℕ :=
  match (Encodable.decode m : Option (List ℕ × ℕ)) with
  | none => 0
  | some uk =>
    match (φ uk.1)[uk.2]? with
    | none => 0
    | some b => Encodable.encode (uk.1, uk.2, b) + 1

private lemma eta_codeOfWordMachine {φ : List ℕ → List ℕ} (hφ : IsPrefixMonotone φ) :
    (eta (codeOfWordMachine φ)).1 = evalWordMachine φ := by
  refine PFun.ext fun q r ↦ ?_
  rw [mem_eta_iff_step, hφ.mem_evalWordMachine_iff_exists_getElem?]
  constructor
  · intro hall k
    obtain ⟨n, hn⟩ := hall k
    dsimp only [etaStep, etaFinite] at hn
    set w := prefixWord q n
    set pL := prefixWord (codeOfWordMachine φ) w.length
    set bound := min pL.length w.length
    set m := (List.range bound).findIdx (etaMatch pL w k)
    cases hcond : (decide (m < bound) &&
        decide (((List.range (m + 1)).findIdx fun j ↦ !(etaReady pL w k j)) = m + 1)) with
    | false => rw [hcond] at hn; simp at hn
    | true =>
      rw [hcond, Bool.cond_true] at hn
      have hm_bound : m < bound := of_decide_eq_true (Bool.and_eq_true_iff.mp hcond).1
      have hm_wlen : m < w.length := lt_of_lt_of_le hm_bound (min_le_right _ _)
      have hm_match : etaMatch pL w k m = true := by
        have hlt : m < (List.range bound).length := List.length_range.symm ▸ hm_bound
        have hget := List.findIdx_getElem (xs := List.range bound) (p := etaMatch pL w k) (w := hlt)
        rwa [List.getElem_range] at hget
      dsimp only [etaMatch] at hm_match
      have hpL_m : pL.getD m 0 = codeOfWordMachine φ m := getD_prefixWord _ hm_wlen 0
      rw [hpL_m] at hn hm_match
      dsimp only [codeOfWordMachine] at hn hm_match
      cases hdec_m : (Encodable.decode m : Option (List ℕ × ℕ)) with
      | none => rw [hdec_m] at hm_match; simp at hm_match
      | some uk =>
        rw [hdec_m] at hn hm_match
        dsimp only at hn hm_match
        cases hget : (φ uk.1)[uk.2]? with
        | none => rw [hget] at hm_match; simp at hm_match
        | some b =>
          rw [hget] at hn hm_match
          simp only [decodeEtaInstr_encode_succ, Option.map_some, Option.some.injEq,
            Bool.and_eq_true, decide_eq_true_eq] at hn hm_match
          subst hn
          rcases hm_match with ⟨rfl, hpref⟩
          exact ⟨n, hφ.getElem?_eq_some hpref hget⟩
  · intro hall k
    obtain ⟨n₀, hn₀⟩ := hall k
    set u₀ := prefixWord q n₀
    set m₀ := Encodable.encode (u₀, k)
    have hm₀_dec : decodeEtaInstr (codeOfWordMachine φ m₀) = some (u₀, k, r k) := by
      dsimp only [codeOfWordMachine, m₀]
      rw [Encodable.encodek]
      dsimp only
      rw [hn₀, decodeEtaInstr_encode_succ]
    let maxLen : ℕ := ((List.range (m₀ + 1)).map fun j ↦
      (decodeEtaInstr (codeOfWordMachine φ j)).casesOn 0 fun ukb ↦ ukb.1.length).foldr max 0
    let N := max (m₀ + 1) (max n₀ maxLen)
    refine ⟨N, ?_⟩
    dsimp only [etaStep, etaFinite]
    set w := prefixWord q N
    have hw_len : w.length = N := length_prefixWord q N
    set pN := prefixWord (codeOfWordMachine φ) w.length
    have hmin_len : min pN.length w.length = N := by simp [pN, length_prefixWord, hw_len]
    rw [hmin_len]
    have hpN_get : ∀ j < N, pN.getD j 0 = codeOfWordMachine φ j := fun j hj ↦
      getD_prefixWord _ (hw_len ▸ hj) 0
    have hm₀_lt_N : m₀ < N := lt_of_lt_of_le (Nat.lt_succ_self m₀) (le_max_left _ _)
    have hm₀_match : etaMatch pN w k m₀ = true := by
      dsimp only [etaMatch]
      rw [hpN_get m₀ hm₀_lt_N, hm₀_dec]
      dsimp only
      simp only [decide_true, Bool.true_and, decide_eq_true_eq]
      exact prefixWord_isPrefix_iff.mpr ((le_max_left n₀ maxLen).trans (le_max_right _ _))
    set m := (List.range N).findIdx (etaMatch pN w k)
    have hm_le_m₀ : m ≤ m₀ := findIdx_range_le_of_true hm₀_lt_N hm₀_match
    have hm_lt_N : m < N := lt_of_le_of_lt hm_le_m₀ hm₀_lt_N
    have hall_ready : ((List.range (m + 1)).findIdx fun j ↦ !(etaReady pN w k j)) = m + 1 := by
      refine findIdx_range_eq_of_forall_false fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp hj
      have hjN : j < N := lt_of_le_of_lt hjm hm_lt_N
      rw [Bool.not_eq_false']
      dsimp only [etaReady]
      rw [hpN_get j hjN, hw_len]
      cases hdec : decodeEtaInstr (codeOfWordMachine φ j) with
      | none => rfl
      | some ukb =>
        dsimp only
        cases hkk : decide (ukb.2.1 = k)
        · rfl
        · rw [Bool.cond_true]
          refine decide_eq_true (le_trans ?_ ((le_max_right n₀ maxLen).trans (le_max_right _ _)))
          have hmem_map : ukb.1.length ∈ (List.range (m₀ + 1)).map fun i ↦
              (decodeEtaInstr (codeOfWordMachine φ i)).casesOn 0 fun x ↦ x.1.length :=
            List.mem_map.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le (hjm.trans hm_le_m₀)),
              by rw [hdec]⟩
          have hfold : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ l.foldr max 0 := by
            intro l x hx
            induction l with
            | nil => simp at hx
            | cons a tl ih =>
              rcases List.mem_cons.mp hx with rfl | htl
              · exact le_max_left _ _
              · exact (ih htl).trans (le_max_right _ _)
          exact hfold hmem_map
    have hcond : (decide (m < N) &&
        decide (((List.range (m + 1)).findIdx fun j ↦ !(etaReady pN w k j)) = m + 1)) = true := by
      simp [hm_lt_N, hall_ready]
    rw [hcond, Bool.cond_true]
    have hm_match : etaMatch pN w k m = true := by
      have hlt : m < (List.range N).length := List.length_range.symm ▸ hm_lt_N
      have hget := List.findIdx_getElem (xs := List.range N) (p := etaMatch pN w k) (w := hlt)
      rwa [List.getElem_range] at hget
    dsimp only [etaMatch] at hm_match
    rw [hpN_get m hm_lt_N] at hm_match ⊢
    dsimp only [codeOfWordMachine] at hm_match ⊢
    cases hdec_m : (Encodable.decode m : Option (List ℕ × ℕ)) with
    | none => rw [hdec_m] at hm_match; simp at hm_match
    | some uk =>
      rw [hdec_m] at hm_match
      dsimp only at hm_match ⊢
      cases hget : (φ uk.1)[uk.2]? with
      | none => rw [hget] at hm_match; simp at hm_match
      | some b =>
        rw [hget] at hm_match
        dsimp only at hm_match ⊢
        simp only [decodeEtaInstr_encode_succ, Option.map_some, Option.some.injEq,
          Bool.and_eq_true, decide_eq_true_eq] at hm_match ⊢
        rcases hm_match with ⟨rfl, hpref⟩
        have hN_get : (φ w)[uk.2]? = some b := hφ.getElem?_eq_some hpref hget
        have hN_rk : (φ w)[uk.2]? = some (r uk.2) :=
          hφ.getElem?_eq_some (prefixWord_isPrefix_iff.mpr
            ((le_max_left n₀ maxLen).trans (le_max_right _ _))) hn₀
        exact Option.some.inj (hN_get.symm.trans hN_rk)

/-- Surjectivity of the canonical representation `eta : (ℕ → ℕ) → BaireContGDelta`. -/
theorem eta_surjective : Function.Surjective eta := by
  intro ⟨f, hf⟩
  obtain ⟨φ, hφ, rfl⟩ := isType2Continuous_iff.mp (isBaireContGDelta_iff_isType2Continuous.mp hf)
  exact ⟨codeOfWordMachine φ, Subtype.ext (eta_codeOfWordMachine hφ)⟩

/-- `eta` packaged as a total `Representation BaireContGDelta`. -/
noncomputable def etaRep : Representation BaireContGDelta :=
  Representation.ofTotal eta eta_surjective

/-- Membership characterization for `etaRep`. -/
@[simp] theorem mem_etaRep_iff {p : ℕ → ℕ} {f : BaireContGDelta} :
    f ∈ etaRep p ↔ eta p = f :=
  Representation.isName_ofTotal_iff eta eta_surjective

private def evenList (rw : List ℕ) : List ℕ :=
  (List.range (rw.length / 2)).map fun i ↦ rw.getD (2 * i) 0

private def oddList (rw : List ℕ) : List ℕ :=
  (List.range (rw.length / 2)).map fun i ↦ rw.getD (2 * i + 1) 0

private lemma evenList_prefixWord_interleaveSeq (p q : ℕ → ℕ) (m : ℕ) :
    evenList (prefixWord (interleaveSeq p q) m) = prefixWord p (m / 2) := by
  refine List.ext_getElem (by simp [evenList]) fun i h₁ h₂ ↦ ?_
  simp only [evenList, length_prefixWord, List.length_map, List.length_range] at h₁
  simp only [evenList, List.getElem_map, List.getElem_range]
  rw [getD_prefixWord _ (by omega), getElem_prefixWord, ← pairStream_eq_interleaveSeq,
    pairStream_two_mul]

private lemma oddList_prefixWord_interleaveSeq (p q : ℕ → ℕ) (m : ℕ) :
    oddList (prefixWord (interleaveSeq p q) m) = prefixWord q (m / 2) := by
  refine List.ext_getElem (by simp [oddList]) fun i h₁ h₂ ↦ ?_
  simp only [oddList, length_prefixWord, List.length_map, List.length_range] at h₁
  simp only [oddList, List.getElem_map, List.getElem_range]
  rw [getD_prefixWord _ (by omega), getElem_prefixWord, ← pairStream_eq_interleaveSeq,
    pairStream_two_mul_add_one]

private lemma evenList_isPrefix {u v : List ℕ} (huv : u <+: v) : evenList u <+: evenList v := by
  have hle : u.length / 2 ≤ v.length / 2 := Nat.div_le_div_right huv.length_le
  rw [List.prefix_iff_eq_take]
  refine List.ext_getElem (by simp [evenList, hle]) fun i hi _ ↦ ?_
  simp only [evenList, List.length_map, List.length_range] at hi
  have h2u : 2 * i < u.length := by omega
  have h2v : 2 * i < v.length := lt_of_lt_of_le h2u huv.length_le
  simp [evenList, List.getElem_take, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2u, List.getElem?_eq_getElem h2v, huv.getElem h2u]

private lemma oddList_isPrefix {u v : List ℕ} (huv : u <+: v) : oddList u <+: oddList v := by
  have hle : u.length / 2 ≤ v.length / 2 := Nat.div_le_div_right huv.length_le
  rw [List.prefix_iff_eq_take]
  refine List.ext_getElem (by simp [oddList, hle]) fun i hi _ ↦ ?_
  simp only [oddList, List.length_map, List.length_range] at hi
  have h2u : 2 * i + 1 < u.length := by omega
  have h2v : 2 * i + 1 < v.length := lt_of_lt_of_le h2u huv.length_le
  simp [oddList, List.getElem_take, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2u, List.getElem?_eq_getElem h2v, huv.getElem h2u]

private def utmStep (rw : List ℕ) (k : ℕ) : Option ℕ :=
  etaFinite (evenList rw) (oddList rw) k

private lemma isPrefixConsistent_utmStep : IsPrefixConsistent utmStep := by
  rw [isPrefixConsistent_iff]
  intro u v huv k b hb
  exact etaFinite_congr_prefix (evenList_isPrefix huv) (oddList_isPrefix huv) hb

private lemma primrec_list_getD_zero : Primrec₂ fun (l : List ℕ) (i : ℕ) ↦ l.getD i 0 :=
  (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
    (Primrec.const 0)).to₂

private lemma primrec_etaFinite :
    Primrec fun x : (List ℕ × List ℕ) × ℕ ↦ etaFinite x.1.1 x.1.2 x.2 := by
  have hpref : Primrec₂ fun (u w : List ℕ) ↦ decide (u <+: w) := by
    have heq : (fun (u w : List ℕ) ↦ decide (u <+: w)) =
        (fun (u w : List ℕ) ↦ decide (u = w.take u.length)) := by
      funext u w; simp [List.prefix_iff_eq_take]
    rw [heq]
    exact (Primrec.eq.decide.comp Primrec.fst
      (Primrec.list_take.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)).to₂
  have hdec_at : Primrec fun xm : ((List ℕ × List ℕ) × ℕ) × ℕ ↦
      decodeEtaInstr (xm.1.1.1.getD xm.2 0) :=
    primrec_decodeEtaInstr.comp
      (primrec_list_getD_zero.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
  have hp_u : Primrec fun z : (((List ℕ × List ℕ) × ℕ) × ℕ) × (List ℕ × ℕ × ℕ) ↦ z.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hp_ukb_k : Primrec fun z : (((List ℕ × List ℕ) × ℕ) × ℕ) × (List ℕ × ℕ × ℕ) ↦ z.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hp_k : Primrec fun z : (((List ℕ × List ℕ) × ℕ) × ℕ) × (List ℕ × ℕ × ℕ) ↦ z.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hp_w : Primrec fun z : (((List ℕ × List ℕ) × ℕ) × ℕ) × (List ℕ × ℕ × ℕ) ↦ z.1.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hready : Primrec₂ fun (x : (List ℕ × List ℕ) × ℕ) (m : ℕ) ↦
      etaReady x.1.1 x.1.2 x.2 m := by
    have hbody : Primrec₂ fun (xm : ((List ℕ × List ℕ) × ℕ) × ℕ) (ukb : List ℕ × ℕ × ℕ) ↦
        bif decide (ukb.2.1 = xm.1.2) then decide (ukb.1.length ≤ xm.1.1.2.length) else true :=
      (Primrec.cond
        (Primrec.eq.decide.comp hp_ukb_k hp_k)
        (Primrec.nat_le.decide.comp (Primrec.list_length.comp hp_u)
          (Primrec.list_length.comp hp_w))
        (Primrec.const true)).to₂
    exact (Primrec.option_casesOn hdec_at (Primrec.const true) hbody).to₂
  have hmatch : Primrec₂ fun (x : (List ℕ × List ℕ) × ℕ) (m : ℕ) ↦
      etaMatch x.1.1 x.1.2 x.2 m := by
    have hbody : Primrec₂ fun (xm : ((List ℕ × List ℕ) × ℕ) × ℕ) (ukb : List ℕ × ℕ × ℕ) ↦
        decide (ukb.2.1 = xm.1.2) && decide (ukb.1 <+: xm.1.1.2) :=
      (Primrec.and.comp
        (Primrec.eq.decide.comp hp_ukb_k hp_k)
        (hpref.comp hp_u hp_w)).to₂
    exact (Primrec.option_casesOn hdec_at (Primrec.const false) hbody).to₂
  have hbound : Primrec fun x : (List ℕ × List ℕ) × ℕ ↦ min x.1.1.length x.1.2.length :=
    Primrec.nat_min.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
  have hm : Primrec fun x : (List ℕ × List ℕ) × ℕ ↦
      (List.range (min x.1.1.length x.1.2.length)).findIdx (etaMatch x.1.1 x.1.2 x.2) :=
    Primrec.list_findIdx (Primrec.list_range.comp hbound) hmatch
  have hm_ready : Primrec fun x : (List ℕ × List ℕ) × ℕ ↦
      (List.range ((List.range (min x.1.1.length x.1.2.length)).findIdx
        (etaMatch x.1.1 x.1.2 x.2) + 1)).findIdx fun j ↦ !(etaReady x.1.1 x.1.2 x.2 j) :=
    Primrec.list_findIdx (Primrec.list_range.comp (Primrec.succ.comp hm))
      (Primrec.not.comp hready).to₂
  have hcond : Primrec fun x : (List ℕ × List ℕ) × ℕ ↦
      let bnd := min x.1.1.length x.1.2.length
      let idx := (List.range bnd).findIdx (etaMatch x.1.1 x.1.2 x.2)
      decide (idx < bnd) &&
        decide (((List.range (idx + 1)).findIdx fun j ↦ !(etaReady x.1.1 x.1.2 x.2 j)) = idx + 1) :=
    Primrec.and.comp (Primrec.nat_lt.decide.comp hm hbound)
      (Primrec.eq.decide.comp hm_ready (Primrec.succ.comp hm))
  have hout : Primrec fun x : (List ℕ × List ℕ) × ℕ ↦
      (decodeEtaInstr (x.1.1.getD ((List.range (min x.1.1.length x.1.2.length)).findIdx
        (etaMatch x.1.1 x.1.2 x.2)) 0)).map fun ukb ↦ ukb.2.2 :=
    Primrec.option_map (hdec_at.comp (Primrec.id.pair hm))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.cond hcond hout (Primrec.const none)

private lemma computable₂_utmStep : Computable₂ utmStep := by
  have hdiv2 : Primrec fun rw : List ℕ ↦ rw.length / 2 :=
    Primrec.nat_div.comp Primrec.list_length (Primrec.const 2)
  have heven : Computable evenList :=
    Computable.list_map (Primrec.list_range.comp hdiv2).to_comp
      (primrec_list_getD_zero.comp Primrec.fst
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to_comp.to₂
  have hodd : Computable oddList :=
    Computable.list_map (Primrec.list_range.comp hdiv2).to_comp
      (primrec_list_getD_zero.comp Primrec.fst
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))).to_comp.to₂
  exact (primrec_etaFinite.to_comp.comp
    (((heven.comp Computable.fst).pair (hodd.comp Computable.fst)).pair Computable.snd)).to₂

/-- The **utm** (universal Turing machine) property for `eta` (Section 2, L700–703): there exists
a Type-2 computable `u ∈ F` such that `u ⟨p, q⟩ = (eta p) q` for all `p, q : ℕ → ℕ`. -/
theorem exists_utm_eta :
    ∃ u : BaireContGDelta, IsType2Computable u.1 ∧
      ∀ p q : ℕ → ℕ, u.1 (interleaveSeq p q) = (eta p).1 q := by
  let uFun : (ℕ → ℕ) →. (ℕ → ℕ) := evalWordMachine (wordMachineOfStep utmStep)
  have hu_comp : IsType2Computable uFun :=
    IsType2Computable.of_step computable₂_utmStep isPrefixConsistent_utmStep fun _ _ ↦
      isPrefixConsistent_utmStep.mem_evalWordMachine_wordMachineOfStep_iff
  refine ⟨⟨uFun, isBaireContGDelta_iff_isType2Continuous.mpr hu_comp.isType2Continuous⟩,
    hu_comp, fun p q ↦ Part.ext fun r ↦ ?_⟩
  change r ∈ uFun (interleaveSeq p q) ↔ r ∈ (eta p).1 q
  rw [isPrefixConsistent_utmStep.mem_evalWordMachine_wordMachineOfStep_iff, mem_eta_iff_step]
  constructor
  · intro hall k
    obtain ⟨m, hm⟩ := hall k
    refine ⟨m / 2, ?_⟩
    dsimp only [utmStep] at hm
    dsimp only [etaStep]
    rw [length_prefixWord]
    rwa [evenList_prefixWord_interleaveSeq, oddList_prefixWord_interleaveSeq] at hm
  · intro hall k
    obtain ⟨n, hn⟩ := hall k
    refine ⟨2 * n, ?_⟩
    dsimp only [etaStep] at hn
    rw [length_prefixWord] at hn
    dsimp only [utmStep]
    have hdiv : 2 * n / 2 = n := by omega
    rwa [evenList_prefixWord_interleaveSeq, oddList_prefixWord_interleaveSeq, hdiv]

/-- Unwrapped domain-and-value form of `exists_utm_eta` matching L700–703 verbatim. -/
theorem exists_utm_eta_dom_get :
    ∃ u : BaireContGDelta, IsType2Computable u.1 ∧
      ∀ p q : ℕ → ℕ,
        (((eta p).1 q).Dom ↔ (u.1 (interleaveSeq p q)).Dom) ∧
        ∀ (hq : ((eta p).1 q).Dom) (hu : (u.1 (interleaveSeq p q)).Dom),
          ((eta p).1 q).get hq = (u.1 (interleaveSeq p q)).get hu := by
  obtain ⟨u, hu, heq⟩ := exists_utm_eta
  refine ⟨u, hu, fun p q ↦ ?_⟩
  simp [heq p q]

private def interleaveList (lp lq : List ℕ) : List ℕ :=
  (List.range (2 * min lp.length lq.length)).map fun i ↦
    bif i.bodd then lq.getD i.div2 0 else lp.getD i.div2 0

private lemma interleaveList_prefixWord (p q : ℕ → ℕ) (n : ℕ) :
    interleaveList (prefixWord p n) (prefixWord q n) = prefixWord (interleaveSeq p q) (2 * n) := by
  refine List.ext_getElem (by simp [interleaveList]) fun i h₁ h₂ ↦ ?_
  simp only [interleaveList, length_prefixWord, min_self, List.length_map, List.length_range] at h₁
  simp only [interleaveList, length_prefixWord, min_self, List.getElem_map, List.getElem_range]
  rw [getElem_prefixWord, ← pairStream_eq_interleaveSeq, pairStream_apply]
  have hdiv : i.div2 < n := by rw [Nat.div2_val]; omega
  cases i.bodd
  · dsimp only [Bool.cond_false]; exact getD_prefixWord p hdiv 0
  · dsimp only [Bool.cond_true]; exact getD_prefixWord q hdiv 0

private lemma interleaveList_isPrefix {p : ℕ → ℕ} {u v : List ℕ} (huv : u <+: v) :
    interleaveList (prefixWord p u.length) u <+: interleaveList (prefixWord p v.length) v := by
  have hle : u.length ≤ v.length := huv.length_le
  rw [List.prefix_iff_eq_take]
  refine List.ext_getElem (by simp [interleaveList, hle]) fun i hi _ ↦ ?_
  simp only [interleaveList, length_prefixWord, min_self, List.length_map, List.length_range] at hi
  have hdiv_u : i.div2 < u.length := by rw [Nat.div2_val]; omega
  have hdiv_v : i.div2 < v.length := lt_of_lt_of_le hdiv_u hle
  simp only [interleaveList, length_prefixWord, min_self, List.getElem_take, List.getElem_map,
    List.getElem_range]
  cases i.bodd
  · dsimp only [Bool.cond_false]
    rw [getD_prefixWord p hdiv_u 0, getD_prefixWord p hdiv_v 0]
  · dsimp only [Bool.cond_true]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdiv_u,
      List.getElem?_eq_getElem hdiv_v, huv.getElem hdiv_u]

private lemma computable₂_interleaveList : Computable₂ interleaveList := by
  have hlen : Primrec fun pq : List ℕ × List ℕ ↦ 2 * min pq.1.length pq.2.length :=
    Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_min.comp (Primrec.list_length.comp Primrec.fst)
        (Primrec.list_length.comp Primrec.snd))
  have hitem : Primrec₂ fun (pq : List ℕ × List ℕ) (i : ℕ) ↦
      bif i.bodd then pq.2.getD i.div2 0 else pq.1.getD i.div2 0 :=
    (Primrec.cond (Primrec.nat_bodd.comp Primrec.snd)
      (primrec_list_getD_zero.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_div2.comp Primrec.snd))
      (primrec_list_getD_zero.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.nat_div2.comp Primrec.snd))).to₂
  exact (Computable.list_map (Primrec.list_range.comp hlen).to_comp hitem.to_comp.to₂).to₂

private def encodeSmNOut (uk : List ℕ × ℕ) (opt : Option ℕ) : ℕ :=
  opt.casesOn 0 fun b ↦ Encodable.encode (uk.1, uk.2, b) + 1

private lemma primrec_encodeSmNOut : Primrec₂ encodeSmNOut := by
  have hsome : Primrec₂ fun (p : (List ℕ × ℕ) × Option ℕ) (b : ℕ) ↦
      Encodable.encode (p.1.1, p.1.2, b) + 1 :=
    (Primrec.succ.comp (Primrec.encode.comp
      ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd)))).to₂
  exact (Primrec.option_casesOn Primrec.snd (Primrec.const 0) hsome).to₂

/-- The **smn** (currying) property for `eta` (Section 2, L705–709): for every Type-2 computable
`f ∈ F`, there exists a total Type-2 computable `S : (ℕ → ℕ) → (ℕ → ℕ)` such that
`(eta (S p)) q = f ⟨p, q⟩` for all `p, q : ℕ → ℕ`. -/
theorem exists_smn_eta (f : BaireContGDelta) (hf : IsType2Computable f.1) :
    ∃ S : (ℕ → ℕ) → (ℕ → ℕ), IsType2Computable (S : (ℕ → ℕ) →. (ℕ → ℕ)) ∧
      ∀ p q : ℕ → ℕ, (eta (S p)).1 q = f.1 (interleaveSeq p q) := by
  obtain ⟨φ, hφ_comp, hφ_mono, hφ_eq⟩ := isType2Computable_iff.mp hf
  let ψ : (ℕ → ℕ) → List ℕ → List ℕ := fun p u ↦
    φ (interleaveList (prefixWord p u.length) u)
  let S : (ℕ → ℕ) → (ℕ → ℕ) := fun p ↦ codeOfWordMachine (ψ p)
  have hS_comp : IsType2Computable (S : (ℕ → ℕ) →. (ℕ → ℕ)) := by
    let req : List ℕ → ℕ → ℕ := fun _ m ↦
      ((Encodable.decode m : Option (List ℕ × ℕ)).map fun uk ↦ uk.1.length).getD 0
    let out : List ℕ → ℕ → ℕ := fun v m ↦
      (Encodable.decode m : Option (List ℕ × ℕ)).casesOn 0 fun uk ↦
        encodeSmNOut uk (φ (interleaveList (v.take uk.1.length) uk.1))[uk.2]?
    have hreq : Computable₂ req := by
      have hdec : Primrec fun vm : List ℕ × ℕ ↦ (Encodable.decode vm.2 : Option (List ℕ × ℕ)) :=
        Primrec.decode.comp Primrec.snd
      have hmap : Primrec fun vm : List ℕ × ℕ ↦
          ((Encodable.decode vm.2 : Option (List ℕ × ℕ)).map fun uk ↦ uk.1.length).getD 0 :=
        Primrec.option_getD.comp
          (Primrec.option_map hdec (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)).to₂)
          (Primrec.const 0)
      exact hmap.to_comp.to₂
    have hout : Computable₂ out := by
      have hdec : Computable fun vm : List ℕ × ℕ ↦ (Encodable.decode vm.2 : Option (List ℕ × ℕ)) :=
        (Primrec.decode.comp Primrec.snd).to_comp
      have hinner : Computable₂ fun (vm : List ℕ × ℕ) (uk : List ℕ × ℕ) ↦
          encodeSmNOut uk (φ (interleaveList (vm.1.take uk.1.length) uk.1))[uk.2]? := by
        have hv_take : Primrec fun p : (List ℕ × ℕ) × (List ℕ × ℕ) ↦
            p.1.1.take p.2.1.length :=
          Primrec.list_take.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
            (Primrec.fst.comp Primrec.fst)
        have hphi_list : Computable fun p : (List ℕ × ℕ) × (List ℕ × ℕ) ↦
            φ (interleaveList (p.1.1.take p.2.1.length) p.2.1) :=
          hφ_comp.comp (computable₂_interleaveList.comp hv_take.to_comp
            (Primrec.fst.comp Primrec.snd).to_comp)
        have hget : Computable fun p : (List ℕ × ℕ) × (List ℕ × ℕ) ↦
            (φ (interleaveList (p.1.1.take p.2.1.length) p.2.1))[p.2.2]? :=
          Computable.list_getElem?.comp hphi_list (Primrec.snd.comp Primrec.snd).to_comp
        exact (primrec_encodeSmNOut.to_comp.comp Primrec.snd.to_comp hget).to₂
      exact (Computable.option_casesOn hdec (Computable.const 0) hinner).to₂
    refine IsType2Computable.of_req_out hreq hout (fun _ _ _ _ _ ↦ rfl)
      (fun u v m huv hlen ↦ ?_) (fun p m ↦ ⟨req [] m, le_rfl, ?_⟩)
    · dsimp only [out, req] at hlen ⊢
      cases hdec : (Encodable.decode m : Option (List ℕ × ℕ)) with
      | none => rfl
      | some uk =>
        rw [hdec] at hlen
        dsimp only [Option.map_some, Option.getD_some] at hlen ⊢
        rcases huv with ⟨t, rfl⟩
        rw [List.take_append_of_le_length hlen]
    · dsimp only [out, req, S, codeOfWordMachine, ψ, encodeSmNOut]
      cases (Encodable.decode m : Option (List ℕ × ℕ)) with
      | none => rfl
      | some uk =>
        dsimp only [Option.map_some, Option.getD_some]
        have htake : (prefixWord p uk.1.length).take uk.1.length = prefixWord p uk.1.length := by
          simp [length_prefixWord]
        rw [htake]
        cases (φ _)[uk.2]? <;> rfl
  refine ⟨S, hS_comp, fun p q ↦ ?_⟩
  have hψ_mono : IsPrefixMonotone (ψ p) := by
    rw [isPrefixMonotone_iff]
    intro u v huv
    exact isPrefixMonotone_iff.mp hφ_mono (interleaveList_isPrefix huv)
  rw [eta_codeOfWordMachine hψ_mono, hφ_eq]
  refine Part.ext fun r ↦ ?_
  rw [hψ_mono.mem_evalWordMachine_iff_exists_getElem?,
    hφ_mono.mem_evalWordMachine_iff_exists_getElem?]
  constructor
  · intro hall k
    obtain ⟨n, hn⟩ := hall k
    refine ⟨2 * n, ?_⟩
    dsimp only [ψ] at hn
    simpa [length_prefixWord, interleaveList_prefixWord] using hn
  · intro hall k
    obtain ⟨m, hm⟩ := hall k
    refine ⟨m, ?_⟩
    dsimp only [ψ]
    rw [length_prefixWord, interleaveList_prefixWord]
    exact hφ_mono.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (by omega)) hm

end CanonicalEta

end Papers.arxiv_1801_10280

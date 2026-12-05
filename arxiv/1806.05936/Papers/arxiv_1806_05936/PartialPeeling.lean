module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Bienvenu, Barbara F. Csima, Matthew
   Harrison-Trainor, "Optimal bounds for single-source Kolmogorov extractors", arXiv:1806.05936v1,
   https://arxiv.org/abs/1806.05936. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_05936.ComputableScaling
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PaperLib.Computability.KolmogorovComplexity.Symmetry

import Papers.arxiv_1806_05936.PartialPeelingAux
import PaperLib.Computability.Primrec.NormalForm

/-!
# Heavy-Output Peeling Lemma for Partial Extractors (Lemma 4.1)

This module formalizes Lemma 4.1 (`lem:negative-partial-2`) of `arXiv:1806.05936v1`:

- `Papers.arxiv_1806_05936.lem_negative_partial_two`: given a computable sequence of nonempty
  finite sets `(D_n)` of binary strings, partial computable maps `Γ₁, …, Γₖ` sending `D_n` into
  `{0, 1}^n`, and any `φ : ℕ → ℕ` with `φ n ≤ n`, there exists `d` such that every `D_n` contains
  an element `x` with `C(x) > log₂ |D_n| - (n - φ n + 1) * k - d` and
  `C(Γ_i(x)) < φ n + 2 C(φ n, n) + d` whenever `Γ_i(x)` converges.

## Source correspondence

- `dimension_extractors_6.tex`, Section 4, Lemma 4.1
  (L902–945).
- Adapted from `arXiv:1806.05936v1`.

## Formalization Notes

- Lemma 4.1 (`lem:negative-partial-2`) requires `D n` nonempty (made explicit as `hD_ne`); when
  `D n = ∅` there is no `x ∈ D n`.
-/

public section

namespace Papers.arxiv_1806_05936

open Computability Encodable Denumerable
open scoped Finset

section LemmaNegativePartialTwo

private lemma primrec_evaln_isSome (c : Nat.Partrec.Code) {α : Type*} [Primcodable α] :
    Primrec₂ (fun (a : α) (t : ℕ) ↦ (c.evaln t (encode a)).isSome) := by
  have hev : Primrec (fun atp : α × ℕ ↦ c.evaln atp.2 (encode atp.1)) :=
    Nat.Partrec.Code.primrec_evaln.comp
      ((Primrec.snd.pair (Primrec.const c)).pair (Primrec.encode.comp Primrec.fst))
  exact (Primrec.option_isSome.comp hev).to₂

/-- Heavy-output peeling for partial extractors: given a computable sequence of nonempty finite
sets `(D_n)`, partial computable maps `Γ_1, ..., Γ_k` sending `D_n` into `{0, 1}^n`, and any
function `φ : ℕ → ℕ` with `φ n ≤ n`, there exists `d : ℕ` such that every `D_n` contains an
element `x` with `C(x) > log₂ |D_n| - (n - φ n + 1) * k - d` and
`C(Γ_i(x)) < φ n + 2 C(φ n, n) + d` whenever `Γ_i(x)` converges. -/
theorem lem_negative_partial_two {k : ℕ} {D : ℕ → Finset (List Bool)}
    (hD_comp : ∃ L : ℕ → List (List Bool), Computable L ∧ ∀ n, (L n).toFinset = D n)
    (hD_ne : ∀ n, (D n).Nonempty)
    {Γ : Fin k → List Bool →. List Bool} (hΓ : ∀ i : Fin k, Partrec (Γ i))
    (hlen : ∀ (n : ℕ) (i : Fin k) (x τ : List Bool), x ∈ D n → τ ∈ Γ i x → τ.length = n)
    {φ : ℕ → ℕ} (hφ : ∀ n, φ n ≤ n) :
    ∃ d : ℕ, ∀ n : ℕ, ∃ x ∈ D n,
      Real.logb 2 (#(D n) : ℝ) - ((n - φ n + 1 : ℕ) : ℝ) * (k : ℝ) - (d : ℝ) <
        (plainComplexity x : ℝ) ∧
      ∀ (i : Fin k) (τ : List Bool), τ ∈ Γ i x →
        (plainComplexity τ : ℝ) <
          (φ n : ℝ) + 2 * (plainComplexityPair (natAsString (φ n)) (natAsString n) : ℝ) +
            (d : ℝ) := by
  obtain ⟨L, hL_comp, hL_eq⟩ := hD_comp
  have hexCode : ∀ i : Fin k, ∃ c : Nat.Partrec.Code,
      ∀ x : List Bool, evalPlainCode c x [] = Γ i x := fun i ↦ by
    obtain ⟨c, hc⟩ := exists_evalPlainCode_eq
      (isPlainMachine_iff.mpr (Partrec.comp (hΓ i) Computable.fst).to₂)
    exact ⟨c, fun x ↦ by rw [hc]⟩
  choose codeOf hcodeOf using hexCode
  let cs : List Nat.Partrec.Code := (List.finRange k).map codeOf
  have hcs_len : cs.length = k := by simp [cs]
  have hevalCodeAt_iff : ∀ (i : ℕ) (x y : List Bool),
      (∃ t, evalCodeAt cs i x t = some y) ↔ ∃ hi : i < k, y ∈ Γ ⟨i, hi⟩ x := by
    intro i x y; constructor
    · rintro ⟨t, ht⟩
      rw [evalCodeAt_def] at ht
      cases hget : cs[i]? with
      | none => rw [hget] at ht; cases ht
      | some c =>
        rw [hget] at ht
        have hi : i < k := by have := (List.getElem?_eq_some_iff.mp hget).1; omega
        have hc : c = codeOf ⟨i, hi⟩ := Option.some.inj (hget.symm.trans
          (by rw [List.getElem?_eq_getElem (by omega)]; simp [cs]))
        subst hc
        have hmem := mem_evalPlainCode_of_mem_evalPlainStep (Option.mem_def.mpr ht)
        rw [hcodeOf ⟨i, hi⟩] at hmem; exact ⟨hi, hmem⟩
    · rintro ⟨hi, hmem⟩
      rw [← hcodeOf ⟨i, hi⟩] at hmem
      obtain ⟨t, ht⟩ := exists_mem_evalPlainStep_of_mem_evalPlainCode hmem
      have hget : cs[i]? = some (codeOf ⟨i, hi⟩) := by
        rw [List.getElem?_eq_getElem (by omega)]; simp [cs]
      exact ⟨t, by simpa [evalCodeAt_def, hget, Option.mem_def] using ht⟩
  have hsym_iff : ∀ (x y : List Bool),
      (∃ r : Fin k, ∃ S, symEvalAt cs r.1 x S = some y) ↔ ∃ i : Fin k, y ∈ Γ i x := by
    intro x y; constructor
    · rintro ⟨r, S, hr⟩
      simp only [symEvalAt_def, Option.map_eq_some_iff] at hr
      obtain ⟨p, hp, rfl⟩ := hr
      obtain ⟨t, ht⟩ := (symList_sound_and_nodup cs x S).2 p (List.mem_of_getElem? hp)
      obtain ⟨hi, hmem⟩ := (hevalCodeAt_iff p.1 x p.2).mp ⟨t, ht⟩
      exact ⟨⟨p.1, hi⟩, hmem⟩
    · rintro ⟨i, hi⟩
      obtain ⟨t, ht⟩ := (hevalCodeAt_iff i.1 x y).mpr ⟨i.2, hi⟩
      obtain ⟨p, hp_mem, hpi⟩ := symList_mem_of_eval cs x y ht
      have hp_snd : p.2 = y := by
        obtain ⟨t', ht'⟩ := (symList_sound_and_nodup cs x (Nat.pair i.1 t + 1)).2 p hp_mem
        obtain ⟨hi', hmem'⟩ := (hevalCodeAt_iff p.1 x p.2).mp ⟨t', ht'⟩
        have hfi : (⟨p.1, hi'⟩ : Fin k) = i := Fin.ext hpi
        rw [hfi] at hmem'; exact Part.mem_unique hmem' hi
      obtain ⟨r, hr_lt, hget⟩ := List.mem_iff_getElem.mp hp_mem
      have hr_k : r < k := by
        have hsub : ((symList cs x (Nat.pair i.1 t + 1)).map Prod.fst).toFinset ⊆
            Finset.range k := by
          intro a ha
          rw [List.mem_toFinset, List.mem_map] at ha
          obtain ⟨q, hq, rfl⟩ := ha
          obtain ⟨tq, htq⟩ := (symList_sound_and_nodup cs x (Nat.pair i.1 t + 1)).2 q hq
          exact Finset.mem_range.mpr ((hevalCodeAt_iff q.1 x q.2).mp ⟨tq, htq⟩).1
        have h1 := List.toFinset_card_of_nodup (symList_sound_and_nodup cs x (Nat.pair i.1 t + 1)).1
        have h2 := Finset.card_le_card hsub
        simp only [List.length_map, Finset.card_range] at h1 h2; omega
      refine ⟨⟨r, hr_k⟩, Nat.pair i.1 t + 1, ?_⟩
      simp only [symEvalAt_def, Option.map_eq_some_iff]
      exact ⟨p, (List.getElem?_eq_getElem hr_lt).trans (congrArg some hget), hp_snd⟩
  have hRE_B : REPred (fun q : (ℕ × ℕ) × List Bool ↦
      ∃ r : Fin (k + 1), ∃ B, B ∈ (peelIter cs L q.1.2 q.1.1 r.1).map Prod.snd ∧ q.2 ∈ B) := by
    have hcode_iter : ∀ r : Fin (k + 1), ∃ c : Nat.Partrec.Code,
        ∀ q : (ℕ × ℕ) × List Bool,
          (∃ B, B ∈ (peelIter cs L q.1.2 q.1.1 r.1).map Prod.snd ∧ q.2 ∈ B) ↔
            ∃ t, (c.evaln t (encode q)).isSome := by
      intro r
      let gr : ((ℕ × ℕ) × List Bool) →. Unit := fun q ↦
        ((peelIter cs L q.1.2 q.1.1 r.1).map Prod.snd).bind fun B ↦
          Part.assert (q.2 ∈ B) fun _ ↦ Part.some ()
      have hgr : Partrec gr := by
        have hmap_snd : Partrec (fun nm : ℕ × ℕ ↦ (peelIter cs L nm.1 nm.2 r.1).map Prod.snd) :=
          Partrec.map (f := fun nm : ℕ × ℕ ↦ peelIter cs L nm.1 nm.2 r.1)
            (g := fun _ AB ↦ AB.2) (partrec_peelIter cs hL_comp r.1)
            (Computable.snd.comp Computable.snd).to₂
        have hcomp : Partrec (fun q : (ℕ × ℕ) × List Bool ↦
            (peelIter cs L q.1.2 q.1.1 r.1).map Prod.snd) :=
          (Partrec.comp hmap_snd
            ((Computable.snd.comp Computable.fst).pair
              (Computable.fst.comp Computable.fst))).of_eq fun _ ↦ rfl
        have hchk : Partrec₂ (fun (q : (ℕ × ℕ) × List Bool) (B : List (List Bool)) ↦
            Part.assert (q.2 ∈ B) fun _ ↦ Part.some ()) := by
          have hp : ComputablePred (fun qB : ((ℕ × ℕ) × List Bool) × List (List Bool) ↦
              qB.1.2 ∈ qB.2) :=
            (primrecRel_list_mem_peel.comp Primrec.snd
              (Primrec.snd.comp Primrec.fst)).computablePred
          exact hp.to_re
        exact Partrec.bind hcomp hchk
      have hre : REPred (fun q : (ℕ × ℕ) × List Bool ↦ (gr q).Dom) := Partrec.dom_re hgr
      obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hre
      refine ⟨c, fun q ↦ ?_⟩
      have hdom_iff : (gr q).Dom ↔
          ∃ B, B ∈ (peelIter cs L q.1.2 q.1.1 r.1).map Prod.snd ∧ q.2 ∈ B := by
        rw [Part.dom_iff_mem]
        constructor
        · rintro ⟨u, hu⟩
          obtain ⟨B, hB, hmem⟩ := Part.mem_bind_iff.mp hu
          exact ⟨B, hB, (Part.mem_assert_iff.mp hmem).1⟩
        · rintro ⟨B, hB, hmem⟩
          exact ⟨(), Part.mem_bind_iff.mpr
            ⟨B, hB, Part.mem_assert_iff.mpr ⟨hmem, Part.mem_some ()⟩⟩⟩
      rw [← hdom_iff]
      have hev : c.eval (encode q) =
          Part.map encode (Part.assert (gr q).Dom fun _ ↦ Part.some ()) := by
        have := congrArg (fun f ↦ f (encode q)) hc
        simpa using this
      constructor
      · intro hd
        have hmem_c : encode () ∈ c.eval (encode q) := by
          rw [hev]
          exact Part.mem_map encode (Part.mem_assert_iff.mpr ⟨hd, Part.mem_some ()⟩)
        obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp hmem_c
        exact ⟨t, by simp [Option.mem_def.mp ht]⟩
      · rintro ⟨t, ht⟩
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ht
        have hmem := Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr hv)
        rw [hev, Part.mem_map_iff] at hmem
        obtain ⟨u, hu, _⟩ := hmem
        exact (Part.mem_assert_iff.mp hu).1
    choose cB hcB using hcode_iter
    let cList : List Nat.Partrec.Code := (List.finRange (k + 1)).map cB
    let stepAll (q : (ℕ × ℕ) × List Bool) (t : ℕ) : Bool :=
      cList.any fun c ↦ (c.evaln t (encode q)).isSome
    have hstepAll : Primrec₂ stepAll := by
      have hrec : ∀ cs' : List Nat.Partrec.Code,
          Primrec₂ (fun (q : (ℕ × ℕ) × List Bool) (t : ℕ) ↦
            cs'.any fun c ↦ (c.evaln t (encode q)).isSome) := by
        intro cs'
        induction cs' with
        | nil => exact (Primrec.const false).to₂.of_eq fun _ _ ↦ rfl
        | cons c tl ih =>
          have h1 := primrec_evaln_isSome c (α := (ℕ × ℕ) × List Bool)
          exact (Primrec.or.comp h1 ih).to₂.of_eq fun _ _ ↦ by simp [List.any_cons]
      exact hrec cList
    refine rePred_iff_exists_primrec₂_bool.mpr ⟨stepAll, hstepAll, fun q ↦ ?_⟩
    constructor
    · rintro ⟨r, B, hB, hqB⟩
      obtain ⟨t, ht⟩ := (hcB r q).mp ⟨B, hB, hqB⟩
      refine ⟨t, List.any_eq_true.mpr ⟨cB r, ?_, ht⟩⟩
      exact List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩
    · rintro ⟨t, ht⟩
      obtain ⟨c, hc_mem, hc_some⟩ := List.any_eq_true.mp ht
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc_mem
      exact ⟨r, (hcB r q).mpr ⟨t, hc_some⟩⟩
  obtain ⟨stepB, hstepB, hspecB⟩ := rePred_iff_exists_primrec₂_bool.mp hRE_B
  let stepB' : (ℕ × List Bool) → ℕ → Bool := fun q t ↦ stepB ((q.1.unpair.1, q.1.unpair.2), q.2) t
  have hstepB' : Primrec₂ stepB' :=
    (hstepB.comp (((Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst))).pair
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst)))).pair
        (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂
  let enumBStep (code s : ℕ) (acc : List (List Bool)) : List (List Bool) :=
    let y := binaryWordEquiv s.unpair.1
    if stepB' (code, y) s.unpair.2 && decide (y ∉ acc) then acc ++ [y] else acc
  let enumB (code S : ℕ) : List (List Bool) := Nat.rec [] (enumBStep code) S
  have henumB_prim : Primrec₂ enumB := by
    have hy : Primrec (fun a : (ℕ × ℕ) × (ℕ × List (List Bool)) ↦
        binaryWordEquiv a.2.1.unpair.1) :=
      primrec_binaryWordEquiv.comp
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd)))
    have ht : Primrec (fun a : (ℕ × ℕ) × (ℕ × List (List Bool)) ↦ a.2.1.unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd))
    have hacc : Primrec (fun a : (ℕ × ℕ) × (ℕ × List (List Bool)) ↦ a.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hcond := Primrec.and.comp (hstepB'.comp ((Primrec.fst.comp Primrec.fst).pair hy) ht)
      (primrecRel_list_mem_peel.comp hacc hy).not.decide
    have hst := Primrec.ite (Primrec.eq.comp hcond (Primrec.const true))
      (Primrec.list_append.comp hacc (Primrec.list_cons.comp hy (Primrec.const []))) hacc
    exact (Primrec.nat_rec' Primrec.snd (Primrec.const []) hst.to₂).to₂.of_eq fun _ _ ↦ rfl
  let MB : List Bool → List Bool →. List Bool := fun p y ↦
    (Part.ofOption (unpairStrings y)).bind fun mn ↦
      Nat.rfindOpt fun S ↦ (enumB (Nat.pair mn.1.length mn.2.length) S)[ofBits p]?
  have hMB : IsPlainMachine MB := by
    have hunp : Partrec (fun py : List Bool × List Bool ↦ Part.ofOption (unpairStrings py.2)) :=
      (primrec_unpairStrings.to_comp.comp Computable.snd).ofOption
    have hopt : Primrec₂ (fun (a : (List Bool × List Bool) × (List Bool × List Bool)) (S : ℕ) ↦
        (enumB (Nat.pair a.2.1.length a.2.2.length) S)[ofBits a.1.1]?) :=
      (Primrec.list_getElem?.comp
        (henumB_prim.comp
          (Primrec₂.natPair.comp
            (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
          Primrec.snd)
        (primrec_ofBits.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).to₂
    exact isPlainMachine_iff.mpr (Partrec.bind hunp (Partrec.rfindOpt hopt.to_comp).to₂)
  obtain ⟨cM, hcM⟩ := plainComplexityCond_le_of_isPlainMachine hMB
  obtain ⟨cSym, hcSym⟩ := plainComplexity_le_add_cond
  let widthK : ℕ := Nat.clog 2 (k + 1)
  have hlog2_le_id : ∀ t : ℕ, 2 * Nat.log2 t ≤ t + 2 := fun t ↦ by
    have h2m : ∀ r : ℕ, 2 * r ≤ 2 ^ r + 2 := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ih =>
        rcases r with _ | r
        · simp
        · have := Nat.one_le_two_pow (n := r); rw [pow_succ, pow_succ]; omega
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    · have h1 := Nat.log2_self_le ht0
      have h2 := h2m (Nat.log2 t)
      omega
  refine ⟨widthK + cM + cSym + 4, fun n ↦ ?_⟩
  let m : ℕ := φ n
  have hm : m ≤ n := hφ n
  have hiter_inv : ∀ r ≤ k, ∀ AB ∈ peelIter cs L n m r,
      AB.1.Nodup ∧ (∀ x ∈ AB.1, x ∈ D n) ∧ AB.2.length ≤ r * 2 ^ m ∧
      (∀ x ∈ AB.1, ∀ s < r, ∃ y ∈ AB.2, ∃ S, symEvalAt cs s x S = some y) ∧
      #(D n) * (2 ^ m) ^ r ≤ AB.1.length * (2 ^ (n + 1)) ^ r := by
    intro r
    induction r with
    | zero =>
      intro _ AB hAB
      simp only [peelIter_zero, Part.mem_some_iff] at hAB; subst hAB
      have htoF : (dedupList (L n)).toFinset = D n := by
        rw [← hL_eq n]; ext x; simp [mem_dedupList_iff]
      refine ⟨dedupList_nodup (L n), fun x hx ↦ htoF ▸ List.mem_toFinset.mpr hx, by simp,
        fun _ _ _ hs ↦ by omega, ?_⟩
      simp [← htoF, List.toFinset_card_of_nodup (dedupList_nodup (L n))]
    | succ r ih =>
      intro hr AB' hAB'
      simp only [peelIter_succ, peelIterStep_def, Part.mem_bind_iff, Part.mem_map_iff] at hAB'
      obtain ⟨AB, hAB, ⟨A1, B1⟩, hnext, heq⟩ := hAB'; cases heq
      obtain ⟨hnd, hsub, hBlen, himg, hcard⟩ := ih (by omega) AB hAB
      have hlen_r : ∀ x ∈ AB.1, ∀ y, (∃ S, symEvalAt cs r x S = some y) → y.length = n := by
        intro x hx y ⟨S, hS⟩
        obtain ⟨i, hi⟩ := (hsym_iff x y).mp ⟨⟨r, by omega⟩, S, hS⟩
        exact hlen n i x y (hsub x hx) hi
      obtain ⟨hnd1, hsub1, hB1len, himg1, hcard1⟩ := peelNext_spec cs hm hnd hlen_r hnext
      refine ⟨hnd1, fun x hx ↦ hsub x (hsub1 x hx), ?_, ?_, ?_⟩
      · dsimp only
        rw [List.length_append]
        have hmul_eq : (r + 1) * 2 ^ m = r * 2 ^ m + 2 ^ m := by ring
        omega
      · intro x hx s hs
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hs) with rfl | hlt
        · obtain ⟨y, hyB1, S, hS⟩ := himg1 x hx
          exact ⟨y, List.mem_append_right _ hyB1, S, hS⟩
        · obtain ⟨y, hyB, S, hS⟩ := himg x (hsub1 x hx) s hlt
          exact ⟨y, List.mem_append_left _ hyB, S, hS⟩
      · calc #(D n) * (2 ^ m) ^ (r + 1)
            = (#(D n) * (2 ^ m) ^ r) * 2 ^ m := by rw [pow_succ]; ring
          _ ≤ (AB.1.length * (2 ^ (n + 1)) ^ r) * 2 ^ m := Nat.mul_le_mul_right _ hcard
          _ = (AB.1.length * 2 ^ m) * (2 ^ (n + 1)) ^ r := by ring
          _ ≤ (A1.length * 2 ^ (n + 1)) * (2 ^ (n + 1)) ^ r := Nat.mul_le_mul_right _ hcard1
          _ = A1.length * (2 ^ (n + 1)) ^ (r + 1) := by rw [pow_succ]; ring
  have hex_max : ∃ j ≤ k, (peelIter cs L n m j).Dom ∧
      (j < k → ¬(peelIter cs L n m (j + 1)).Dom) := by
    classical
    have hfin : ∃ s, s ≤ k ∧ (peelIter cs L n m (k - s)).Dom := ⟨k, le_rfl, by simp⟩
    have hs₀_spec := Nat.find_spec hfin
    refine ⟨k - Nat.find hfin, Nat.sub_le k _, hs₀_spec.2, fun hlt hdom1 ↦ ?_⟩
    have hsub_eq : k - (Nat.find hfin - 1) = k - Nat.find hfin + 1 := by omega
    exact Nat.find_min hfin (by omega) ⟨by omega, hsub_eq ▸ hdom1⟩
  obtain ⟨j, hj_le, hj_dom, hj_max⟩ := hex_max
  let ABj := (peelIter cs L n m j).get hj_dom
  have hABj_mem : ABj ∈ peelIter cs L n m j := Part.get_mem hj_dom
  obtain ⟨hAj_nd, hAj_sub, hBj_len, hAj_img, hAj_card⟩ := hiter_inv j hj_le ABj hABj_mem
  have hsetB_sub : ∀ y, (∃ t, stepB' (Nat.pair m n, y) t = true) → y ∈ ABj.2 := by
    intro y ⟨t, ht⟩
    have h1 : stepB ((m, n), y) t = true := by simpa [stepB', Nat.unpair_pair] using ht
    obtain ⟨r, B, hBr, hyB⟩ := (hspecB ((m, n), y)).mpr ⟨t, h1⟩
    rw [Part.mem_map_iff] at hBr; obtain ⟨ABr, hABr, rfl⟩ := hBr
    have hr_le_j : r.1 ≤ j := by
      by_contra hgt; push Not at hgt
      have hdom_down : ∀ a b, a ≤ b → (peelIter cs L n m b).Dom → (peelIter cs L n m a).Dom := by
        intro a b hab
        induction hab with
        | refl => exact id
        | @step b' _ ihb =>
          intro hd
          rw [Nat.succ_eq_add_one, peelIter_succ] at hd
          exact ihb (Part.bind_dom.mp hd).1
      exact hj_max (by omega)
        (hdom_down (j + 1) r.1 (by omega) (Part.dom_iff_mem.mpr ⟨ABr, hABr⟩))
    have hB_pref : ∀ a b, a ≤ b → ∀ ABa ∈ peelIter cs L n m a, ∀ ABb ∈ peelIter cs L n m b,
        ABa.2 <+: ABb.2 := by
      intro a b hab
      induction hab with
      | refl => intro ABa ha ABb hb; rw [Part.mem_unique ha hb]
      | @step b' _ ihb =>
        intro ABa ha ABb hb
        rw [Nat.succ_eq_add_one] at hb
        simp only [peelIter_succ, peelIterStep_def, Part.mem_bind_iff, Part.mem_map_iff] at hb
        obtain ⟨ABprev, hprev, ⟨_, B1⟩, _, hEq⟩ := hb
        cases hEq
        exact (ihb ABa ha ABprev hprev).trans (List.prefix_append _ _)
    exact (hB_pref r.1 j hr_le_j ABr hABr ABj hABj_mem).subset hyB
  have hC_Bj : ∀ y ∈ ABj.2,
      plainComplexity y ≤ m + 2 * plainComplexityPair (natAsString m) (natAsString n) +
        (widthK + cM + cSym + 2) := by
    intro y hy
    have hABj_map : ABj.2 ∈ (peelIter cs L n m j).map Prod.snd :=
      Part.mem_map Prod.snd hABj_mem
    obtain ⟨t₀, ht₀⟩ := (hspecB ((m, n), y)).mp ⟨⟨j, Nat.lt_succ_of_le hj_le⟩, ABj.2, hABj_map, hy⟩
    have ht₀' : stepB' (Nat.pair m n, y) t₀ = true := by
      simpa [stepB', Nat.unpair_pair] using ht₀
    have henum_props : ∀ S, (enumB (Nat.pair m n) S).Nodup ∧
        ∀ z ∈ enumB (Nat.pair m n) S, ∃ t, stepB' (Nat.pair m n, z) t = true := by
      intro S
      induction S with
      | zero => simp [enumB]
      | succ S ih =>
        change (enumBStep (Nat.pair m n) S (enumB (Nat.pair m n) S)).Nodup ∧
          ∀ z ∈ enumBStep (Nat.pair m n) S (enumB (Nat.pair m n) S),
            ∃ t, stepB' (Nat.pair m n, z) t = true
        dsimp only [enumBStep]
        split_ifs with hcond
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          refine ⟨List.nodup_append.mpr ⟨ih.1, List.nodup_singleton _, fun a ha b hb hab ↦ by
            rw [List.mem_singleton] at hb; subst hb; subst hab; exact hcond.2 ha⟩, fun z hz ↦ ?_⟩
          rw [List.mem_append, List.mem_singleton] at hz
          exact hz.elim (ih.2 z) (fun hzy ↦ hzy ▸ ⟨S.unpair.2, hcond.1⟩)
        · exact ih
    have henum_mono : ∀ {S₁ S₂}, S₁ ≤ S₂ →
        enumB (Nat.pair m n) S₁ <+: enumB (Nat.pair m n) S₂ := by
      intro S₁ S₂ hS
      induction hS with
      | refl => exact List.prefix_rfl
      | @step S _ ih =>
        refine ih.trans ?_
        change enumB (Nat.pair m n) S <+: enumBStep (Nat.pair m n) S (enumB (Nat.pair m n) S)
        dsimp only [enumBStep]
        split_ifs <;> [exact List.prefix_append _ _; exact List.prefix_rfl]
    let S₀ := Nat.pair (binaryWordEquiv.symm y) t₀ + 1
    have hy_in : y ∈ enumB (Nat.pair m n) S₀ := by
      change y ∈ enumBStep (Nat.pair m n) (Nat.pair (binaryWordEquiv.symm y) t₀)
        (enumB (Nat.pair m n) (Nat.pair (binaryWordEquiv.symm y) t₀))
      dsimp only [enumBStep]
      rw [Nat.unpair_pair, Equiv.apply_symm_apply, ht₀']
      split_ifs with hcond
      · simp
      · simp only [Bool.true_and, Bool.not_eq_true, decide_eq_false_iff_not, not_not] at hcond
        exact hcond
    obtain ⟨idx, hidx_lt, hget⟩ := List.mem_iff_getElem.mp hy_in
    have hlen_le : (enumB (Nat.pair m n) S₀).length ≤ k * 2 ^ m := by
      have hsub : (enumB (Nat.pair m n) S₀).toFinset ⊆ ABj.2.toFinset := fun z hz ↦
        List.mem_toFinset.mpr (hsetB_sub z ((henum_props S₀).2 z (List.mem_toFinset.mp hz)))
      have h1 := List.toFinset_card_of_nodup (henum_props S₀).1
      have h2 := Finset.card_le_card hsub
      have h3 := List.toFinset_card_le ABj.2
      have h4 := Nat.mul_le_mul_right (2 ^ m) hj_le
      omega
    have hidx_pow : idx < 2 ^ (m + widthK) := by
      have hk_pow : k < 2 ^ widthK := by
        have hclog : k + 1 ≤ 2 ^ widthK := Nat.le_pow_clog (by decide : 1 < 2) (k + 1)
        omega
      have hmul := Nat.mul_lt_mul_of_pos_right hk_pow (by positivity : 0 < 2 ^ m)
      rw [pow_add, mul_comm (2 ^ m)]; omega
    let p : List Bool := padBits (m + widthK) idx
    have hpmem : y ∈ MB p (pairStrings (natAsString m) (natAsString n)) := by
      have hS₀_some : (enumB (Nat.pair m n) S₀)[ofBits p]? = some y := by
        rw [ofBits_padBits_of_lt hidx_pow, List.getElem?_eq_getElem hidx_lt, hget]
      have hdom : (Nat.rfindOpt fun S ↦ (enumB (Nat.pair m n) S)[ofBits p]?).Dom :=
        Nat.rfindOpt_dom.mpr ⟨S₀, y, hS₀_some⟩
      obtain ⟨S', hS'⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
      have heq_y : (Nat.rfindOpt fun S ↦ (enumB (Nat.pair m n) S)[ofBits p]?).get hdom = y := by
        rcases le_total S' S₀ with hle | hle
        · obtain ⟨tail, htail⟩ := henum_mono hle
          have h1 := List.getElem?_append_left (List.getElem?_eq_some_iff.mp hS').1 (l₂ := tail)
          rw [htail, hS₀_some, hS'] at h1; exact Option.some.inj h1.symm
        · obtain ⟨tail, htail⟩ := henum_mono hle
          have hlt₀ : ofBits p < (enumB (Nat.pair m n) S₀).length := by
            rw [ofBits_padBits_of_lt hidx_pow]; exact hidx_lt
          have h1 := List.getElem?_append_left hlt₀ (l₂ := tail)
          rw [htail, hS', hS₀_some] at h1; exact Option.some.inj h1
      have hrf : y ∈ Nat.rfindOpt fun S ↦ (enumB (Nat.pair m n) S)[ofBits p]? :=
        heq_y ▸ Part.get_mem hdom
      dsimp only [MB]
      rw [unpairStrings_pairStrings, Part.mem_bind_iff]
      exact ⟨(natAsString m, natAsString n), Part.mem_ofOption.mpr rfl, by
        simpa [length_natAsString] using hrf⟩
    have hcond : plainComplexityCond y (pairStrings (natAsString m) (natAsString n)) ≤
        m + widthK + cM := by
      have h1 := hcM p y (pairStrings (natAsString m) (natAsString n)) hpmem
      rw [length_padBits] at h1; omega
    have hsym := hcSym (pairStrings (natAsString m) (natAsString n)) y
    have hlog := hlog2_le_id (plainComplexityPair (natAsString m) (natAsString n))
    rw [plainComplexityPair_def] at hlog ⊢; omega
  classical
  let E : Finset (List Bool) :=
    if j = k then ABj.1.toFinset
    else ABj.1.toFinset.filter fun x ↦ ¬∃ y, ∃ S, symEvalAt cs j x S = some y
  have hE_sub : E ⊆ D n := fun x hx ↦ by
    dsimp only [E] at hx; split_ifs at hx
    · exact hAj_sub x (List.mem_toFinset.mp hx)
    · exact hAj_sub x (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
  have hE_img : ∀ x ∈ E, ∀ (i : Fin k) (τ : List Bool), τ ∈ Γ i x → τ ∈ ABj.2 := by
    intro x hx i τ hτ
    obtain ⟨r, S, hr⟩ := (hsym_iff x τ).mpr ⟨i, hτ⟩
    dsimp only [E] at hx; split_ifs at hx with hjk
    · obtain ⟨y, hyB, S', hS'⟩ := hAj_img x (List.mem_toFinset.mp hx) r.1 (by omega)
      exact (symEvalAt_unique cs r.1 x τ y hr hS') ▸ hyB
    · obtain ⟨hxA, hnotj⟩ := Finset.mem_filter.mp hx
      have hr_lt_j : r.1 < j := by
        by_contra hge; push Not at hge
        obtain ⟨z, hz⟩ := symEvalAt_downward cs (by omega : j ≤ r.1) hr
        exact hnotj ⟨z, S, hz⟩
      obtain ⟨y, hyB, S', hS'⟩ := hAj_img x (List.mem_toFinset.mp hxA) r.1 hr_lt_j
      exact (symEvalAt_unique cs r.1 x τ y hr hS') ▸ hyB
  have hE_card_nat : #(D n) * (2 ^ m) ^ k ≤ E.card * (2 ^ (n + 1)) ^ k := by
    dsimp only [E]; split_ifs with hjk
    · subst hjk; rw [List.toFinset_card_of_nodup hAj_nd]; exact hAj_card
    · have hj_lt : j < k := lt_of_le_of_ne hj_le hjk
      have hnot_dom_next : ¬(peelNext cs n m j ABj.1).Dom := fun hd ↦ by
        apply hj_max hj_lt
        rw [peelIter_succ, Part.bind_dom]
        refine ⟨hj_dom, ?_⟩
        rw [peelIterStep_def]
        obtain ⟨AB', hAB'⟩ := Part.dom_iff_mem.mp hd
        exact Part.dom_iff_mem.mpr ⟨_, Part.mem_map _ hAB'⟩
      have hdom_card : ∀ S, 2 * (peelPairs cs j ABj.1 S).length < ABj.1.length := by
        intro S; by_contra hge; push Not at hge
        apply hnot_dom_next
        have hdom_opt : (peelFind cs j ABj.1).Dom := by
          rw [peelFind_def]
          exact Nat.rfindOpt_dom.mpr ⟨S, peelPairs cs j ABj.1 S, by simp [hge]⟩
        rw [peelNext_def]
        exact Part.dom_iff_mem.mpr ⟨_, Part.mem_map (peelExtract (n, m)) (Part.get_mem hdom_opt)⟩
      let Halting : Finset (List Bool) :=
        ABj.1.toFinset.filter fun x ↦ ∃ y, ∃ S, symEvalAt cs j x S = some y
      have hHalting_card : 2 * Halting.card < ABj.1.length := by
        have hstep_ex : ∀ x : Halting, ∃ S, (symEvalAt cs j x.1 S).isSome := fun x ↦ by
          obtain ⟨y, S, hS⟩ := (Finset.mem_filter.mp x.2).2; exact ⟨S, by simp [hS]⟩
        choose S_of hS_of using hstep_ex
        let Smax : ℕ := Finset.sup Finset.univ S_of
        have hsub : Halting ⊆ ((peelPairs cs j ABj.1 Smax).map Prod.fst).toFinset := by
          intro x hx
          rw [List.mem_toFinset, List.mem_map]
          obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hS_of ⟨x, hx⟩)
          have hSmax :=
            symEvalAt_mono cs j x y (Finset.le_sup (Finset.mem_univ (⟨x, hx⟩ : Halting))) hy
          exact ⟨(x, y), (peelPairs_mem_iff cs j ABj.1 Smax x y).mpr
            ⟨List.mem_toFinset.mp (Finset.mem_filter.mp hx).1, hSmax⟩, rfl⟩
        have h1 := Finset.card_le_card hsub
        have h2 := (List.toFinset_card_le ((peelPairs cs j ABj.1 Smax).map Prod.fst)).trans_eq
          (List.length_map _)
        have h3 := hdom_card Smax; omega
      have hcard_sum :
          (ABj.1.toFinset.filter fun x ↦ ¬∃ y, ∃ S, symEvalAt cs j x S = some y).card +
            Halting.card = ABj.1.length := by
        rw [add_comm, Finset.card_filter_add_card_filter_not,
          List.toFinset_card_of_nodup hAj_nd]
      have hE_half : ABj.1.length ≤
          2 * (ABj.1.toFinset.filter fun x ↦ ¬∃ y, ∃ S, symEvalAt cs j x S = some y).card := by
        omega
      have hpow_step : (2 ^ m) ^ (k - j) * 2 ≤ (2 ^ (n + 1)) ^ (k - j) := by
        have h1 : (2 ^ m) ^ (k - j) ≤ (2 ^ n) ^ (k - j) :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hm) _
        have h2 : (2 ^ n) ^ (k - j) * 2 ^ (k - j) = (2 ^ (n + 1)) ^ (k - j) := by
          rw [← mul_pow, pow_succ]
        have h3 : 2 ≤ 2 ^ (k - j) := by
          calc 2 = 2 ^ 1 := by ring
            _ ≤ 2 ^ (k - j) := Nat.pow_le_pow_right (by decide) (by omega)
        nlinarith [Nat.mul_le_mul_left ((2 ^ n) ^ (k - j)) h3]
      have hsplit_k : j + (k - j) = k := by omega
      have hmul_pow : (2 ^ m) ^ k = (2 ^ m) ^ j * (2 ^ m) ^ (k - j) := by
        conv_lhs => rw [← hsplit_k]
        exact pow_add (2 ^ m) j (k - j)
      calc #(D n) * (2 ^ m) ^ k
          = (#(D n) * (2 ^ m) ^ j) * (2 ^ m) ^ (k - j) := by rw [hmul_pow, mul_assoc]
        _ ≤ (ABj.1.length * (2 ^ (n + 1)) ^ j) * (2 ^ m) ^ (k - j) :=
            Nat.mul_le_mul_right _ hAj_card
        _ ≤ (2 * (ABj.1.toFinset.filter fun x ↦ ¬∃ y, ∃ S, symEvalAt cs j x S = some y).card *
              (2 ^ (n + 1)) ^ j) * (2 ^ m) ^ (k - j) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hE_half)
        _ = (ABj.1.toFinset.filter fun x ↦ ¬∃ y, ∃ S, symEvalAt cs j x S = some y).card *
              (2 ^ (n + 1)) ^ j * ((2 ^ m) ^ (k - j) * 2) := by ring
        _ ≤ (ABj.1.toFinset.filter fun x ↦ ¬∃ y, ∃ S, symEvalAt cs j x S = some y).card *
              (2 ^ (n + 1)) ^ j * (2 ^ (n + 1)) ^ (k - j) :=
            Nat.mul_le_mul_left _ hpow_step
        _ = (ABj.1.toFinset.filter fun x ↦ ¬∃ y, ∃ S, symEvalAt cs j x S = some y).card *
              (2 ^ (n + 1)) ^ k := by rw [mul_assoc, ← pow_add, hsplit_k]
  have hD_pos : 0 < #(D n) := Finset.card_pos.mpr (hD_ne n)
  have hE_ne : E.Nonempty := Finset.card_pos.mp (by
    by_contra h0; have hE0 : E.card = 0 := by omega
    rw [hE0, zero_mul] at hE_card_nat
    have : 0 < #(D n) * (2 ^ m) ^ k := by positivity
    omega)
  have hE_real :
      (2 : ℝ) ^ (Real.logb 2 (#(D n) : ℝ) - ((n - m + 1 : ℕ) : ℝ) * (k : ℝ)) ≤ (E.card : ℝ) := by
    have hD_Rpos : (0 : ℝ) < (#(D n) : ℝ) := by exact_mod_cast hD_pos
    have hnatR : (#(D n) : ℝ) * ((2 : ℝ) ^ m) ^ k ≤ (E.card : ℝ) * ((2 : ℝ) ^ (n + 1)) ^ k := by
      exact_mod_cast hE_card_nat
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      Real.rpow_logb (by norm_num) (by norm_num) hD_Rpos,
      div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (((n - m + 1 : ℕ) : ℝ) * (k : ℝ)))]
    have hexp_eq : ((2 : ℝ) ^ (n + 1)) ^ k =
        ((2 : ℝ) ^ m) ^ k * (2 : ℝ) ^ (((n - m + 1 : ℕ) : ℝ) * (k : ℝ)) := by
      have hnat_exp : (n + 1) * k = m * k + (n - m + 1) * k := by
        have : n + 1 = m + (n - m + 1) := by omega
        rw [this, add_mul]
      rw [← pow_mul, ← pow_mul, ← Real.rpow_natCast (2 : ℝ) ((n + 1) * k),
        ← Real.rpow_natCast (2 : ℝ) (m * k), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      have hcast : ((m * k : ℕ) : ℝ) + ((n - m + 1 : ℕ) : ℝ) * (k : ℝ) =
          (((m * k + (n - m + 1) * k : ℕ)) : ℝ) := by push_cast; ring
      rw [hcast, ← hnat_exp]
    rw [hexp_eq] at hnatR
    have hpos2m : (0 : ℝ) < ((2 : ℝ) ^ m) ^ k := by positivity
    nlinarith
  obtain ⟨x, hxE, hxC⟩ := exists_mem_gt_plainComplexity_real hE_ne hE_real
  refine ⟨x, hE_sub hxE, ?_, fun i τ hτ ↦ ?_⟩
  · push_cast at hxC ⊢; linarith
  · have hCτ := hC_Bj τ (hE_img x hxE i τ hτ)
    have hCτR : (plainComplexity τ : ℝ) ≤
        (φ n : ℝ) + 2 * (plainComplexityPair (natAsString (φ n)) (natAsString n) : ℝ) +
          ((widthK + cM + cSym + 2 : ℕ) : ℝ) := by exact_mod_cast hCτ
    push_cast at hCτR ⊢; linarith

end LemmaNegativePartialTwo

end Papers.arxiv_1806_05936

end

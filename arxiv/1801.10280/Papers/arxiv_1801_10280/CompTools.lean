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

public import PaperLib.Computability.Primrec.Arithmetic
public import Papers.arxiv_1801_10280.Defs

import PaperLib.Computability.TuringDegree.Enumeration.Basic
import PaperLib.Computability.Primrec.NormalForm
import TauCeti.Computability.Enumeration.Serialization
import TauCeti.Computability.RE

/-!
# Shared Type-2 Computability and Bounded-Search Helpers

Internal computability, prefix-machine, bounded-search, and c.e.-stage helpers used across the
modules of `Papers.arxiv_1801_10280`.
-/

public section

open scoped Topology
open Weihrauch Computability

namespace Papers.arxiv_1801_10280

/-! ### Basic `Primrec`, `Computable`, and tuple-projection combinators -/

/-- Canonical `ℕ` code for a rational `q : ℚ`. -/
abbrev encodeRat (q : ℚ) : ℕ := @Encodable.encode ℚ Primcodable.toEncodable q

/-- Decoding `encodeRat q` recovers `q`. -/
lemma ofNat_encodeRat (q : ℚ) : Denumerable.ofNat ℚ (encodeRat q) = q :=
  Denumerable.ofNat_encode q

/-- `Computable₂` wrapper from a uncurried `Computable` proof. -/
lemma computable₂_mk {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → β → σ} {g : α × β → σ} (hg : Computable g) (hfg : ∀ a b, g (a, b) = f a b) :
    Computable₂ f :=
  (hg.of_eq fun p ↦ hfg p.1 p.2).to₂

/-- `Computable` wrapper for boolean `if ... = true then ... else ...`. -/
lemma computable_ite_bool {α σ : Type*} [Primcodable α] [Primcodable σ]
    {c : α → Bool} {f g : α → σ} (hc : Computable c) (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ if c a = true then f a else g a :=
  (Computable.cond hc hf hg).of_eq fun a ↦ by cases c a <;> rfl

/-- Computability of `List.getD`. -/
lemma comp_getD {α β : Type*} [Primcodable α] [Primcodable β] (d : β)
    {l : α → List β} {i : α → ℕ} (hl : Computable l) (hi : Computable i) :
    Computable fun a ↦ (l a).getD (i a) d := (Primrec.list_getD d).to_comp.comp hl hi

/-- Computability of `Nat.pair`. -/
lemma comp_npair {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ Nat.pair (f a) (g a) :=
  Primrec₂.natPair.to_comp.comp hf hg

/-- Computability of natural addition. -/
lemma comp_add {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

/-- Computability of natural multiplication. -/
lemma comp_mul {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

/-- Computability of boolean `&&`. -/
lemma comp_and {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ f a && g a :=
  Primrec.and.to_comp.comp hf hg

/-- Computability of boolean `||`. -/
lemma comp_or {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ f a || g a :=
  Primrec.or.to_comp.comp hf hg

/-- Computability of boolean `!`. -/
lemma comp_not {α : Type*} [Primcodable α] {f : α → Bool}
    (hf : Computable f) : Computable fun a ↦ !(f a) := Primrec.not.to_comp.comp hf

/-- Computability of `decide (f a = g a)`. -/
lemma comp_eq {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ decide (f a = g a) := Primrec.eq.decide.to_comp.comp hf hg

/-- Computability of `decide (f a ≤ g a)`. -/
lemma comp_le {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ decide (f a ≤ g a) :=
  Primrec.nat_le.decide.to_comp.comp hf hg

/-- Computability of `decide (f a < g a)`. -/
lemma comp_lt {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ decide (f a < g a) :=
  Primrec.nat_lt.decide.to_comp.comp hf hg

/-- Primitive recursiveness of `n ↦ n.unpair.1`. -/
lemma primrec_fst_unpair : Primrec fun n : ℕ ↦ n.unpair.1 := Primrec.fst.comp Primrec.unpair

/-- Primitive recursiveness of `n ↦ n.unpair.2`. -/
lemma primrec_snd_unpair : Primrec fun n : ℕ ↦ n.unpair.2 := Primrec.snd.comp Primrec.unpair

/-- Computability of `n ↦ n.unpair.1`. -/
lemma computable_unpair1 : Computable fun n : ℕ ↦ n.unpair.1 := primrec_fst_unpair.to_comp

/-- Computability of `n ↦ n.unpair.2`. -/
lemma computable_unpair2 : Computable fun n : ℕ ↦ n.unpair.2 := primrec_snd_unpair.to_comp

/-- Computability of `n ↦ n.unpair.2.unpair.1`. -/
lemma computable_unpair21 : Computable fun n : ℕ ↦ n.unpair.2.unpair.1 :=
  computable_unpair1.comp computable_unpair2

/-- Computability of `n ↦ n.unpair.2.unpair.2`. -/
lemma computable_unpair22 : Computable fun n : ℕ ↦ n.unpair.2.unpair.2 :=
  computable_unpair2.comp computable_unpair2

/-- Computability of `n ↦ n.unpair.2.unpair.2.unpair.1`. -/
lemma computable_unpair221 : Computable fun n : ℕ ↦ n.unpair.2.unpair.2.unpair.1 :=
  computable_unpair1.comp computable_unpair22

/-- Computability of `n ↦ n.unpair.2.unpair.2.unpair.2`. -/
lemma computable_unpair222 : Computable fun n : ℕ ↦ n.unpair.2.unpair.2.unpair.2 :=
  computable_unpair2.comp computable_unpair22

/-- Computability of rational strict inequality decision. -/
lemma computable_rat_lt_decide : Computable fun p : ℚ × ℚ ↦ decide (p.1 < p.2) :=
  computablePred_rat_lt.decide

private lemma computable_nat_le_decide : Computable fun p : ℕ × ℕ ↦ decide (p.1 ≤ p.2) :=
  Primrec.nat_le.decide.to_comp

private lemma computable_nat_lt_decide : Computable fun p : ℕ × ℕ ↦ decide (p.1 < p.2) :=
  Primrec.nat_lt.decide.to_comp

private lemma computable_nat_eq_decide : Computable fun p : ℕ × ℕ ↦ decide (p.1 = p.2) :=
  Primrec.eq.decide.to_comp

/-- Computability of `Nat.pair` as `Computable₂`. -/
lemma computable_natPair : Computable₂ Nat.pair :=
  Computable₂.mk <| (Primrec.encode (α := ℕ × ℕ)).to_comp.of_eq fun _ ↦ rfl

/-- Computability of list decoding `(Encodable.decode (α := List ℕ) n).getD []`. -/
lemma computable_decodeList :
    Computable fun n : ℕ ↦ (Encodable.decode (α := List ℕ) n).getD [] :=
  (Primrec.option_getD.comp Primrec.decode (Primrec.const [])).to_comp

/-- Defaulted lookup `(u[i]?).getD 0` on `List ℕ`. -/
def listGetNat (u : List ℕ) (i : ℕ) : ℕ := (u[i]?).getD 0

/-- Definitional equality for `listGetNat`. -/
lemma listGetNat_apply (u : List ℕ) (i : ℕ) : listGetNat u i = (u[i]?).getD 0 := by rfl

/-- Primitive recursiveness of `listGetNat`. -/
lemma primrec_listGetNat : Primrec₂ listGetNat :=
  (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
    (Primrec.const 0)).to₂

/-- Prefix-word lookup lemma for `listGetNat`. -/
lemma listGetNat_prefixWord {p : ℕ → ℕ} {n i : ℕ} (hi : i < n) :
    listGetNat (prefixWord p n) i = p i := by
  simp only [listGetNat]
  have hlen : i < (prefixWord p n).length := by simpa [length_prefixWord] using hi
  rw [List.getElem?_eq_getElem hlen, getElem_prefixWord p n i hlen]; rfl

/-- Decodes `k : ℕ` into a `List ℕ`, returning `[]` on invalid encodings. -/
def decList (k : ℕ) : List ℕ := (Encodable.decode k : Option (List ℕ)).getD []

/-- Extracts coordinate `r` of the encoded list `decList j`. -/
def epField (r j : ℕ) : ℕ := (decList j).getD r 0

/-- Definitional equality for `decList`. -/
lemma decList_apply (k : ℕ) : decList k = (Encodable.decode k : Option (List ℕ)).getD [] := by rfl

/-- Definitional equality for `epField`. -/
lemma epField_apply (r j : ℕ) : epField r j = (decList j).getD r 0 := by rfl

/-- Simplification of `decList (Encodable.encode xs)`. -/
@[simp] lemma decList_encode (xs : List ℕ) : decList (Encodable.encode xs) = xs := by
  simp [decList]

/-- Computability of `decList`. -/
lemma computable_decList : Computable decList :=
  (Computable.option_getD Computable.decode (Computable.const ([] : List ℕ))).of_eq fun _ ↦ rfl

/-- Computability of `epField r`. -/
lemma computable_epField (r : ℕ) : Computable (epField r) :=
  (Primrec.list_getD 0).to_comp.comp computable_decList (Computable.const r)

/-! ### Prefix-read and bounded Type-2 computability combinators -/

/-- Prefix stability of `List.getD` along `u <+: v`. -/
lemma getD_prefixWord_of_lt_le {u v : List ℕ} {i : ℕ} (huv : u <+: v) (hi : i < u.length) :
    v.getD i 0 = u.getD i 0 := by
  have hiv : i < v.length := lt_of_lt_of_le hi huv.length_le
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hiv, huv.getElem hi]

/-- Type-2 computability from a fixed computable prefix requirement `req`. -/
lemma isType2Computable_of_fixed_req {req : ℕ → ℕ} {out : List ℕ → ℕ → ℕ}
    {F : (ℕ → ℕ) → ℕ → ℕ} (hreq_comp : Computable req) (hout_comp : Computable₂ out)
    (hout_pref : ∀ ⦃u v : List ℕ⦄ ⦃m : ℕ⦄, u <+: v → req m ≤ u.length → out v m = out u m)
    (heval : ∀ (p : ℕ → ℕ) (m : ℕ), out (prefixWord p (req m)) m = F p m) :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (F p)) :=
  IsType2Computable.of_req_out (req := fun _ m ↦ req m)
    (hreq_comp.comp Computable.snd).to₂ hout_comp (fun _ _ _ _ _ ↦ rfl) hout_pref
    (fun p m ↦ ⟨req m, le_rfl, by simpa [length_prefixWord] using heval p m⟩)

/-- Type-2 computability from a prefix-slice evaluation rule `step (prefixWord p (req₀ m)) m`. -/
lemma isType2Computable_of_prefixRead {req₀ : ℕ → ℕ} {step : List ℕ → ℕ → ℕ}
    {F : (ℕ → ℕ) → ℕ → ℕ} (hreq : Computable req₀) (hstep : Computable₂ step)
    (hF : ∀ p m, F p m = step (prefixWord p (req₀ m)) m) :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (F p)) :=
  IsType2Computable.of_req_out
    (req := fun _ m ↦ req₀ m) (out := fun w m ↦ step (w.take (req₀ m)) m)
    (hreq.comp Computable.snd).to₂
    (hstep.comp (Primrec.list_take.to_comp.comp (hreq.comp Computable.snd) Computable.fst)
      Computable.snd).to₂
    (fun _ _ _ _ _ ↦ rfl)
    (fun u _ _ huv hlen ↦ by rcases huv with ⟨t, rfl⟩; rw [List.take_append_of_le_length hlen])
    fun p m ↦ ⟨req₀ m, le_rfl, by rw [List.take_of_length_le (by simp), hF]⟩

/-- Type-2 computability of a two-stage prefix reader. -/
lemma isType2Computable_of_twoStageRead {rIdx : ℕ → ℕ} {bound₁ : ℕ → ℕ → ℕ}
    {step : List ℕ → ℕ → ℕ} {F : (ℕ → ℕ) → ℕ → ℕ}
    (hrIdx : Computable rIdx) (hbound : Computable₂ bound₁) (hstep : Computable₂ step)
    (hF : ∀ p m,
      F p m = step (prefixWord p (max (rIdx m + 1) (bound₁ (p (rIdx m)) m))) m) :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (F p)) := by
  let req : List ℕ → ℕ → ℕ := fun w m ↦ max (rIdx m + 1) (bound₁ (w.getD (rIdx m) 0) m)
  have hreq : Computable₂ req := (Primrec.nat_max.to_comp.comp
    (Computable.succ.comp (hrIdx.comp Computable.snd))
    (hbound.comp ((Primrec.list_getD 0).to_comp.comp Computable.fst
      (hrIdx.comp Computable.snd)) Computable.snd)).to₂
  refine IsType2Computable.of_req_out hreq
    (hstep.comp (Primrec.list_take.to_comp.comp hreq Computable.fst) Computable.snd).to₂
    (fun u _ m huv _ ↦ by
      dsimp only [req] at *; rcases huv with ⟨t, rfl⟩
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega : rIdx m < u.length)])
    (fun u _ m huv hlen ↦ by
      dsimp only [req] at hlen ⊢; rcases huv with ⟨t, rfl⟩
      have hv : (u ++ t).getD (rIdx m) 0 = u.getD (rIdx m) 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : rIdx m < u.length)]
      rw [hv, List.take_append_of_le_length hlen])
    fun p m ↦ by
      let n := max (rIdx m + 1) (bound₁ (p (rIdx m)) m)
      have hreqn : req (prefixWord p n) m = n := by
        dsimp only [req]; rw [getD_prefixWord p (by dsimp only [n]; omega) 0]
      exact ⟨n, hreqn.le, by rw [hreqn, List.take_of_length_le (by simp [n]), hF]⟩

/-- Type-2 computability of `p ↦ fun i ↦ g (prefixWord p (bound i)) i`. -/
lemma isType2Computable_of_bounded {bound : ℕ → ℕ} {g : List ℕ → ℕ → ℕ}
    (hbound : Computable bound) (hg : Computable₂ g) :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some fun i ↦ g (prefixWord p (bound i)) i) := by
  let step : List ℕ → ℕ → Option ℕ := fun w i ↦
    bif decide (bound i ≤ w.length) then some (g (w.take (bound i)) i) else none
  have hle : Computable fun wi : List ℕ × ℕ ↦ decide (bound wi.2 ≤ wi.1.length) :=
    computable_nat_le_decide.comp
      ((hbound.comp Computable.snd).pair (Computable.list_length.comp Computable.fst))
  have htake : Computable fun wi : List ℕ × ℕ ↦ wi.1.take (bound wi.2) :=
    Primrec.list_take.to_comp.comp (hbound.comp Computable.snd) Computable.fst
  have hcomp : Computable₂ step := Computable₂.mk <| (Computable.cond hle
    (Computable.option_some.comp (hg.comp htake Computable.snd)) (Computable.const none)).of_eq
    fun _ ↦ rfl
  have hcons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv i _ hb ↦ by
    dsimp only [step] at hb ⊢
    cases hbu : decide (bound i ≤ u.length) <;>
      simp only [hbu, Bool.cond_false, Bool.cond_true] at hb
    · cases hb
    · have hbu' := of_decide_eq_true hbu; rcases huv with ⟨t, rfl⟩
      have hb' := Option.some.inj hb
      have hbuv : bound i ≤ (u ++ t).length := hbu'.trans (by simp)
      rw [decide_eq_true hbuv, Bool.cond_true, List.take_append_of_le_length hbu', hb']
  refine IsType2Computable.of_step hcomp hcons fun p q ↦ ?_
  rw [Part.mem_some_iff, funext_iff]
  refine ⟨fun h i ↦ ⟨bound i,
      by simp [step, List.take_of_length_le (length_prefixWord p (bound i)).le, h i]⟩,
    fun h i ↦ ?_⟩
  obtain ⟨n, hn⟩ := h i; dsimp only [step] at hn
  cases hbn : decide (bound i ≤ (prefixWord p n).length) <;>
    simp only [hbn, Bool.cond_false, Bool.cond_true] at hn
  · cases hn
  · have hbn' : bound i ≤ n := by have h1 := of_decide_eq_true hbn; rwa [length_prefixWord] at h1
    rcases (prefixWord_isPrefix_iff (p := p)).mpr hbn' with ⟨t, ht⟩
    have htake : (prefixWord p n).take (bound i) = prefixWord p (bound i) := by
      rw [← ht, List.take_append_of_le_length (length_prefixWord p (bound i)).ge,
        List.take_of_length_le (length_prefixWord p (bound i)).le]
    rw [htake] at hn; exact (Option.some.inj hn).symm

/-- Type-2 computability of coordinatewise maps `w ↦ fun k ↦ g k (w k)`. -/
lemma isType2Computable_coordMap {g : ℕ → ℕ → ℕ} (hg : Computable₂ g) :
    IsType2Computable (fun w : ℕ → ℕ ↦ Part.some fun k ↦ g k (w k)) :=
  isType2Computable_of_prefixRead Computable.succ
    (hg.comp Computable.snd ((Primrec.list_getD 0).to_comp.comp Computable.fst
      Computable.snd)).to₂ fun p k ↦ by simp

/-- Type-2 computability of interleaving two total computable Type-2 maps. -/
lemma isType2Computable_interleave {f₁ f₂ : (ℕ → ℕ) → ℕ → ℕ}
    (h₁ : IsType2Computable (fun p ↦ Part.some (f₁ p)))
    (h₂ : IsType2Computable (fun p ↦ Part.some (f₂ p))) :
    IsType2Computable (fun p ↦ Part.some (interleaveSeq (f₁ p) (f₂ p))) := by
  simpa [pairStream_eq_interleaveSeq] using h₁.pair h₂

/-- Type-2 computability of `pairSeq (F p)` via a prefix-read rule. -/
lemma isType2Computable_pairSeq_of_prefixRead {req₀ : ℕ → ℕ}
    {step : List ℕ → ℕ → ℕ → ℕ} {F : (ℕ → ℕ) → ℕ → ℕ → ℕ} (hreq : Computable req₀)
    (hstep : Computable fun p : (List ℕ × ℕ) × ℕ ↦ step p.1.1 p.1.2 p.2)
    (hF : ∀ p j m, F p j m = step (prefixWord p (req₀ (Nat.pair j m))) j m) :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (pairSeq (F p))) :=
  isType2Computable_of_prefixRead hreq (hstep.comp ((Computable.fst.pair
    (primrec_fst_unpair.to_comp.comp Computable.snd)).pair
    (primrec_snd_unpair.to_comp.comp Computable.snd))).to₂
    fun p k ↦ by rw [pairSeq_apply, hF, Nat.pair_unpair]

/-- `Nat.unpair` is computable with respect to `natRep` and `natRep.prod natRep`. -/
lemma isComputableMap_natRep_unpair :
    IsComputableMap Representation.natRep (Representation.natRep.prod Representation.natRep)
      ((Nat.unpair : ℕ → ℕ × ℕ) : ℕ →. ℕ × ℕ) := by
  let ψ : ℕ → ℕ → ℕ := fun k n ↦ bif n.bodd then k.unpair.2 else k.unpair.1
  have hψ : Computable₂ ψ := (Computable.cond (Computable.nat_bodd.comp Computable.snd)
    (Computable.snd.comp (Computable.unpair.comp Computable.fst))
    (Computable.fst.comp (Computable.unpair.comp Computable.fst))).to₂
  refine isComputableMap_iff.mpr ⟨_, isType2Computable_apply_zero hψ,
    isRealizer_lift_iff.mpr fun p n hn ↦ ?_⟩
  rw [Representation.mem_natRep_iff] at hn
  refine ⟨ψ (p 0), Part.mem_some _, Representation.mem_prod_iff.mpr ?_⟩
  rw [← fstStream_eq_evenSubseq, ← sndStream_eq_oddSubseq,
    Representation.mem_natRep_iff, Representation.mem_natRep_iff]
  simp [ψ, fstStream_apply, sndStream_apply, ← hn]

/-- Every computable `f : ℕ × ℕ → ℕ` is `(natRep.prod natRep, natRep)`-computable. -/
lemma isComputableMap_natPair_to_nat {f : ℕ × ℕ → ℕ} (hf : Computable f) :
    IsComputableMap (Representation.natRep.prod Representation.natRep) Representation.natRep
      (f : ℕ × ℕ →. ℕ) := by
  let out : List ℕ → ℕ → ℕ := fun w _ ↦ f (w.getD 0 0, w.getD 1 0)
  have hout : Computable₂ out :=
    (hf.comp ((comp_getD (0 : ℕ) Computable.fst (Computable.const 0)).pair
      (comp_getD (0 : ℕ) Computable.fst (Computable.const 1)))).to₂
  have hF := isType2Computable_of_fixed_req (Computable.const 2) hout
    (fun u v _ huv hle ↦ by
      dsimp only [out] at hle ⊢
      rw [getD_prefixWord_of_lt_le huv (by omega), getD_prefixWord_of_lt_le huv (by omega)])
    (fun _ _ ↦ rfl)
  refine isComputableMap_iff.mpr ⟨_, hF, isRealizer_lift_iff.mpr fun w p hp ↦ ?_⟩
  obtain ⟨hp1, hp2⟩ := Representation.mem_prod_iff.mp hp
  rw [Representation.mem_natRep_iff] at hp1 hp2
  simp only [← fstStream_eq_evenSubseq, ← sndStream_eq_oddSubseq, fstStream_apply,
    sndStream_apply, Nat.mul_zero, Nat.zero_add] at hp1 hp2
  refine ⟨_, Part.mem_some _, Representation.mem_natRep_iff.mpr ?_⟩
  dsimp only [out]
  rw [getD_prefixWord w (by omega) 0, getD_prefixWord w (by omega) 0, ← hp1, ← hp2]

/-! ### `REPred` helpers for computable real sequences and c.e. relations -/

/-- `n ↦ (f n < q n)` is c.e. when `f : ℕ → ℝ` and `q : ℕ → ℚ` are computable. -/
lemma rePred_nat_real_lt_rat {f : ℕ → ℝ} {q : ℕ → ℚ}
    (hf : IsComputableMap Representation.natRep cauchyRepReal (f : ℕ →. ℝ))
    (hq : Computable q) : REPred fun n : ℕ ↦ f n < (q n : ℝ) := by
  obtain ⟨μ, hμ, hbnd⟩ := isComputableMap_nat_cauchyRepReal_iff.mp hf
  have hpred : ComputablePred fun p : ℕ × ℕ ↦ μ p.1 p.2 + (1 : ℚ) / (2 : ℚ) ^ p.2 < q p.1 :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, (computable_rat_add.comp hμ (computable_rat_div.comp (Computable.const 1)
        (computable_rat_pow.comp (Computable.const 2) Computable.snd))).pair
          (hq.comp Computable.fst), fun _ ↦ Iff.rfl⟩ computablePred_rat_lt
  refine (ComputablePred.rePred_exists (p := fun n ℓ ↦
      μ n ℓ + (1 : ℚ) / (2 : ℚ) ^ ℓ < q n) hpred).of_eq fun n ↦ ⟨?_, ?_⟩
  · rintro ⟨ℓ, hlt⟩
    have h' : ((μ n ℓ + (1 : ℚ) / (2 : ℚ) ^ ℓ : ℚ) : ℝ) < (q n : ℝ) := by exact_mod_cast hlt
    push_cast at h'; rw [one_div] at h'
    have hpow : (2 : ℝ) ^ (-(ℓ : ℤ)) = ((2 : ℝ) ^ ℓ)⁻¹ := by rw [zpow_neg, zpow_natCast]
    have h1 := (abs_le.mp (hbnd n ℓ)).2; linarith
  · intro hlt
    have htend : Filter.Tendsto (fun ℓ : ℕ ↦ (2 : ℝ) * ((2 : ℝ)⁻¹) ^ ℓ) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
        (by positivity) (by norm_num)).const_mul (2 : ℝ)
    obtain ⟨ℓ, hℓ⟩ := (htend.eventually (gt_mem_nhds (sub_pos.mpr hlt))).exists
    have htwo : (2 : ℝ) ^ (-(ℓ : ℤ)) = ((2 : ℝ)⁻¹) ^ ℓ := by rw [zpow_neg, zpow_natCast, inv_pow]
    have hμ_le : (μ n ℓ : ℝ) - f n ≤ ((2 : ℝ)⁻¹) ^ ℓ := by
      rw [← htwo]; linarith [(abs_le.mp (hbnd n ℓ)).1]
    have hreal : ((μ n ℓ + (1 : ℚ) / (2 : ℚ) ^ ℓ : ℚ) : ℝ) < (q n : ℝ) := by
      push_cast; rw [one_div]; rw [inv_pow] at hℓ hμ_le; linarith
    exact ⟨ℓ, by exact_mod_cast hreal⟩

/-- Pair version of `rePred_nat_real_lt_rat`: `p ↦ (f p < q p)`. -/
lemma rePred_natProd_real_lt_rat {f : ℕ × ℕ → ℝ} {q : ℕ × ℕ → ℚ}
    (hf : IsComputableMap (Representation.natRep.prod Representation.natRep) cauchyRepReal
      (f : ℕ × ℕ →. ℝ))
    (hq : Computable q) : REPred fun p : ℕ × ℕ ↦ f p < (q p : ℝ) :=
  (PaperLib.REPred.preimage (comp_npair Computable.fst Computable.snd)
    (rePred_nat_real_lt_rat (hf.comp_total isComputableMap_natRep_unpair)
      (hq.comp Computable.unpair))).of_eq
    fun p ↦ by simp [Nat.unpair_pair]

/-- Pair version of strict lower bound `p ↦ (q p < f p)`. -/
lemma rePred_natProd_rat_lt_real {f : ℕ × ℕ → ℝ} {q : ℕ × ℕ → ℚ}
    (hf : IsComputableMap (Representation.natRep.prod Representation.natRep) cauchyRepReal
      (f : ℕ × ℕ →. ℝ))
    (hq : Computable q) : REPred fun p : ℕ × ℕ ↦ (q p : ℝ) < f p :=
  (rePred_natProd_real_lt_rat (isComputableMap_realNeg.comp_total hf)
    (computable_rat_neg.comp hq)).of_eq fun p ↦ by push_cast; exact neg_lt_neg_iff

/-- Exists a computable stage predicate `step a b s` enumerating `rel a b`. -/
lemma exists_computable_stage_of_isCERel {rel : ℕ → ℕ → Prop} (hCE : IsCERel rel) :
    ∃ step : ℕ → ℕ → ℕ → Bool,
      Computable (fun t : (ℕ × ℕ) × ℕ ↦ step t.1.1 t.1.2 t.2) ∧
      ∀ a b : ℕ, rel a b ↔ ∃ s : ℕ, step a b s = true := by
  have hre : REPred fun x : ℕ ↦ rel x.unpair.1 x.unpair.2 :=
    Partrec.comp (isCERel_iff.mp hCE) Primrec.unpair.to_comp
  obtain ⟨S, _, _, _, hcomp, hlim⟩ := TauCeti.Enumeration.rePred_iff_exists_serialized_stages.mp hre
  let step : ℕ → ℕ → ℕ → Bool := fun a b s ↦
    decide (Nat.pair a b ∈ Finset.equivBitIndices (Finset.equivBitIndices.symm (S s)))
  refine ⟨step, (Primrec.mem_equivBitIndices.decide.to_comp.comp (hcomp.comp Computable.snd)
      (Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.fst)
        (Computable.snd.comp Computable.fst))).of_eq fun _ ↦ rfl, fun a b ↦ ?_⟩
  have hset : rel a b ↔ Nat.pair a b ∈ TauCeti.Enumeration.stageLimit S := by
    simpa using (Set.ext_iff.mp hlim (Nat.pair a b)).symm
  rw [hset, TauCeti.Enumeration.mem_stageLimit]; exact exists_congr fun s ↦ by simp [step]

/-! ### Bounded quantifiers, `firstHit`, `maxRange`, `boundedMinBool`, and bitmasks -/

/-- Bounded universal conjunction over `[0, n)`. -/
def allLt (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun i acc ↦ acc && f i) n

/-- Definitional equality for `allLt`. -/
lemma allLt_def (n : ℕ) (f : ℕ → Bool) :
    allLt n f = Nat.rec true (fun i acc ↦ acc && f i) n := by rfl

/-- Characterization of `allLt n f = true`. -/
lemma allLt_eq_true_iff {n : ℕ} {f : ℕ → Bool} :
    allLt n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allLt]
  | succ n ih =>
    simp only [allLt, Bool.and_eq_true] at ih ⊢; rw [ih]
    exact ⟨fun ⟨h1, h2⟩ i hi ↦ by
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
        exacts [h1 i hlt, h2],
      fun h ↦ ⟨fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩⟩

/-- Extensional congruence for `allLt`. -/
lemma allLt_congr {n : ℕ} {f g : ℕ → Bool} (h : ∀ i < n, f i = g i) :
    allLt n f = allLt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg₂ (· && ·)
      (ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

/-- Computability of `allLt`. -/
lemma computable_allLt {α : Type*} [Primcodable α] {b : α → ℕ} {f : α → ℕ → Bool}
    (hb : Computable b) (hf : Computable₂ f) : Computable fun a ↦ allLt (b a) (f a) :=
  Computable.nat_rec hb (Computable.const true)
    (comp_and (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂

/-- Bounded existential disjunction over `[0, n)`. -/
def anyLt (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec false (fun i acc ↦ acc || f i) n

/-- Definitional equality for `anyLt`. -/
lemma anyLt_def (n : ℕ) (f : ℕ → Bool) :
    anyLt n f = Nat.rec false (fun i acc ↦ acc || f i) n := by rfl

/-- Characterization of `anyLt n f = true`. -/
lemma anyLt_eq_true_iff {n : ℕ} {f : ℕ → Bool} :
    anyLt n f = true ↔ ∃ i < n, f i = true := by
  induction n with
  | zero => simp [anyLt]
  | succ n ih =>
    simp only [anyLt, Bool.or_eq_true] at ih ⊢; rw [ih]
    exact ⟨by rintro (⟨i, hi, hfi⟩ | hn); exacts [⟨i, Nat.lt_succ_of_lt hi, hfi⟩,
        ⟨n, Nat.lt_succ_self n, hn⟩],
      fun ⟨i, hi, hfi⟩ ↦ by rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
                            exacts [Or.inl ⟨i, hlt, hfi⟩, Or.inr hfi]⟩

/-- Computability of `anyLt`. -/
lemma computable_anyLt {α : Type*} [Primcodable α] {b : α → ℕ} {f : α → ℕ → Bool}
    (hb : Computable b) (hf : Computable₂ f) : Computable fun a ↦ anyLt (b a) (f a) :=
  Computable.nat_rec hb (Computable.const false)
    (comp_or (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂

/-- Bounded universal conjunction over `range n` (prefix-first fold). -/
def allRange (n : ℕ) (p : ℕ → Bool) : Bool := Nat.rec true (fun k ih ↦ p k && ih) n

/-- Definitional equality for `allRange`. -/
lemma allRange_def (n : ℕ) (p : ℕ → Bool) :
    allRange n p = Nat.rec true (fun k ih ↦ p k && ih) n := by rfl

/-- Characterization of `allRange n p = true`. -/
lemma allRange_eq_true {n : ℕ} {p : ℕ → Bool} :
    allRange n p = true ↔ ∀ k < n, p k = true := by
  induction n with
  | zero => simp [allRange]
  | succ n ih =>
    change (p n && allRange n p) = true ↔ _; rw [Bool.and_eq_true, ih]
    exact ⟨fun ⟨hn, h⟩ k hk ↦ (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (h k) fun e ↦ e ▸ hn,
      fun h ↦ ⟨h n (Nat.lt_succ_self n), fun k hk ↦ h k (Nat.lt_succ_of_lt hk)⟩⟩

/-- Computability of `allRange`. -/
lemma computable_allRange {α : Type*} [Primcodable α] {n : α → ℕ} {p : α → ℕ → Bool}
    (hn : Computable n) (hp : Computable₂ p) : Computable fun a ↦ allRange (n a) (p a) :=
  Computable.nat_rec hn (Computable.const true)
    (Primrec.and.to_comp.comp (hp.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂

/-- Bounded existential disjunction over `range n` (prefix-first fold). -/
def anyRange (n : ℕ) (p : ℕ → Bool) : Bool := Nat.rec false (fun k ih ↦ p k || ih) n

/-- Definitional equality for `anyRange`. -/
lemma anyRange_def (n : ℕ) (p : ℕ → Bool) :
    anyRange n p = Nat.rec false (fun k ih ↦ p k || ih) n := by rfl

/-- Characterization of `anyRange n p = true`. -/
lemma anyRange_eq_true {n : ℕ} {p : ℕ → Bool} :
    anyRange n p = true ↔ ∃ k < n, p k = true := by
  induction n with
  | zero => simp [anyRange]
  | succ n ih =>
    change (p n || anyRange n p) = true ↔ _; rw [Bool.or_eq_true, ih]
    exact ⟨fun h ↦ h.elim (fun hn ↦ ⟨n, Nat.lt_succ_self n, hn⟩)
        fun ⟨k, hk, hp⟩ ↦ ⟨k, Nat.lt_succ_of_lt hk, hp⟩,
      fun ⟨k, hk, hp⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
        (fun hlt ↦ Or.inr ⟨k, hlt, hp⟩) fun e ↦ Or.inl (e ▸ hp)⟩

/-- Computability of `anyRange`. -/
lemma computable_anyRange {α : Type*} [Primcodable α] {n : α → ℕ} {p : α → ℕ → Bool}
    (hn : Computable n) (hp : Computable₂ p) : Computable fun a ↦ anyRange (n a) (p a) :=
  Computable.nat_rec hn (Computable.const false)
    (Primrec.or.to_comp.comp (hp.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂

/-- First witness `< n` satisfying `pred wk m = true`, if one exists. -/
def firstHit (pred : List ℕ × ℕ → ℕ → Bool) (wk : List ℕ × ℕ) (n : ℕ) : Option ℕ :=
  Nat.rec (none : Option ℕ)
    (fun m acc ↦ acc.casesOn (bif pred wk m then some m else none) some) n

/-- Definitional equality for `firstHit`. -/
lemma firstHit_def (pred : List ℕ × ℕ → ℕ → Bool) (wk : List ℕ × ℕ) (n : ℕ) :
    firstHit pred wk n = Nat.rec (none : Option ℕ)
      (fun m acc ↦ acc.casesOn (bif pred wk m then some m else none) some) n := by rfl

/-- Characterization of `firstHit`. -/
lemma firstHit_spec (pred : List ℕ × ℕ → ℕ → Bool) (wk : List ℕ × ℕ) (n : ℕ) :
    (firstHit pred wk n = none ↔ ∀ j < n, pred wk j = false) ∧
    (∀ m, firstHit pred wk n = some m ↔
      m < n ∧ pred wk m = true ∧ ∀ j < m, pred wk j = false) := by
  induction n with
  | zero => simp [firstHit]
  | succ n ih =>
    obtain ⟨ihN, ihS⟩ := ih
    change ((firstHit pred wk n).casesOn (bif pred wk n then some n else none) some = none ↔ _) ∧
      (∀ m, (firstHit pred wk n).casesOn (bif pred wk n then some n else none) some = some m ↔ _)
    cases h : firstHit pred wk n with
    | none =>
      have hn := ihN.mp h; cases hp : pred wk n <;> simp only [Bool.cond_false, Bool.cond_true]
      · refine ⟨⟨fun _ j hj ↦ ?_, fun _ ↦ trivial⟩,
          fun m ↦ ⟨fun hm ↦ by simp at hm, fun ⟨hm, hpm, _⟩ ↦ ?_⟩⟩
        · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
          exacts [hn j hlt, hp]
        · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
          · exact absurd ((hn m hlt).symm.trans hpm) Bool.false_ne_true
          · exact absurd (hp.symm.trans hpm) Bool.false_ne_true
      · refine ⟨⟨fun hc ↦ by simp at hc,
          fun H ↦ absurd ((H n (Nat.lt_succ_self n)).symm.trans hp) Bool.false_ne_true⟩,
          fun m ↦ ⟨by rintro ⟨rfl⟩; exact ⟨Nat.lt_succ_self n, hp, hn⟩,
            fun ⟨hm, hpm, _⟩ ↦ ?_⟩⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
        · exact absurd ((hn m hlt).symm.trans hpm) Bool.false_ne_true
        · rfl
    | some m₀ =>
      obtain ⟨hm₀, hpm₀, hmin₀⟩ := (ihS m₀).mp h
      refine ⟨⟨fun hc ↦ by simp at hc,
          fun H ↦ absurd ((H m₀ (Nat.lt_succ_of_lt hm₀)).symm.trans hpm₀) Bool.false_ne_true⟩,
        fun m ↦ ⟨by rintro ⟨rfl⟩; exact ⟨Nat.lt_succ_of_lt hm₀, hpm₀, hmin₀⟩,
          fun ⟨_, hpm, hmin⟩ ↦ ?_⟩⟩
      rcases lt_trichotomy m m₀ with hlt | rfl | hgt
      · exact absurd ((hmin₀ m hlt).symm.trans hpm) Bool.false_ne_true
      · rfl
      · exact absurd ((hmin m₀ hgt).symm.trans hpm₀) Bool.false_ne_true

/-- Computability of `firstHit`. -/
lemma computable_firstHit {pred : List ℕ × ℕ → ℕ → Bool} (hpred : Computable₂ pred)
    {b : List ℕ × ℕ → ℕ} (hb : Computable b) :
    Computable fun wk : List ℕ × ℕ ↦ firstHit pred wk (b wk) :=
  Computable.nat_rec hb (Computable.const (none : Option ℕ))
    (Computable.option_casesOn (Computable.snd.comp Computable.snd)
      (Computable.cond (hpred.comp Computable.fst (Computable.fst.comp Computable.snd))
        (Computable.option_some.comp (Computable.fst.comp Computable.snd))
        (Computable.const none))
      (Computable.option_some.comp Computable.snd).to₂).to₂

/-- Bounded maximum of `f k` over `k < n`. -/
def maxRange (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun k ih ↦ max (f k) ih) n

/-- Definitional equality for `maxRange`. -/
lemma maxRange_def (n : ℕ) (f : ℕ → ℕ) :
    maxRange n f = Nat.rec 0 (fun k ih ↦ max (f k) ih) n := by rfl

/-- Upper-bound property of `maxRange`. -/
lemma le_maxRange {k n : ℕ} (f : ℕ → ℕ) (hk : k < n) : f k ≤ maxRange n f := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
    dsimp only [maxRange]; exact (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
      (fun h ↦ (ih h).trans (le_max_right _ _)) fun h ↦ h ▸ le_max_left _ _

/-- Computability of `maxRange`. -/
lemma computable_maxRange {α : Type*} [Primcodable α] {n : α → ℕ} {f : α → ℕ → ℕ}
    (hn : Computable n) (hf : Computable₂ f) : Computable fun a ↦ maxRange (n a) (f a) :=
  Computable.nat_rec hn (Computable.const 0)
    (Primrec.nat_max.to_comp.comp (hf.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂

/-- Bounded minimum index `< b` satisfying `P a y = true`. -/
def boundedMinBool {α : Type*} (P : α → ℕ → Bool) (a : α) (b : ℕ) : ℕ :=
  Nat.boundedMinZero b fun y ↦ bif P a y then 0 else 1

/-- Definitional equality for `boundedMinBool`. -/
lemma boundedMinBool_def {α : Type*} (P : α → ℕ → Bool) (a : α) (b : ℕ) :
    boundedMinBool P a b = Nat.boundedMinZero b fun y ↦ bif P a y then 0 else 1 := by rfl

/-- Computability of `boundedMinBool`. -/
lemma computable_boundedMinBool {α : Type*} [Primcodable α] {P : α → ℕ → Bool}
    (hP : Computable₂ P) : Computable₂ (boundedMinBool P) := by
  have hlt : Computable fun q : (α × ℕ) × (ℕ × ℕ) ↦ decide (q.2.2 < q.2.1) :=
    computable_nat_lt_decide.comp
      ((Computable.snd.comp Computable.snd).pair (Computable.fst.comp Computable.snd))
  have hPa : Computable fun q : (α × ℕ) × (ℕ × ℕ) ↦ P q.1.1 q.2.1 :=
    hP.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)
  have hstep : Computable₂ fun (q : α × ℕ) (s : ℕ × ℕ) ↦
      bif decide (s.2 < s.1) then s.2 else bif P q.1 s.1 then s.1 else s.1 + 1 :=
    Computable₂.mk <| (Computable.cond hlt (Computable.snd.comp Computable.snd)
      (Computable.cond hPa (Computable.fst.comp Computable.snd)
        (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)))).of_eq fun _ ↦ rfl
  refine Computable₂.mk <|
    (Computable.nat_rec Computable.snd (Computable.const 0) hstep).of_eq fun p ↦ ?_
  dsimp only [boundedMinBool]
  induction p.2 with
  | zero => rw [Nat.boundedMinZero_zero]; rfl
  | succ n ih =>
    rw [Nat.boundedMinZero_succ]; dsimp only at ih ⊢; rw [ih]
    by_cases hlt : Nat.boundedMinZero n (fun y ↦ bif P p.1 y then 0 else 1) < n
    · simp
    · cases P p.1 n <;> simp

/-- Witness existence characterization of `boundedMinBool P a b < b`. -/
lemma boundedMinBool_lt_iff {α : Type*} {P : α → ℕ → Bool} {a : α} {b : ℕ} :
    boundedMinBool P a b < b ↔ ∃ y < b, P a y = true :=
  Nat.boundedMinZero_lt_iff.trans
    (exists_congr fun y ↦ and_congr_right fun _ ↦ by cases P a y <;> simp)

/-- Minimality specification for `boundedMinBool`. -/
lemma boundedMinBool_spec {α : Type*} {P : α → ℕ → Bool} {a : α} {b : ℕ}
    (h : boundedMinBool P a b < b) :
    P a (boundedMinBool P a b) = true ∧ ∀ z < boundedMinBool P a b, P a z = false := by
  obtain ⟨h1, h2⟩ := Nat.boundedMinZero_spec_of_lt h
  refine ⟨by cases hp : P a _ <;> simp_all [boundedMinBool], fun z hz ↦ ?_⟩
  have hz' := h2 z hz; cases hp : P a z <;> simp_all [boundedMinBool]

/-- Prefix-agreement invariance for `boundedMinBool`. -/
lemma boundedMinBool_eq_of_agree {α β : Type*} {P₁ : α → ℕ → Bool}
    {P₂ : β → ℕ → Bool} {a₁ : α} {a₂ : β} {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂)
    (hlt : boundedMinBool P₁ a₁ b₁ < b₁)
    (hagree : ∀ y ≤ boundedMinBool P₁ a₁ b₁, P₂ a₂ y = P₁ a₁ y) :
    boundedMinBool P₂ a₂ b₂ = boundedMinBool P₁ a₁ b₁ := by
  obtain ⟨ht, hmin⟩ := boundedMinBool_spec hlt
  have hlt2 := boundedMinBool_lt_iff.mpr ⟨_, lt_of_lt_of_le hlt hb, (hagree _ le_rfl).trans ht⟩
  obtain ⟨ht2, hmin2⟩ := boundedMinBool_spec hlt2
  refine le_antisymm ?_ ?_
  · by_contra hgt; have h := hmin2 _ (not_le.mp hgt); rw [hagree _ le_rfl, ht] at h; cases h
  · by_contra hgt; have h1 := not_le.mp hgt; have h := hmin _ h1
    rw [← hagree _ h1.le, ht2] at h; cases h

/-- Bounded universal conjunction implemented via `boundedMinBool`. -/
def allTrue {α : Type*} (P : α → ℕ → Bool) (a : α) (b : ℕ) : Bool :=
  decide (boundedMinBool (fun x y ↦ !P x y) a b = b)

/-- Definitional equality for `allTrue`. -/
lemma allTrue_def {α : Type*} (P : α → ℕ → Bool) (a : α) (b : ℕ) :
    allTrue P a b = decide (boundedMinBool (fun x y ↦ !P x y) a b = b) := by rfl

/-- Computability of `allTrue`. -/
lemma computable_allTrue {α : Type*} [Primcodable α] {P : α → ℕ → Bool}
    (hP : Computable₂ P) : Computable₂ (allTrue P) :=
  Computable₂.mk <| (computable_nat_eq_decide.comp
    ((computable_boundedMinBool (Primrec.not.to_comp.comp hP).to₂).comp
      Computable.fst Computable.snd |>.pair Computable.snd)).of_eq fun _ ↦ rfl

/-- Characterization of `allTrue P a b = true`. -/
lemma allTrue_eq_true_iff {α : Type*} {P : α → ℕ → Bool} {a : α} {b : ℕ} :
    allTrue P a b = true ↔ ∀ y < b, P a y = true := by
  simp only [allTrue, boundedMinBool, decide_eq_true_eq, Nat.boundedMinZero_eq_self_iff]
  exact forall₂_congr fun y _ ↦ by cases P a y <;> simp

/-- Inserts bit `x` into bitmask `mask`. -/
def insertBit (mask x : ℕ) : ℕ :=
  if x ∈ Finset.equivBitIndices mask then mask else mask + 2 ^ x

/-- Effect of `insertBit` on `Finset.equivBitIndices`. -/
lemma equivBitIndices_insertBit (mask x : ℕ) :
    Finset.equivBitIndices (insertBit mask x) = insert x (Finset.equivBitIndices mask) := by
  dsimp only [insertBit]; split_ifs with hx
  · exact (Finset.insert_eq_of_mem hx).symm
  · have hsum : (insert x (Finset.equivBitIndices mask)).sum (fun i ↦ 2 ^ i) = mask + 2 ^ x := by
      rw [Finset.sum_insert hx, ← Finset.equivBitIndices_symm_apply,
        Finset.equivBitIndices.symm_apply_apply, add_comm]
    rw [← hsum, ← Finset.equivBitIndices_symm_apply, Finset.equivBitIndices.apply_symm_apply]

/-- Bitmask encoding `(Finset.equivBitIndices rCode).image f`. -/
def imgMask (rCode : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun i ih ↦ if i ∈ Finset.equivBitIndices rCode then insertBit ih (f i) else ih)
    (rCode + 1)

/-- Strict upper bound `j < r + 1` for bits `j` set in `r`. -/
lemma mem_equivBitIndices_lt_succ {j r : ℕ} (hj : j ∈ Finset.equivBitIndices r) :
    j < r + 1 := by
  have hr : (Finset.equivBitIndices r).sum (fun i ↦ 2 ^ i) = r := by
    rw [← Finset.equivBitIndices_symm_apply, Finset.equivBitIndices.symm_apply_apply]
  exact Nat.lt_succ_of_le ((Nat.lt_pow_self (by norm_num : 1 < 2)).le.trans
    (hr ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj))

/-- Characterization of `Finset.equivBitIndices (imgMask rCode f)`. -/
lemma equivBitIndices_imgMask (rCode : ℕ) (f : ℕ → ℕ) :
    Finset.equivBitIndices (imgMask rCode f) = (Finset.equivBitIndices rCode).image f := by
  suffices ∀ n, Finset.equivBitIndices
      (Nat.rec 0 (fun i ih ↦ if i ∈ Finset.equivBitIndices rCode then insertBit ih (f i) else ih)
        n) = ((Finset.equivBitIndices rCode).filter (· < n)).image f by
    have h0 := this (rCode + 1)
    rwa [Finset.filter_true_of_mem fun _ hj ↦ mem_equivBitIndices_lt_succ hj] at h0
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    dsimp only; split_ifs with hn
    · rw [equivBitIndices_insertBit, ih]; ext y
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim (fun he ↦ ⟨n, ⟨hn, Nat.lt_succ_self n⟩, he.symm⟩)
          fun ⟨i, ⟨hi, hl⟩, he⟩ ↦ ⟨i, ⟨hi, Nat.lt_succ_of_lt hl⟩, he⟩,
        fun ⟨i, ⟨hi, hl⟩, he⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hl).elim
          (fun h ↦ Or.inr ⟨i, ⟨hi, h⟩, he⟩) fun h ↦ Or.inl (h ▸ he.symm)⟩
    · rw [ih]; congr 1; ext i; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hi, hlt⟩ ↦ ⟨hi, Nat.lt_succ_of_lt hlt⟩, fun ⟨hi, hlt⟩ ↦ ⟨hi,
        (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim id fun he ↦ False.elim (hn (he ▸ hi))⟩⟩

/-- Computability of `imgMask`. -/
lemma computable_imgMask {α : Type*} [Primcodable α] {rCode : α → ℕ} {f : α → ℕ → ℕ}
    (hr : Computable rCode) (hf : Computable₂ f) : Computable fun a ↦ imgMask (rCode a) (f a) := by
  have hins : Primrec₂ insertBit := (Primrec.ite Primrec.mem_equivBitIndices Primrec.fst
    (Primrec.nat_add.comp Primrec.fst (Primrec.nat_pow.comp (Primrec.const 2) Primrec.snd))).to₂
  have hc : Computable fun p : α × (ℕ × ℕ) ↦ decide (p.2.1 ∈ Finset.equivBitIndices (rCode p.1)) :=
    Primrec.mem_equivBitIndices.decide.to_comp.comp
      (hr.comp Computable.fst) (Computable.fst.comp Computable.snd)
  have hstep : Computable₂ fun (a : α) (p : ℕ × ℕ) ↦
      if p.1 ∈ Finset.equivBitIndices (rCode a) then insertBit p.2 (f a p.1) else p.2 :=
    computable₂_mk (computable_ite_bool hc (hins.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)) fun _ _ ↦ by simp
  exact (Computable.nat_rec (Computable.succ.comp hr) (Computable.const 0) hstep).of_eq fun _ ↦ rfl

end Papers.arxiv_1801_10280

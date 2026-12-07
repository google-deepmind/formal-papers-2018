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
public import PaperLib.Computability.KolmogorovComplexity.PrefixMachine

import PaperLib.Computability.KolmogorovComplexity.PrefixCode

/-!
# Auxiliary Effective Peeling Machinery for Lemma 4.1

This internal support module provides the primitive-recursive list deduplication, descending
insertion sort (with its top-`m` pigeonhole average bound), dovetailed symmetrization `symEvalAt`
of a finite list of plain-machine codes, and the iterative heavy-output peeling operator `peelIter`
used in `Papers.arxiv_1806_05936.PartialPeeling` to prove Lemma 4.1 (`lem:negative-partial-2`) of
`arXiv:1806.05936v2`.

## Source correspondence

- `dimension_extractors_6.tex`, Section 4, Lemma 4.1
  (L902–945), construction of the symmetrized partial family and
  the iterative subsets `A_r, B_r`.
- Adapted from `arXiv:1806.05936v2`.
-/

public section

namespace Papers.arxiv_1806_05936

open Computability Encodable Denumerable

section PeelingListHelpers

/-- Length of `wordsOfLength n` equals `2 ^ n`. -/
lemma length_wordsOfLength_peel (n : ℕ) : (wordsOfLength n).length = 2 ^ n := by
  induction n with
  | zero => simp [wordsOfLength_zero]
  | succ n ih =>
    rw [wordsOfLength_succ, List.length_append, List.length_map, List.length_map, ih]
    ring

/-- The map `s ↦ 2 ^ s` is primitive recursive. -/
lemma primrec_two_pow_peel : Primrec (fun s : ℕ ↦ 2 ^ s) := by
  refine (Primrec.nat_iterate Primrec.id (Primrec.const 1)
    (Primrec.nat_double.comp Primrec.snd).to₂).of_eq fun s ↦ ?_
  dsimp only [id_eq]
  induction s with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply', ih, Nat.pow_succ]; ring

/-- List membership `b ∈ L` is a primitive recursive relation. -/
lemma primrecRel_list_mem_peel {α : Type*} [Primcodable α] :
    PrimrecRel (fun (L : List α) (b : α) ↦ b ∈ L) := by
  classical
  exact (PrimrecRel.exists_mem_list Primrec.eq).of_eq fun _ _ ↦ by simp

/-- Deduplicate a list while preserving its element set. -/
def dedupList {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | a :: l =>
    let r := dedupList l
    if a ∈ r then r else a :: r

/-- `dedupList l` has no duplicate elements. -/
lemma dedupList_nodup {α : Type*} [DecidableEq α] (l : List α) : (dedupList l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    simp only [dedupList]
    split_ifs with h
    · exact ih
    · exact List.nodup_cons.mpr ⟨h, ih⟩

/-- Membership in `dedupList l` coincides with membership in `l`. -/
lemma mem_dedupList_iff {α : Type*} [DecidableEq α] {l : List α} :
    ∀ {x : α}, x ∈ dedupList l ↔ x ∈ l := by
  induction l with
  | nil => intro x; simp [dedupList]
  | cons a tl ih =>
    intro x
    simp only [dedupList]
    split_ifs with h
    · rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun h' ↦ h'.elim (fun hxa ↦ hxa ▸ ih.mp h) id⟩
    · simp [List.mem_cons, ih]

/-- `dedupList` is primitive recursive. -/
lemma primrec_dedupList {α : Type*} [Primcodable α] [DecidableEq α] :
    Primrec (dedupList (α := α)) := by
  have hstep : Primrec₂ (fun (_ : List α) (p : α × List α) ↦
      if p.1 ∈ p.2 then p.2 else p.1 :: p.2) :=
    (Primrec.ite
      (primrecRel_list_mem_peel.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).to₂
  refine (Primrec.list_foldr Primrec.id (Primrec.const ([] : List α)) hstep).of_eq fun l ↦ ?_
  dsimp only [id_eq]
  induction l with
  | nil => rfl
  | cons a tl ih => simp only [List.foldr_cons, ih, dedupList]

private def insertDesc {α : Type*} (score : α → ℕ) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if score y ≤ score x then x :: y :: ys else y :: insertDesc score x ys

private def sortDesc {α : Type*} (score : α → ℕ) : List α → List α
  | [] => []
  | x :: xs => insertDesc score x (sortDesc score xs)

private lemma insertDesc_perm {α : Type*} (score : α → ℕ) (x : α) (l : List α) :
    (insertDesc score x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [insertDesc]
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private lemma sortDesc_perm {α : Type*} (score : α → ℕ) (l : List α) :
    (sortDesc score l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insertDesc_perm score x _).trans (List.Perm.cons x ih)

private lemma insertDesc_sorted {α : Type*} (score : α → ℕ) (x : α) {l : List α}
    (hl : l.Pairwise (fun a b ↦ score b ≤ score a)) :
    (insertDesc score x l).Pairwise (fun a b ↦ score b ≤ score a) := by
  induction l with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    simp only [insertDesc]
    rw [List.pairwise_cons] at hl
    split_ifs with hxy
    · rw [List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, List.pairwise_cons.mpr hl⟩
      rw [List.mem_cons] at hz
      rcases hz with rfl | hys
      · exact hxy
      · exact (hl.1 z hys).trans hxy
    · rw [List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, ih hl.2⟩
      have hz' := (insertDesc_perm score x ys).mem_iff.mp hz
      rw [List.mem_cons] at hz'
      rcases hz' with rfl | hys
      · omega
      · exact hl.1 z hys

private lemma sortDesc_sorted {α : Type*} (score : α → ℕ) (l : List α) :
    (sortDesc score l).Pairwise (fun a b ↦ score b ≤ score a) := by
  induction l with
  | nil => simp [sortDesc]
  | cons x xs ih => exact insertDesc_sorted score x ih

private lemma sum_map_take_ge_avg {α : Type*} (score : α → ℕ) {l : List α}
    (hsort : l.Pairwise (fun a b ↦ score b ≤ score a)) {m : ℕ} (hm : m ≤ l.length) :
    (l.map score).sum * m ≤ ((l.take m).map score).sum * l.length := by
  have hsplit : l = l.take m ++ l.drop m := (List.take_append_drop m l).symm
  have hsum_eq : (l.map score).sum = ((l.take m).map score).sum + ((l.drop m).map score).sum := by
    conv_lhs => rw [hsplit]
    rw [List.map_append, List.sum_append]
  have hlen_take : (l.take m).length = m := List.length_take_of_le hm
  have hlen_drop : (l.drop m).length = l.length - m := List.length_drop
  have hpair : ∀ a ∈ l.take m, ∀ b ∈ l.drop m, score b ≤ score a := by
    rw [hsplit, List.pairwise_append] at hsort
    exact hsort.2.2
  have hcross : ((l.drop m).map score).sum * m ≤ ((l.take m).map score).sum * (l.length - m) := by
    have hmul1 : ∀ b ∈ l.drop m, score b * m ≤ ((l.take m).map score).sum := by
      intro b hb
      have hge : ∀ a ∈ l.take m, score b ≤ score a := fun a ha ↦ hpair a ha b hb
      have hsum_ge : ∀ T : List α, (∀ a ∈ T, score b ≤ score a) →
          T.length * score b ≤ (T.map score).sum := by
        intro T hT
        induction T with
        | nil => simp
        | cons a tl ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have h1 := hT a List.mem_cons_self
          have h2 := ih (fun x hx ↦ hT x (List.mem_cons_of_mem a hx))
          rw [Nat.add_mul, one_mul]; omega
      have hge_take := hsum_ge (l.take m) hge
      rw [hlen_take, mul_comm] at hge_take
      exact hge_take
    have hsum_drop : ∀ L : List α, (∀ b ∈ L, score b * m ≤ ((l.take m).map score).sum) →
        (L.map score).sum * m ≤ ((l.take m).map score).sum * L.length := by
      intro L hL
      induction L with
      | nil => simp
      | cons b tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.mul_add,
          mul_one]
        have h1 := hL b List.mem_cons_self
        have h2 := ih (fun x hx ↦ hL x (List.mem_cons_of_mem b hx))
        omega
    simpa [hlen_drop] using hsum_drop (l.drop m) hmul1
  rw [hsum_eq, Nat.add_mul]
  have hmul_split : ((l.take m).map score).sum * l.length =
      ((l.take m).map score).sum * m + ((l.take m).map score).sum * (l.length - m) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hm]
  omega

private lemma primrec_insertDesc {γ α : Type*} [Primcodable γ] [Primcodable α]
    {score : γ → α → ℕ} (hscore : Primrec₂ score) :
    Primrec (fun p : (γ × α) × List α ↦ insertDesc (score p.1.1) p.1.2 p.2) := by
  let step : (γ × α) → (α × (List α × List α)) → (List α × List α) := fun ga p ↦
    if score ga.1 p.1 ≤ score ga.1 ga.2 then (ga.2 :: p.1 :: p.2.2, p.1 :: p.2.2)
    else (p.1 :: p.2.1, p.1 :: p.2.2)
  have hstep : Primrec₂ step := by
    have hs1 : Primrec (fun q : (γ × α) × (α × (List α × List α)) ↦ score q.1.1 q.2.1) :=
      hscore.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
    have hs2 : Primrec (fun q : (γ × α) × (α × (List α × List α)) ↦ score q.1.1 q.1.2) :=
      hscore.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
    have hys : Primrec (fun q : (γ × α) × (α × (List α × List α)) ↦ q.2.1 :: q.2.2.2) :=
      Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    exact (Primrec.ite (Primrec.nat_le.comp hs1 hs2)
      ((Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) hys).pair hys)
      ((Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair hys)).to₂
  have hfold : Primrec (fun p : (γ × α) × List α ↦
      (p.2.foldr (fun y s ↦ step p.1 (y, s)) ([p.1.2], [])).1) :=
    Primrec.fst.comp (Primrec.list_foldr Primrec.snd
      ((Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) (Primrec.const [])).pair
        (Primrec.const []))
      (hstep.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)
  refine hfold.of_eq fun ⟨⟨g, x⟩, l⟩ ↦ ?_
  have hspec : ∀ l : List α,
      l.foldr (fun y s ↦ step (g, x) (y, s)) ([x], []) = (insertDesc (score g) x l, l) := by
    intro l
    induction l with
    | nil => rfl
    | cons y ys ih => simp only [List.foldr_cons, ih, step, insertDesc]; split_ifs <;> rfl
  rw [hspec l]

private lemma primrec_sortDesc {γ α : Type*} [Primcodable γ] [Primcodable α]
    {score : γ → α → ℕ} (hscore : Primrec₂ score) {L : γ → List α} (hL : Primrec L) :
    Primrec (fun g ↦ sortDesc (score g) (L g)) := by
  have hins : Primrec₂ (fun g (p : α × List α) ↦ insertDesc (score g) p.1 p.2) :=
    ((primrec_insertDesc hscore).comp
      ((Primrec.fst.pair (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.snd.comp Primrec.snd))).to₂
  refine (Primrec.list_foldr hL (Primrec.const ([] : List α)) hins).of_eq fun g ↦ ?_
  induction L g with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons, ih, sortDesc]

private lemma primrec_option_filterMap_pairs {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β → Option β} (hf : Primrec₂ f) :
    Primrec (fun p : α × List β ↦ p.2.filterMap fun x ↦ (f p.1 x).map fun y ↦ (x, y)) := by
  have hcons : Primrec₂ (fun (q : (α × List β) × (β × List (β × β))) (y : β) ↦
      (q.2.1, y) :: q.2.2) :=
    (Primrec.list_cons.comp
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to₂
  have hev : Primrec (fun q : (α × List β) × (β × List (β × β)) ↦ f q.1.1 q.2.1) :=
    hf.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have hstep : Primrec₂ (fun (p : α × List β) (xa : β × List (β × β)) ↦
      match f p.1 xa.1 with | none => xa.2 | some y => (xa.1, y) :: xa.2) :=
    (Primrec.option_casesOn hev (Primrec.snd.comp Primrec.snd) hcons).to₂.of_eq fun p xa ↦ by
      cases f p.1 xa.1 <;> rfl
  refine (Primrec.list_foldr Primrec.snd (Primrec.const []) hstep).of_eq fun ⟨a, L⟩ ↦ ?_
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, ih, List.filterMap_cons]
    cases f a x <;> rfl

end PeelingListHelpers

section SymmetrizeAndPeel

/-- Bounded-step evaluation of the `i`-th plain-machine code in `cs` on `(x, [])`. -/
def evalCodeAt (cs : List Nat.Partrec.Code) (i : ℕ) (x : List Bool) (t : ℕ) :
    Option (List Bool) :=
  match cs[i]? with
  | none => none
  | some c => evalPlainStep c x [] t

/-- Unfolding equation for `evalCodeAt`. -/
lemma evalCodeAt_def (cs : List Nat.Partrec.Code) (i : ℕ) (x : List Bool) (t : ℕ) :
    evalCodeAt cs i x t =
      match cs[i]? with
      | none => none
      | some c => evalPlainStep c x [] t := by rfl

private lemma primrec_evalCodeAt (cs : List Nat.Partrec.Code) :
    Primrec (fun p : (ℕ × List Bool) × ℕ ↦ evalCodeAt cs p.1.1 p.1.2 p.2) := by
  have hget : Primrec (fun p : (ℕ × List Bool) × ℕ ↦ cs[p.1.1]?) :=
    (Primrec.list_getElem?₁ cs).comp (Primrec.fst.comp Primrec.fst)
  have hstep : Primrec₂ (fun (p : (ℕ × List Bool) × ℕ) (c : Nat.Partrec.Code) ↦
      evalPlainStep c p.1.2 [] p.2) :=
    (primrec_evalPlainStep.comp
      (((Primrec.snd.pair
          ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.const []))).pair
        (Primrec.snd.comp Primrec.fst)))).to₂
  refine (Primrec.option_bind hget hstep).of_eq fun ⟨⟨i, x⟩, t⟩ ↦ ?_
  dsimp only [evalCodeAt]; cases cs[i]? <;> rfl

private def symListStep (cs : List Nat.Partrec.Code) (x : List Bool) (s : ℕ)
    (acc : List (ℕ × List Bool)) : List (ℕ × List Bool) :=
  let i := s.unpair.1
  let t := s.unpair.2
  match evalCodeAt cs i x t with
  | none => acc
  | some y => if i ∈ acc.map Prod.fst then acc else acc ++ [(i, y)]

/-- Dovetailed list of `(index, output)` pairs discovered up to step `S` for input `x`. -/
def symList (cs : List Nat.Partrec.Code) (x : List Bool) (S : ℕ) :
    List (ℕ × List Bool) :=
  Nat.rec [] (symListStep cs x) S

private lemma primrec_symList (cs : List Nat.Partrec.Code) : Primrec₂ (symList cs) := by
  have hi : Primrec (fun a : (List Bool × ℕ) × (ℕ × List (ℕ × List Bool)) ↦ a.2.1.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd))
  have ht : Primrec (fun a : (List Bool × ℕ) × (ℕ × List (ℕ × List Bool)) ↦ a.2.1.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd))
  have hx : Primrec (fun a : (List Bool × ℕ) × (ℕ × List (ℕ × List Bool)) ↦ a.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hacc : Primrec (fun a : (List Bool × ℕ) × (ℕ × List (ℕ × List Bool)) ↦ a.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hev := (primrec_evalCodeAt cs).comp ((hi.pair hx).pair ht)
  have hfsts := Primrec.list_map hacc (Primrec.fst.comp Primrec.snd).to₂
  have hbranch : Primrec₂ (fun (a : (List Bool × ℕ) × (ℕ × List (ℕ × List Bool))) (y : List Bool) ↦
      if a.2.1.unpair.1 ∈ a.2.2.map Prod.fst then a.2.2
      else a.2.2 ++ [(a.2.1.unpair.1, y)]) :=
    (Primrec.ite
      (primrecRel_list_mem_peel.comp (hfsts.comp Primrec.fst) (hi.comp Primrec.fst))
      (hacc.comp Primrec.fst)
      (Primrec.list_append.comp (hacc.comp Primrec.fst)
        (Primrec.list_cons.comp ((hi.comp Primrec.fst).pair Primrec.snd)
          (Primrec.const [])))).to₂
  have hstep : Primrec (fun a : (List Bool × ℕ) × (ℕ × List (ℕ × List Bool)) ↦
      symListStep cs a.1.1 a.2.1 a.2.2) :=
    (Primrec.option_casesOn hev hacc hbranch).of_eq fun a ↦ by
      dsimp only [symListStep]; cases evalCodeAt cs a.2.1.unpair.1 a.1.1 a.2.1.unpair.2 <;> rfl
  exact (Primrec.nat_rec' Primrec.snd (Primrec.const []) hstep.to₂).to₂.of_eq fun _ _ ↦ rfl

private lemma symList_mono (cs : List Nat.Partrec.Code) (x : List Bool) {S₁ S₂ : ℕ}
    (h : S₁ ≤ S₂) : symList cs x S₁ <+: symList cs x S₂ := by
  induction h with
  | refl => exact List.prefix_rfl
  | @step S _ ih =>
    refine ih.trans ?_
    change symList cs x S <+: symListStep cs x S (symList cs x S)
    dsimp only [symListStep]
    cases evalCodeAt cs S.unpair.1 x S.unpair.2 with
    | none => exact List.prefix_rfl
    | some y => split_ifs <;> [exact List.prefix_rfl; exact List.prefix_append _ _]

/-- `symList` records each machine index at most once and only sound evaluations. -/
lemma symList_sound_and_nodup (cs : List Nat.Partrec.Code) (x : List Bool) (S : ℕ) :
    ((symList cs x S).map Prod.fst).Nodup ∧
      ∀ p ∈ symList cs x S, ∃ t, evalCodeAt cs p.1 x t = some p.2 := by
  induction S with
  | zero => simp [symList]
  | succ S ih =>
    change ((symListStep cs x S (symList cs x S)).map Prod.fst).Nodup ∧
      ∀ p ∈ symListStep cs x S (symList cs x S), ∃ t, evalCodeAt cs p.1 x t = some p.2
    dsimp only [symListStep]
    cases hev : evalCodeAt cs S.unpair.1 x S.unpair.2 with
    | none => exact ih
    | some y =>
      split_ifs with hmem
      · exact ih
      · refine ⟨?_, ?_⟩
        · rw [List.map_append, List.map_singleton]
          exact List.nodup_append.mpr ⟨ih.1, List.nodup_singleton _, fun a ha b hb hab ↦ by
            rw [List.mem_singleton] at hb; subst hb; subst hab; exact hmem ha⟩
        · intro p hp
          rw [List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact ih.2 p hp
          · exact ⟨S.unpair.2, hev⟩

/-- Any bounded evaluation `evalCodeAt cs i x t = some y` appears in `symList` by step
`Nat.pair i t + 1`. -/
lemma symList_mem_of_eval (cs : List Nat.Partrec.Code) (x y : List Bool) {i t : ℕ}
    (hev : evalCodeAt cs i x t = some y) :
    ∃ p ∈ symList cs x (Nat.pair i t + 1), p.1 = i := by
  change ∃ p ∈ symListStep cs x (Nat.pair i t) (symList cs x (Nat.pair i t)), p.1 = i
  dsimp only [symListStep]
  rw [Nat.unpair_pair, hev]
  split_ifs with hmem
  · obtain ⟨p, hp, hpi⟩ := List.mem_map.mp hmem
    exact ⟨p, hp, hpi⟩
  · exact ⟨(i, y), by simp, rfl⟩

/-- The `r`-th symmetrized output on input `x` by dovetailing step `S`. -/
def symEvalAt (cs : List Nat.Partrec.Code) (r : ℕ) (x : List Bool) (S : ℕ) :
    Option (List Bool) :=
  ((symList cs x S)[r]?).map Prod.snd

/-- Unfolding equation for `symEvalAt`. -/
lemma symEvalAt_def (cs : List Nat.Partrec.Code) (r : ℕ) (x : List Bool) (S : ℕ) :
    symEvalAt cs r x S = ((symList cs x S)[r]?).map Prod.snd := by rfl

private lemma primrec_symEvalAt (cs : List Nat.Partrec.Code) :
    Primrec (fun p : (ℕ × List Bool) × ℕ ↦ symEvalAt cs p.1.1 p.1.2 p.2) :=
  (Primrec.option_map
    (Primrec.list_getElem?.comp
      ((primrec_symList cs).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.fst.comp Primrec.fst))
    (Primrec.snd.comp Primrec.snd).to₂).of_eq fun _ ↦ rfl

/-- `symEvalAt` is monotone in the dovetailing step bound `S`. -/
lemma symEvalAt_mono (cs : List Nat.Partrec.Code) (r : ℕ) (x y : List Bool)
    {S₁ S₂ : ℕ} (hS : S₁ ≤ S₂) (h : symEvalAt cs r x S₁ = some y) :
    symEvalAt cs r x S₂ = some y := by
  simp only [symEvalAt, Option.map_eq_some_iff] at h ⊢
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨hr, _⟩ := List.getElem?_eq_some_iff.mp hp
  obtain ⟨tail, htail⟩ := symList_mono cs x hS
  exact ⟨p, by rw [← htail, List.getElem?_append_left hr, hp], rfl⟩

/-- The `r`-th symmetrized output is unique across step bounds. -/
lemma symEvalAt_unique (cs : List Nat.Partrec.Code) (r : ℕ) (x y₁ y₂ : List Bool)
    {S₁ S₂ : ℕ} (h₁ : symEvalAt cs r x S₁ = some y₁) (h₂ : symEvalAt cs r x S₂ = some y₂) :
    y₁ = y₂ :=
  Option.some.inj
    ((symEvalAt_mono cs r x y₁ (le_max_left S₁ S₂) h₁).symm.trans
      (symEvalAt_mono cs r x y₂ (le_max_right S₁ S₂) h₂))

/-- Domain monotonicity of the symmetrized family: convergence at index `r₂` implies convergence at
every `r₁ ≤ r₂`. -/
lemma symEvalAt_downward (cs : List Nat.Partrec.Code) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    {x y : List Bool} {S : ℕ} (h : symEvalAt cs r₂ x S = some y) :
    ∃ z, symEvalAt cs r₁ x S = some z := by
  simp only [symEvalAt, Option.map_eq_some_iff] at h ⊢
  obtain ⟨p, hp, _⟩ := h
  have h1 : r₁ < (symList cs x S).length :=
    lt_of_le_of_lt hr (List.getElem?_eq_some_iff.mp hp).1
  exact ⟨(symList cs x S)[r₁].2, (symList cs x S)[r₁], List.getElem?_eq_getElem h1, rfl⟩

/-- Input-output pairs `(x, y)` for `x ∈ A` halting at symmetrized index `r` by step `S`. -/
def peelPairs (cs : List Nat.Partrec.Code) (r : ℕ) (A : List (List Bool)) (S : ℕ) :
    List (List Bool × List Bool) :=
  A.filterMap fun x ↦ (symEvalAt cs r x S).map fun y ↦ (x, y)

private lemma primrec_peelPairs (cs : List Nat.Partrec.Code) :
    Primrec (fun p : (ℕ × List (List Bool)) × ℕ ↦ peelPairs cs p.1.1 p.1.2 p.2) := by
  have hf : Primrec₂ (fun (rS : ℕ × ℕ) (x : List Bool) ↦ symEvalAt cs rS.1 x rS.2) :=
    ((primrec_symEvalAt cs).comp
      (((Primrec.fst.comp Primrec.fst).pair Primrec.snd).pair
        (Primrec.snd.comp Primrec.fst))).to₂
  have hbase := primrec_option_filterMap_pairs hf
  exact (hbase.comp
    (((Primrec.fst.comp Primrec.fst).pair Primrec.snd).pair
      (Primrec.snd.comp Primrec.fst))).of_eq fun _ ↦ rfl

/-- Membership characterization for `peelPairs`. -/
lemma peelPairs_mem_iff (cs : List Nat.Partrec.Code) (r : ℕ) (A : List (List Bool))
    (S : ℕ) (x y : List Bool) :
    (x, y) ∈ peelPairs cs r A S ↔ x ∈ A ∧ symEvalAt cs r x S = some y := by
  simp only [peelPairs, List.mem_filterMap, Option.map_eq_some_iff]
  exact ⟨fun ⟨_, hx', _, hy', hxy⟩ ↦ by cases hxy; exact ⟨hx', hy'⟩,
    fun ⟨hx, hy⟩ ↦ ⟨x, hx, y, hy, rfl⟩⟩

private lemma peelPairs_nodup_fst (cs : List Nat.Partrec.Code) (r : ℕ) {A : List (List Bool)}
    (hA : A.Nodup) (S : ℕ) : ((peelPairs cs r A S).map Prod.fst).Nodup := by
  induction A with
  | nil => simp [peelPairs]
  | cons x xs ih =>
    rw [List.nodup_cons] at hA
    simp only [peelPairs, List.filterMap_cons]
    cases hev : symEvalAt cs r x S with
    | none => simpa [peelPairs] using ih hA.2
    | some y =>
      simp only [Option.map_some, List.map_cons, List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, ih hA.2⟩
      obtain ⟨p, hp, hpx⟩ := List.mem_map.mp hmem
      exact hA.1 (hpx ▸ ((peelPairs_mem_iff cs r xs S p.1 p.2).mp hp).1)

/-- Given halting input-output pairs `P`, extract the top `2^m` heaviest outputs `B` of length `n`
and their preimage `A'`. -/
def peelExtract (nm : ℕ × ℕ) (P : List (List Bool × List Bool)) :
    List (List Bool) × List (List Bool) :=
  let score : List Bool → ℕ := fun y ↦ (P.filter fun xy ↦ decide (xy.2 = y)).length
  let B := (sortDesc score (wordsOfLength nm.1)).take (2 ^ nm.2)
  let A' := (P.filter fun xy ↦ decide (xy.2 ∈ B)).map Prod.fst
  (A', B)

private lemma primrec_peelExtract : Primrec₂ peelExtract := by
  have hscore : Primrec₂ (fun (nmP : (ℕ × ℕ) × List (List Bool × List Bool)) (y : List Bool) ↦
      (nmP.2.filter fun xy ↦ decide (xy.2 = y)).length) := by
    have hR : PrimrecRel (fun (xy : List Bool × List Bool) (y : List Bool) ↦ xy.2 = y) :=
      Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
    exact (Primrec.list_length.comp
      (hR.listFilter.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂
  have hB : Primrec (fun nmP : (ℕ × ℕ) × List (List Bool × List Bool) ↦
      (sortDesc (fun y ↦ (nmP.2.filter fun xy ↦ decide (xy.2 = y)).length)
        (wordsOfLength nmP.1.1)).take (2 ^ nmP.1.2)) :=
    Primrec.list_take.comp
      (primrec_two_pow_peel.comp (Primrec.snd.comp Primrec.fst))
      (primrec_sortDesc hscore (primrec_wordsOfLength.comp (Primrec.fst.comp Primrec.fst)))
  have hRmem : PrimrecRel (fun (xy : List Bool × List Bool) (B : List (List Bool)) ↦ xy.2 ∈ B) :=
    primrecRel_list_mem_peel.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  have hA' := Primrec.list_map (hRmem.listFilter.comp Primrec.snd hB)
    (Primrec.fst.comp Primrec.snd).to₂
  exact (hA'.pair hB).to₂.of_eq fun _ _ ↦ rfl

/-- Search for the first dovetailing step `S` at which at least half of `A` halts under index
`r`. -/
def peelFind (cs : List Nat.Partrec.Code) (r : ℕ) (A : List (List Bool)) :
    Part (List (List Bool × List Bool)) :=
  Nat.rfindOpt fun S ↦
    let P := peelPairs cs r A S
    if A.length ≤ 2 * P.length then some P else none

/-- Unfolding equation for `peelFind`. -/
lemma peelFind_def (cs : List Nat.Partrec.Code) (r : ℕ) (A : List (List Bool)) :
    peelFind cs r A = Nat.rfindOpt fun S ↦
      let P := peelPairs cs r A S
      if A.length ≤ 2 * P.length then some P else none := by rfl

/-- One peeling step: wait for half of `A` to halt, then keep the preimage of the top `2^m`
outputs. -/
def peelNext (cs : List Nat.Partrec.Code) (n m r : ℕ) (A : List (List Bool)) :
    Part (List (List Bool) × List (List Bool)) :=
  (peelFind cs r A).map (peelExtract (n, m))

/-- Unfolding equation for `peelNext`. -/
lemma peelNext_def (cs : List Nat.Partrec.Code) (n m r : ℕ) (A : List (List Bool)) :
    peelNext cs n m r A = (peelFind cs r A).map (peelExtract (n, m)) := by rfl

private lemma partrec_peelFind (cs : List Nat.Partrec.Code) (r : ℕ) :
    Partrec (peelFind cs r) := by
  have hP : Primrec (fun p : List (List Bool) × ℕ ↦ peelPairs cs r p.1 p.2) :=
    (primrec_peelPairs cs).comp (((Primrec.const r).pair Primrec.fst).pair Primrec.snd)
  have hlenA : Primrec (fun p : List (List Bool) × ℕ ↦ p.1.length) :=
    Primrec.list_length.comp Primrec.fst
  have h2P : Primrec (fun p : List (List Bool) × ℕ ↦
      2 * (peelPairs cs r p.1 p.2).length) :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.list_length.comp hP)
  have hopt : Primrec₂ (fun (A : List (List Bool)) (S : ℕ) ↦
      let P := peelPairs cs r A S
      if A.length ≤ 2 * P.length then some P else none) :=
    (Primrec.ite (Primrec.nat_le.comp hlenA h2P)
      (Primrec.option_some.comp hP) (Primrec.const none)).to₂
  exact Partrec.rfindOpt hopt.to_comp

/-- One iteration step advancing `(A, B_acc)` to `(A', B_acc ++ B')`. -/
def peelIterStep (cs : List Nat.Partrec.Code) (r : ℕ)
    (nm : ℕ × ℕ) (AB : List (List Bool) × List (List Bool)) :
    Part (List (List Bool) × List (List Bool)) :=
  (peelNext cs nm.1 nm.2 r AB.1).map fun AB' ↦ (AB'.1, AB.2 ++ AB'.2)

/-- Unfolding equation for `peelIterStep`. -/
lemma peelIterStep_def (cs : List Nat.Partrec.Code) (r : ℕ)
    (nm : ℕ × ℕ) (AB : List (List Bool) × List (List Bool)) :
    peelIterStep cs r nm AB =
      (peelNext cs nm.1 nm.2 r AB.1).map fun AB' ↦ (AB'.1, AB.2 ++ AB'.2) := by rfl

private lemma partrec_peelIterStep (cs : List Nat.Partrec.Code) (r : ℕ) :
    Partrec₂ (peelIterStep cs r) := by
  have hprojA : Primrec (fun p : (ℕ × ℕ) × (List (List Bool) × List (List Bool)) ↦ p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hfind : Partrec (fun p : (ℕ × ℕ) × (List (List Bool) × List (List Bool)) ↦
      peelFind cs r p.2.1) :=
    Partrec.comp (partrec_peelFind cs r) hprojA.to_comp
  have hcomb : Primrec (fun q : ((ℕ × ℕ) × (List (List Bool) × List (List Bool))) ×
      List (List Bool × List Bool) ↦
      let AB' := peelExtract q.1.1 q.2
      (AB'.1, q.1.2.2 ++ AB'.2)) := by
    have hext : Primrec (fun q : ((ℕ × ℕ) × (List (List Bool) × List (List Bool))) ×
        List (List Bool × List Bool) ↦ peelExtract q.1.1 q.2) :=
      primrec_peelExtract.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
    exact (Primrec.fst.comp hext).pair
      (Primrec.list_append.comp
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp hext))
  refine (Partrec.map hfind hcomb.to_comp.to₂).of_eq fun ⟨⟨n, m⟩, ⟨A, B⟩⟩ ↦ ?_
  dsimp only [peelIterStep, peelNext]
  simp only [Part.map_map, Function.comp_def]

/-- `r`-step iterative heavy-output peeling starting from `dedupList (L n)`. -/
def peelIter (cs : List Nat.Partrec.Code) (L : ℕ → List (List Bool))
    (n m : ℕ) : ℕ → Part (List (List Bool) × List (List Bool))
  | 0 => Part.some (dedupList (L n), [])
  | r + 1 => (peelIter cs L n m r).bind (peelIterStep cs r (n, m))

/-- Base equation for `peelIter` at `0`. -/
@[simp] lemma peelIter_zero (cs : List Nat.Partrec.Code) (L : ℕ → List (List Bool)) (n m : ℕ) :
    peelIter cs L n m 0 = Part.some (dedupList (L n), []) := by rfl

/-- Step equation for `peelIter` at `r + 1`. -/
@[simp] lemma peelIter_succ (cs : List Nat.Partrec.Code) (L : ℕ → List (List Bool)) (n m r : ℕ) :
    peelIter cs L n m (r + 1) = (peelIter cs L n m r).bind (peelIterStep cs r (n, m)) := by rfl

/-- For each fixed step count `r`, `peelIter` is partial computable in `(n, m)`. -/
lemma partrec_peelIter (cs : List Nat.Partrec.Code) {L : ℕ → List (List Bool)}
    (hL : Computable L) (r : ℕ) :
    Partrec (fun nm : ℕ × ℕ ↦ peelIter cs L nm.1 nm.2 r) := by
  induction r with
  | zero =>
    exact ((primrec_dedupList.to_comp.comp (hL.comp Computable.fst)).pair
      (Computable.const ([] : List (List Bool)))).partrec
  | succ r ih =>
    exact Partrec.bind ih (partrec_peelIterStep cs r)

/-- Combinatorial invariant for a single peeling step `peelNext`. -/
lemma peelNext_spec (cs : List Nat.Partrec.Code) {n m r : ℕ} (hm : m ≤ n)
    {A A' B : List (List Bool)} (hA_nodup : A.Nodup)
    (hlen : ∀ x ∈ A, ∀ y, (∃ S, symEvalAt cs r x S = some y) → y.length = n)
    (hmem : (A', B) ∈ peelNext cs n m r A) :
    A'.Nodup ∧ (∀ x ∈ A', x ∈ A) ∧ B.length ≤ 2 ^ m ∧
      (∀ x ∈ A', ∃ y ∈ B, ∃ S, symEvalAt cs r x S = some y) ∧
      A.length * 2 ^ m ≤ A'.length * 2 ^ (n + 1) := by
  simp only [peelNext, peelFind, Part.mem_map_iff] at hmem
  obtain ⟨P, hP_mem, hAB⟩ := hmem
  obtain ⟨S, hS⟩ := Nat.rfindOpt_spec hP_mem
  split_ifs at hS with hlenP
  · have hP_eq : peelPairs cs r A S = P := Option.some.inj hS
    subst hP_eq
    dsimp only [peelExtract] at hAB
    cases hAB
    set P0 := peelPairs cs r A S
    set score : List Bool → ℕ := fun y ↦ (P0.filter fun xy ↦ decide (xy.2 = y)).length
    set W : List (List Bool) := sortDesc score (wordsOfLength n)
    set B' : List (List Bool) := W.take (2 ^ m)
    set A'' : List (List Bool) := (P0.filter fun xy ↦ decide (xy.2 ∈ B')).map Prod.fst
    have hP_nodup : (P0.map Prod.fst).Nodup := peelPairs_nodup_fst cs r hA_nodup S
    have hA''_nodup : A''.Nodup := hP_nodup.sublist (List.filter_sublist.map Prod.fst)
    have hA''_sub : ∀ x ∈ A'', x ∈ A := fun x hx ↦ by
      obtain ⟨xy, hxy, rfl⟩ := List.mem_map.mp hx
      exact ((peelPairs_mem_iff cs r A S xy.1 xy.2).mp (List.mem_filter.mp hxy).1).1
    have hA''_img : ∀ x ∈ A'', ∃ y ∈ B', ∃ S', symEvalAt cs r x S' = some y := fun x hx ↦ by
      obtain ⟨xy, hxy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hxyP, hxyB⟩ := List.mem_filter.mp hxy
      exact ⟨xy.2, decide_eq_true_eq.mp hxyB, S,
        ((peelPairs_mem_iff cs r A S xy.1 xy.2).mp hxyP).2⟩
    have hW_perm : W.Perm (wordsOfLength n) := sortDesc_perm score (wordsOfLength n)
    have hW_nodup : W.Nodup := hW_perm.nodup_iff.mpr (nodup_wordsOfLength n)
    have hW_len : W.length = 2 ^ n := hW_perm.length_eq.trans (length_wordsOfLength_peel n)
    have h2m_le : 2 ^ m ≤ W.length := by
      rw [hW_len]; exact Nat.pow_le_pow_right (by decide) hm
    have hsum_eq : ∀ (L : List (List Bool)), L.Nodup →
        (L.map score).sum = (P0.filter fun xy ↦ decide (xy.2 ∈ L)).length := by
      intro L hLn
      induction L with
      | nil => simp
      | cons y ys ih =>
        rw [List.nodup_cons] at hLn
        simp only [List.map_cons, List.sum_cons, ih hLn.2]
        have hpart : ∀ Q : List (List Bool × List Bool),
            (Q.filter fun xy ↦ decide (xy.2 = y)).length +
              (Q.filter fun xy ↦ decide (xy.2 ∈ ys)).length =
            (Q.filter fun xy ↦ decide (xy.2 ∈ y :: ys)).length := by
          intro Q
          induction Q with
          | nil => simp
          | cons xy tl ihQ =>
            by_cases h1 : xy.2 = y
            · have h2 : xy.2 ∉ ys := h1 ▸ hLn.1
              have h3 : xy.2 ∈ y :: ys := h1 ▸ List.mem_cons_self
              simp only [List.filter_cons, decide_eq_true h1, decide_eq_false h2,
                decide_eq_true h3, ↓reduceIte, Bool.false_eq_true, List.length_cons]
              omega
            · by_cases h2 : xy.2 ∈ ys
              · have h3 : xy.2 ∈ y :: ys := List.mem_cons_of_mem y h2
                simp only [List.filter_cons, decide_eq_false h1, decide_eq_true h2,
                  decide_eq_true h3, ↓reduceIte, Bool.false_eq_true, List.length_cons]
                omega
              · have h3 : xy.2 ∉ y :: ys := by simp [h1, h2]
                simp only [List.filter_cons, decide_eq_false h1, decide_eq_false h2,
                  decide_eq_false h3, Bool.false_eq_true, ↓reduceIte]
                exact ihQ
        exact hpart P0
    have hsum_all : (W.map score).sum = P0.length := by
      rw [hsum_eq W hW_nodup]
      refine congrArg List.length (List.filter_eq_self.mpr fun xy hxy ↦ ?_)
      rw [decide_eq_true_eq, hW_perm.mem_iff, mem_wordsOfLength]
      obtain ⟨hxA, hev⟩ := (peelPairs_mem_iff cs r A S xy.1 xy.2).mp hxy
      exact hlen xy.1 hxA xy.2 ⟨S, hev⟩
    have hsum_B : (B'.map score).sum = A''.length := by
      rw [hsum_eq B' (hW_nodup.sublist (List.take_sublist _ _))]; simp [A'']
    have havg := sum_map_take_ge_avg score (sortDesc_sorted score (wordsOfLength n)) h2m_le
    rw [hsum_all, hsum_B, hW_len] at havg
    have hcard_ineq : A.length * 2 ^ m ≤ A''.length * 2 ^ (n + 1) := by
      have h1 := Nat.mul_le_mul_right (2 ^ m) hlenP
      have h2 : 2 * P0.length * 2 ^ m = 2 * (P0.length * 2 ^ m) := by ring
      have h3 := Nat.mul_le_mul_left 2 havg
      have h4 : 2 * (A''.length * 2 ^ n) = A''.length * 2 ^ (n + 1) := by rw [pow_succ]; ring
      omega
    exact ⟨hA''_nodup, hA''_sub, List.length_take_le _ _, hA''_img, hcard_ineq⟩
  · cases hS

end SymmetrizeAndPeel

end Papers.arxiv_1806_05936

end

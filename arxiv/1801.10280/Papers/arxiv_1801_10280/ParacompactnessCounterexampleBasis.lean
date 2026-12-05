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

public import Papers.arxiv_1801_10280.CompTools
public import Papers.arxiv_1801_10280.LocallyFinite
public import Papers.arxiv_1801_10280.RelContSpace

import PaperLib.Computability.Primrec.NormalForm
import TauCeti.Computability.Enumeration.Serialization
import TauCeti.Computability.RE
import TauCeti.Topology.Instances.CantorSpace

/-!
# Cantor-Space Halting Basis for the Axiom-1 Lemma 6 Counterexample

This module constructs the computable clopen basis `Ax1Counterexample.cxBasis` on Cantor space
`ℕ → Bool` and proves its computability, disjointness, and halting-set detection lemmas used in
`Papers.arxiv_1801_10280.ParacompactnessCounterexample` to refute the literal Axiom-1-only
statement of Lemma 6 (`short5crev2.tex` L1140–1164).
-/

public section

open scoped Topology
open Weihrauch Computability

namespace Papers.arxiv_1801_10280.Ax1Counterexample

/-! ### Prefix words and finitely supported binary sequences on Cantor space -/

/-- Extends a finite `List Bool` with `false` to an infinite point of `ℕ → Bool`. -/
def finSupSeq (d : List Bool) : ℕ → Bool := fun k ↦ d.getD k false

/-- Definitional equality for `finSupSeq`. -/
lemma finSupSeq_apply (d : List Bool) (k : ℕ) : finSupSeq d k = d.getD k false := by rfl

private def mkWord (n : ℕ) (f : ℕ → Bool) : List Bool := (List.range n).map f

/-- Point `xWord m` coding the `0`-branch marker at coordinate `m`. -/
def xWord (m : ℕ) : List Bool := mkWord (m + 1) fun k ↦ decide (k = m)

/-- Cylinder prefix `zPrefix m` of length `m + 2`. -/
def zPrefix (m : ℕ) : List Bool := mkWord (m + 2) fun k ↦ decide (k = m)

/-- Branch cylinder prefix `branchPrefix m i` coding index `(m, i)`. -/
def branchPrefix (m i : ℕ) : List Bool :=
  mkWord (m + i + 3) fun k ↦ decide (k = m ∨ k = m + 1 ∨ k = m + 2 + i)

private def haltTailPrefix (m i s : ℕ) : List Bool :=
  mkWord (m + 3 + Nat.pair i s) fun k ↦ decide (k = m ∨ k = m + 2 + Nat.pair i s)

/-- Definitional equality for `xWord`. -/
lemma xWord_def (m : ℕ) : xWord m = (List.range (m + 1)).map fun k ↦ decide (k = m) := by rfl

/-- Definitional equality for `zPrefix`. -/
lemma zPrefix_def (m : ℕ) : zPrefix m = (List.range (m + 2)).map fun k ↦ decide (k = m) := by rfl

/-- Definitional equality for `branchPrefix`. -/
lemma branchPrefix_def (m i : ℕ) :
    branchPrefix m i =
      (List.range (m + i + 3)).map fun k ↦ decide (k = m ∨ k = m + 1 ∨ k = m + 2 + i) := by rfl

private lemma mem_cyl_mkWord {n : ℕ} {f : ℕ → Bool} {x : ℕ → Bool} :
    x ∈ PiNat.wordCylinder (mkWord n f) ↔ ∀ k < n, x k = f k := by
  rw [PiNat.mem_wordCylinder_iff]; simp only [mkWord, List.length_map, List.length_range]
  exact forall_congr' fun k ↦
    ⟨fun h hk ↦ by simpa [List.getElem_map, List.getElem_range] using h hk,
     fun h hk ↦ by simpa [List.getElem_map, List.getElem_range] using h hk⟩

private lemma finSupSeq_mkWord_mem_self {n : ℕ} {f : ℕ → Bool} :
    finSupSeq (mkWord n f) ∈ PiNat.wordCylinder (mkWord n f) :=
  mem_cyl_mkWord.mpr fun k hk ↦ by simp [finSupSeq, mkWord, List.getD_eq_getElem?_getD, hk]

/-- Every `finSupSeq (branchPrefix m i)` lies in `PiNat.wordCylinder (branchPrefix m i)`. -/
lemma finSupSeq_branchPrefix_mem_self (m i : ℕ) :
    finSupSeq (branchPrefix m i) ∈ PiNat.wordCylinder (branchPrefix m i) :=
  finSupSeq_mkWord_mem_self

private lemma finSupSeq_mkWord_eq {n : ℕ} {f : ℕ → Bool} (k : ℕ) :
    finSupSeq (mkWord n f) k = if k < n then f k else false := by
  dsimp only [finSupSeq, mkWord]; rw [List.getD_eq_getElem?_getD]; split_ifs with h
  · rw [List.getElem?_eq_getElem (by simp [h]), List.getElem_map, List.getElem_range]; rfl
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-- `finSupSeq (xWord m)` belongs to `PiNat.wordCylinder (zPrefix m)`. -/
lemma xPt_mem_zCyl (m : ℕ) : finSupSeq (xWord m) ∈ PiNat.wordCylinder (zPrefix m) := by
  dsimp only [zPrefix]; rw [mem_cyl_mkWord]; intro k hk
  simp only [xWord, finSupSeq_mkWord_eq]; split_ifs <;> [simp; simp [show k ≠ m by omega]]

private lemma branchPrefix_mem_branchPrefix_iff {m I m' i' : ℕ} :
    finSupSeq (branchPrefix m I) ∈ PiNat.wordCylinder (branchPrefix m' i') → m' = m ∧ i' = I := by
  intro hm; dsimp only [branchPrefix] at hm
  have a1 := mem_cyl_mkWord.mp hm m' (by omega)
  have a2 := mem_cyl_mkWord.mp hm (m' + 1) (by omega)
  have a3 := mem_cyl_mkWord.mp hm (m' + 2 + i') (by omega)
  simp only [finSupSeq_mkWord_eq] at a1 a2 a3
  split_ifs at a1 a2 a3
  all_goals simp at a1 a2 a3
  omega

private lemma xWord_not_mem_br {m m' i' : ℕ} :
    finSupSeq (xWord m) ∉ PiNat.wordCylinder (branchPrefix m' i') := fun hm ↦ by
  dsimp only [branchPrefix] at hm
  have h0 := mem_cyl_mkWord.mp hm m' (by omega)
  have h1 := mem_cyl_mkWord.mp hm (m' + 1) (by omega)
  simp only [xWord, finSupSeq_mkWord_eq] at h0 h1
  split_ifs at h0 h1
  all_goals simp at h0 h1
  omega

private lemma halt_not_mem_br {m I s m' i' : ℕ} :
    finSupSeq (haltTailPrefix m I s) ∉ PiNat.wordCylinder (branchPrefix m' i') := fun hm ↦ by
  dsimp only [branchPrefix] at hm
  have h0 := mem_cyl_mkWord.mp hm m' (by omega)
  have h1 := mem_cyl_mkWord.mp hm (m' + 1) (by omega)
  simp only [haltTailPrefix, finSupSeq_mkWord_eq] at h0 h1
  split_ifs at h0 h1
  all_goals simp at h0 h1
  omega

private lemma br_not_mem_ht {m I m' i' s' : ℕ} :
    finSupSeq (branchPrefix m I) ∉ PiNat.wordCylinder (haltTailPrefix m' i' s') := fun hm ↦ by
  dsimp only [haltTailPrefix] at hm
  have a1 := mem_cyl_mkWord.mp hm m' (by omega)
  have a2 := mem_cyl_mkWord.mp hm (m' + 1) (by omega)
  simp only [branchPrefix, finSupSeq_mkWord_eq] at a1 a2
  have hne2 : ¬(m' + 1 = m' ∨ m' + 1 = m' + 2 + Nat.pair i' s') := by omega
  simp only [decide_eq_false hne2] at a2
  have hm_lt : m < m' := by
    split_ifs at a1 a2
    all_goals simp at a1 a2
    all_goals omega
  have a0 := mem_cyl_mkWord.mp hm m (by omega)
  simp only [branchPrefix, finSupSeq_mkWord_eq] at a0
  split_ifs at a0
  all_goals simp at a0
  all_goals omega

private lemma xWord_not_mem_ht {m m' i' s' : ℕ} :
    finSupSeq (xWord m) ∉ PiNat.wordCylinder (haltTailPrefix m' i' s') := fun hm ↦ by
  dsimp only [haltTailPrefix] at hm
  have h0 := mem_cyl_mkWord.mp hm m' (by omega)
  have h1 := mem_cyl_mkWord.mp hm (m' + 2 + Nat.pair i' s') (by omega)
  simp only [xWord, finSupSeq_mkWord_eq] at h0 h1
  split_ifs at h0 h1
  all_goals simp at h0 h1
  omega

private lemma xWord_mem_zCyl_iff {m m' : ℕ} :
    finSupSeq (xWord m) ∈ PiNat.wordCylinder (zPrefix m') ↔ m' = m := by
  dsimp only [zPrefix]; rw [mem_cyl_mkWord]; constructor
  · intro hm; have a1 := hm m' (by omega)
    simp only [xWord, finSupSeq_mkWord_eq] at a1
    split_ifs at a1
    simp_all
  · rintro rfl; exact mem_cyl_mkWord.mp (xPt_mem_zCyl m')

private lemma halt_mem_zCyl_iff {m I s m' : ℕ} :
    finSupSeq (haltTailPrefix m I s) ∈ PiNat.wordCylinder (zPrefix m') ↔ m' = m := by
  dsimp only [zPrefix]; rw [mem_cyl_mkWord]; constructor
  · intro hm; have a1 := hm m' (by omega)
    simp only [haltTailPrefix, finSupSeq_mkWord_eq] at a1
    have hdisj : m' = m ∨ m' = m + 2 + Nat.pair I s := by
      split_ifs at a1
      simp at a1
      omega
    rcases hdisj with rfl | rfl
    · rfl
    · have a2 := hm m (by omega)
      simp only [haltTailPrefix, finSupSeq_mkWord_eq] at a2
      split_ifs at a2
      all_goals simp at a2
      all_goals omega
  · rintro rfl; intro k hk; simp only [haltTailPrefix, finSupSeq_mkWord_eq]
    have hp := Nat.left_le_pair I s
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : k < m' + 3 + Nat.pair I s) h,
      decide_eq_decide]
    exact ⟨fun h ↦ h.elim id fun h' ↦ absurd h' (by omega), Or.inl⟩

/-- Disjointness of `branchPrefix m i` and `zPrefix m'` cylinders. -/
lemma brCyl_disjoint_zCyl {m i m' : ℕ} :
    Disjoint (PiNat.wordCylinder (branchPrefix m i)) (PiNat.wordCylinder (zPrefix m')) := by
  rw [Set.disjoint_left]; intro y hyb hyz
  dsimp only [branchPrefix] at hyb; dsimp only [zPrefix] at hyz
  rw [mem_cyl_mkWord] at hyb hyz
  by_cases hm : m' = m
  · subst hm; have h1 := hyb (m' + 1) (by omega); have h2 := hyz (m' + 1) (by omega); simp_all
  · rcases lt_or_gt_of_ne hm with hlt | hgt
    · have ha := hyb m' (by omega); have hb := hyz m' (by omega)
      have hdisj : m' = m ∨ m' = m + 1 ∨ m' = m + 2 + i :=
        of_decide_eq_true (ha.symm.trans (hb.trans (decide_eq_true rfl)))
      omega
    · have ha := hyb m (by omega); have hb := hyz m (by omega)
      have hdisj : m = m' :=
        of_decide_eq_true (hb.symm.trans (ha.trans (decide_eq_true (Or.inl rfl))))
      omega

/-- Disjointness of distinct `branchPrefix m k'` and `branchPrefix m k` cylinders. -/
lemma brCyl_disjoint_of_ne {m k k' : ℕ} (hne : k' ≠ k) :
    Disjoint (PiNat.wordCylinder (branchPrefix m k')) (PiNat.wordCylinder (branchPrefix m k)) := by
  rw [Set.disjoint_left]; intro y h1 h2
  dsimp only [branchPrefix] at h1 h2; rw [mem_cyl_mkWord] at h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have a1 := h1 (m + 2 + k') (by omega); have a2 := h2 (m + 2 + k') (by omega)
    have hdisj : m + 2 + k' = m ∨ m + 2 + k' = m + 1 ∨ m + 2 + k' = m + 2 + k :=
      of_decide_eq_true (a2.symm.trans (a1.trans (decide_eq_true (Or.inr (Or.inr rfl)))))
    omega
  · have a1 := h1 (m + 2 + k) (by omega); have a2 := h2 (m + 2 + k) (by omega)
    have hdisj : m + 2 + k = m ∨ m + 2 + k = m + 1 ∨ m + 2 + k = m + 2 + k' :=
      of_decide_eq_true (a1.symm.trans (a2.trans (decide_eq_true (Or.inr (Or.inr rfl)))))
    omega

/-- Decidable check whether a finite word `w` has some `branchPrefix m i` as a prefix. -/
def isBrWord (w : List Bool) : Bool :=
  anyRange w.length fun m ↦ anyRange w.length fun i ↦
    decide (w.take (m + i + 3) = branchPrefix m i)

/-- Definitional equality for `isBrWord`. -/
lemma isBrWord_def (w : List Bool) :
    isBrWord w = anyRange w.length fun m ↦ anyRange w.length fun i ↦
      decide (w.take (m + i + 3) = branchPrefix m i) := by rfl

/-- The empty word is not a branch prefix word. -/
lemma isBrWord_nil : isBrWord [] = false := by simp [isBrWord, anyRange_def]

private lemma length_branchPrefix (m i : ℕ) : (branchPrefix m i).length = m + i + 3 := by
  simp [branchPrefix, mkWord]

private lemma isBrWord_iff {w : List Bool} :
    isBrWord w = true ↔ ∃ m i : ℕ, branchPrefix m i <+: w := by
  dsimp only [isBrWord]; rw [anyRange_eq_true]; constructor
  · rintro ⟨m, _, hm⟩; rw [anyRange_eq_true] at hm; obtain ⟨i, _, hi⟩ := hm
    refine ⟨m, i, List.prefix_iff_eq_take.mpr ?_⟩
    rw [length_branchPrefix]; exact (of_decide_eq_true hi).symm
  · rintro ⟨m, i, hpref⟩
    have hlen : m + i + 3 ≤ w.length := by simpa [length_branchPrefix] using hpref.length_le
    refine ⟨m, by omega, anyRange_eq_true.mpr ⟨i, by omega, decide_eq_true ?_⟩⟩
    rw [← length_branchPrefix m i]; exact (List.prefix_iff_eq_take.mp hpref).symm

/-- `zPrefix m` is never a branch prefix word. -/
lemma isBrWord_zPrefix (m : ℕ) : isBrWord (zPrefix m) = false := by
  rw [Bool.eq_false_iff]; intro h; obtain ⟨m', i', hpref⟩ := isBrWord_iff.mp h
  have hlen : m' + i' + 3 ≤ m + 2 := by
    simpa [branchPrefix, zPrefix, mkWord] using hpref.length_le
  have htake := List.prefix_iff_eq_take.mp hpref
  have h0 := congrArg (·[m']?) htake
  have h1 := congrArg (·[m' + 1]?) htake
  rw [List.getElem?_take_of_lt (by rw [length_branchPrefix]; omega),
    List.getElem?_eq_getElem (by rw [length_branchPrefix]; omega),
    List.getElem?_eq_getElem (by simp [zPrefix, mkWord]; omega)] at h0
  rw [List.getElem?_take_of_lt (by rw [length_branchPrefix]; omega),
    List.getElem?_eq_getElem (by rw [length_branchPrefix]; omega),
    List.getElem?_eq_getElem (by simp [zPrefix, mkWord]; omega)] at h1
  simp only [branchPrefix, zPrefix, mkWord, List.getElem_map, List.getElem_range,
    Option.some.injEq] at h0 h1
  have hm0 : m' = m := of_decide_eq_true (by simpa using h0.symm)
  have hm1 : m' + 1 = m := of_decide_eq_true (by simpa using h1.symm)
  omega

/-- Computability of `branchPrefix`. -/
lemma computable_branchPrefix : Computable₂ branchPrefix :=
  computable₂_mk (Computable.list_map
    (Primrec.list_range.to_comp.comp (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp Computable.fst Computable.snd) (Computable.const 3)))
    (computable₂_mk (Primrec.or.to_comp.comp
      (Primrec.eq.decide.to_comp.comp Computable.snd (Computable.fst.comp Computable.fst))
      (Primrec.or.to_comp.comp (Primrec.eq.decide.to_comp.comp Computable.snd
          (Computable.succ.comp (Computable.fst.comp Computable.fst)))
        (Primrec.eq.decide.to_comp.comp Computable.snd (Primrec.nat_add.to_comp.comp
          (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.fst) (Computable.const 2))
          (Computable.snd.comp Computable.fst))))) fun _ _ ↦ rfl)) fun _ _ ↦ rfl

/-- Computability of `zPrefix`. -/
lemma computable_zPrefix : Computable zPrefix :=
  Computable.list_map
    (Primrec.list_range.to_comp.comp
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2)))
    (computable₂_mk (Primrec.eq.decide.to_comp.comp Computable.snd Computable.fst) fun _ _ ↦ rfl)

/-- Computability of `xWord`. -/
lemma computable_xWord : Computable xWord :=
  Computable.list_map
    (Primrec.list_range.to_comp.comp (Computable.succ.comp Computable.id))
    (computable₂_mk (Primrec.eq.decide.to_comp.comp Computable.snd Computable.fst) fun _ _ ↦ rfl)

private lemma computable_isBrWord : Computable isBrWord :=
  computable_anyRange Computable.list_length (computable_anyRange
    (Computable.list_length.comp Computable.fst) (computable₂_mk (Primrec.eq.decide.to_comp.comp
      (Primrec.list_take.to_comp.comp (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
        (Computable.const 3)) (Computable.fst.comp Computable.fst))
      (computable_branchPrefix.comp (Computable.snd.comp Computable.fst) Computable.snd))
      fun _ _ ↦ rfl)).to₂

/-! ### Encoded counterexample clopen basis `cxBasis` -/

private def cxNeg (c : ℕ) : Bool := decide (epField 0 c = 1)

/-- Tag field `epField 1 c` of an encoded counterexample basic open set `c`. -/
def cxTag (c : ℕ) : ℕ := epField 1 c

/-- Definitional equality for `cxTag`. -/
lemma cxTag_def (c : ℕ) : cxTag c = epField 1 c := by rfl

private def cxM (c : ℕ) : ℕ := epField 2 c
private def cxI (c : ℕ) : ℕ := epField 3 c
private def cxS (c : ℕ) : ℕ := epField 4 c
private def cxW (c : ℕ) : List Bool := binaryWordEquiv (epField 5 c)

/-- Packs the six fields `(neg, tag, m, i, s, w)` of a counterexample code into `ℕ`. -/
def cxPack6 (neg tag m i s w : ℕ) : ℕ := Encodable.encode [neg, tag, m, i, s, w]

/-- Definitional equality for `cxPack6`. -/
lemma cxPack6_def (neg tag m i s w : ℕ) :
    cxPack6 neg tag m i s w = Encodable.encode [neg, tag, m, i, s, w] := by rfl

/-- Code for the complement of basic set `c`. -/
def cxCompl (c : ℕ) : ℕ :=
  cxPack6 (if epField 0 c = 1 then 0 else 1) (epField 1 c) (epField 2 c)
    (epField 3 c) (epField 4 c) (epField 5 c)

/-- Definitional equality for `cxCompl`. -/
lemma cxCompl_def (c : ℕ) :
    cxCompl c = cxPack6 (if epField 0 c = 1 then 0 else 1) (epField 1 c) (epField 2 c)
      (epField 3 c) (epField 4 c) (epField 5 c) := by rfl

/-- Standard cylinder code for a non-branch finite binary word `w`. -/
def cxStd (w : List Bool) : ℕ := cxPack6 0 0 0 0 0 (binaryWordEquiv.symm w)

/-- Definitional equality for `cxStd`. -/
lemma cxStd_def (w : List Bool) :
    cxStd w = cxPack6 0 0 0 0 0 (binaryWordEquiv.symm w) := by rfl

/-- Code for the pair cylinder `zPrefix m ∪ branchPrefix m i`. -/
def cxPairP (m i : ℕ) : ℕ := cxPack6 0 1 m i 0 0

/-- Definitional equality for `cxPairP`. -/
lemma cxPairP_def (m i : ℕ) : cxPairP m i = cxPack6 0 1 m i 0 0 := by rfl

private def cxGZero (m i : ℕ) (u : List Bool) : ℕ := cxPack6 0 2 m i 0 (binaryWordEquiv.symm u)
private def cxGOne (m i s : ℕ) (u : List Bool) : ℕ := cxPack6 0 3 m i s (binaryWordEquiv.symm u)

/-- Computability of `cxPack6`. -/
lemma computable_cxPack6 {α : Type*} [Primcodable α] {neg tag m i s w : α → ℕ}
    (hn : Computable neg) (ht : Computable tag) (hm : Computable m)
    (hi : Computable i) (hs : Computable s) (hw : Computable w) :
    Computable fun a ↦ cxPack6 (neg a) (tag a) (m a) (i a) (s a) (w a) :=
  Primrec.encode.to_comp.comp (Primrec.list_cons.to_comp.comp hn
    (Primrec.list_cons.to_comp.comp ht (Primrec.list_cons.to_comp.comp hm
      (Primrec.list_cons.to_comp.comp hi (Primrec.list_cons.to_comp.comp hs
        (Primrec.list_cons.to_comp.comp hw (Computable.const [])))))))

private def cxPosSet (a : ℕ → ℕ) (c : ℕ) : Set (ℕ → Bool) :=
  if cxTag c = 0 then if isBrWord (cxW c) = true then ∅ else PiNat.wordCylinder (cxW c)
  else if cxTag c = 1 then
    PiNat.wordCylinder (zPrefix (cxM c)) ∪ PiNat.wordCylinder (branchPrefix (cxM c) (cxI c))
  else if cxTag c = 2 then PiNat.wordCylinder (branchPrefix (cxM c) (cxI c) ++ cxW c) ∪
      ⋃ s : ℕ, if a s = cxM c then PiNat.wordCylinder (haltTailPrefix (cxM c) (cxI c) s) else ∅
  else if cxTag c = 3 then
    if a (cxS c) = cxM c then PiNat.wordCylinder (branchPrefix (cxM c) (cxI c) ++ cxW c) else ∅
  else ∅

/-- Clopen subset of Cantor space `ℕ → Bool` assigned to code `c` under enumeration `a`. -/
def cxSet (a : ℕ → ℕ) (c : ℕ) : Set (ℕ → Bool) :=
  if cxNeg c = true then (cxPosSet a c)ᶜ else cxPosSet a c

/-- Complement equation for `cxSet` under `cxCompl`. -/
lemma cxSet_compl (a : ℕ → ℕ) (c : ℕ) : cxSet a (cxCompl c) = (cxSet a c)ᶜ := by
  have h1 : cxNeg (cxCompl c) = !(cxNeg c) := by
    dsimp only [cxNeg, cxCompl, cxPack6]; simp only [epField_apply, decList_encode]; simp
  have hp : cxPosSet a (cxCompl c) = cxPosSet a c := by
    dsimp only [cxPosSet, cxTag, cxM, cxI, cxS, cxW, cxCompl, cxPack6]
    simp only [epField_apply, decList_encode]; simp
  dsimp only [cxSet]; rw [hp, h1]; cases cxNeg c <;> simp

/-- Every set `cxSet a c` is clopen when `a` is injective. -/
lemma cxSet_isClopen {a : ℕ → ℕ} (ha_inj : Function.Injective a) (c : ℕ) :
    IsClopen (cxSet a c) := by
  have hpos : IsClopen (cxPosSet a c) := by
    dsimp only [cxPosSet]; split_ifs with h0 hbr h1 h2 h3 h4
    · exact isClopen_empty
    · exact PiNat.isClopen_wordCylinder _
    · exact (PiNat.isClopen_wordCylinder _).union (PiNat.isClopen_wordCylinder _)
    · refine (PiNat.isClopen_wordCylinder _).union ?_
      by_cases hex : ∃ s₀, a s₀ = cxM c
      · obtain ⟨s₀, hs₀⟩ := hex
        have heq : (⋃ s : ℕ, if a s = cxM c then
            PiNat.wordCylinder (haltTailPrefix (cxM c) (cxI c) s) else ∅) =
            PiNat.wordCylinder (haltTailPrefix (cxM c) (cxI c) s₀) := by
          ext x; simp only [Set.mem_iUnion]; constructor
          · rintro ⟨s, hs⟩; split_ifs at hs with heq
            · exact (ha_inj (heq.trans hs₀.symm)) ▸ hs
            · exact False.elim hs
          · exact fun hx ↦ ⟨s₀, by simp [hs₀, hx]⟩
        rw [heq]; exact PiNat.isClopen_wordCylinder _
      · have heq : (⋃ s : ℕ, if a s = cxM c then
            PiNat.wordCylinder (haltTailPrefix (cxM c) (cxI c) s) else ∅) = ∅ := by
          ext x; simp [show ∀ s, a s ≠ cxM c from fun s h ↦ hex ⟨s, h⟩]
        rw [heq]; exact isClopen_empty
    · exact PiNat.isClopen_wordCylinder _
    · exact isClopen_empty
    · exact isClopen_empty
  dsimp only [cxSet]; split_ifs <;> [exact hpos.compl; exact hpos]

/-- Evaluation of `cxSet a` on a non-branch standard cylinder code `cxStd w`. -/
lemma cxSet_std {a : ℕ → ℕ} {w : List Bool} (hbr : isBrWord w = false) :
    cxSet a (cxStd w) = PiNat.wordCylinder w := by
  dsimp only [cxSet, cxPosSet, cxNeg, cxTag, cxW, cxStd, cxPack6]
  simp only [epField_apply, decList_encode]; simp [hbr]

/-- Evaluation of `cxSet a` on a pair code `cxPairP m i`. -/
lemma cxSet_pairP (a : ℕ → ℕ) (m i : ℕ) :
    cxSet a (cxPairP m i) =
      PiNat.wordCylinder (zPrefix m) ∪ PiNat.wordCylinder (branchPrefix m i) := by
  dsimp only [cxSet, cxPosSet, cxNeg, cxTag, cxM, cxI, cxPairP, cxPack6]
  simp only [epField_apply, decList_encode]; simp

private lemma cxSet_gZero (a : ℕ → ℕ) (m i : ℕ) (u : List Bool) :
    cxSet a (cxGZero m i u) =
      PiNat.wordCylinder (branchPrefix m i ++ u) ∪
        ⋃ s : ℕ, if a s = m then PiNat.wordCylinder (haltTailPrefix m i s) else ∅ := by
  dsimp only [cxSet, cxPosSet, cxNeg, cxTag, cxM, cxI, cxW, cxGZero, cxPack6]
  simp only [epField_apply, decList_encode]; simp

private lemma cxSet_gOne_eq (a : ℕ → ℕ) {m i s : ℕ} (u : List Bool) (hs : a s = m) :
    cxSet a (cxGOne m i s u) = PiNat.wordCylinder (branchPrefix m i ++ u) := by
  dsimp only [cxSet, cxPosSet, cxNeg, cxTag, cxM, cxI, cxS, cxW, cxGOne, cxPack6]
  simp only [epField_apply, decList_encode]; simp [hs]

/-- Clopen basis numbering on Cantor space `ℕ → Bool` encoding the range `A` of injective `a`. -/
def cxBasis {A : Set ℕ} {a : ℕ → ℕ} (ha_inj : Function.Injective a)
    (ha_range : Set.range a = A) : BasisNumbering (ℕ → Bool) where
  toFun := cxSet a
  isOpen_apply c := (cxSet_isClopen ha_inj c).isOpen
  isTopologicalBasis_range := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (by rintro _ ⟨c, rfl⟩; exact (cxSet_isClopen ha_inj c).isOpen) fun x U hxU hU ↦ ?_
    obtain ⟨_, ⟨x₀, N, rfl⟩, hx₀, hsub⟩ :=
      (PiNat.isTopologicalBasis_cylinders fun _ : ℕ ↦ Bool).exists_subset_of_mem_open hxU hU
    rw [← PiNat.mem_cylinder_iff_eq.mp hx₀] at hsub; let w := prefixWord x N
    have hcyl : PiNat.wordCylinder w = PiNat.cylinder x N := by
      ext y; rw [PiNat.mem_wordCylinder_iff, PiNat.mem_cylinder_iff]; simp [w, eq_comm]
    have hxw : x ∈ PiNat.wordCylinder w := hcyl ▸ PiNat.self_mem_cylinder x N
    have hwU : PiNat.wordCylinder w ⊆ U := hcyl ▸ hsub
    by_cases hbr : isBrWord w = true
    · obtain ⟨m, i, hpref⟩ := isBrWord_iff.mp hbr
      let u := w.drop (branchPrefix m i).length
      have hw_eq : w = branchPrefix m i ++ u := (List.prefix_iff_eq_append.mp hpref).symm
      by_cases hm : m ∈ A
      · rw [← ha_range] at hm; obtain ⟨s, hs⟩ := hm
        exact ⟨cxSet a (cxGOne m i s u), ⟨cxGOne m i s u, rfl⟩,
          by rw [cxSet_gOne_eq a u hs, ← hw_eq]; exact hxw,
          by rw [cxSet_gOne_eq a u hs, ← hw_eq]; exact hwU⟩
      · have hnone : ∀ s, a s ≠ m := fun s h ↦ hm (ha_range ▸ ⟨s, h⟩)
        have hset : cxSet a (cxGZero m i u) = PiNat.wordCylinder w := by
          rw [cxSet_gZero, ← hw_eq]
          have heq : (⋃ s : ℕ, if a s = m then PiNat.wordCylinder (haltTailPrefix m i s)
              else ∅) = ∅ := by ext y; simp [hnone]
          rw [heq, Set.union_empty]
        exact ⟨cxSet a (cxGZero m i u), ⟨cxGZero m i u, rfl⟩, hset ▸ hxw, hset ▸ hwU⟩
    · exact ⟨cxSet a (cxStd w), ⟨cxStd w, rfl⟩,
        (cxSet_std (Bool.eq_false_iff.mpr hbr)).symm ▸ hxw,
        (cxSet_std (Bool.eq_false_iff.mpr hbr)).symm ▸ hwU⟩

/-- Application lemma for `cxBasis`. -/
@[simp] lemma cxBasis_apply {A : Set ℕ} {a : ℕ → ℕ} (ha_inj : Function.Injective a)
    (ha_range : Set.range a = A) (c : ℕ) : (cxBasis ha_inj ha_range) c = cxSet a c := by rfl

/-! ### Decidable finite-support membership and halting-set detection -/

private def decCylList (d u : List Bool) : Bool :=
  allRange u.length fun k ↦ decide (d.getD k false = u.getD k false)

private lemma decCylList_iff (d u : List Bool) :
    decCylList d u = true ↔ finSupSeq d ∈ PiNat.wordCylinder u := by
  dsimp only [decCylList, finSupSeq]; rw [allRange_eq_true, PiNat.mem_wordCylinder_iff]
  exact forall_congr' fun k ↦ ⟨fun h hk ↦ by
      have h' := of_decide_eq_true (h hk)
      rwa [List.getD_eq_getElem?_getD (l := u), List.getElem?_eq_getElem hk,
        Option.getD_some] at h',
    fun h hk ↦ decide_eq_true (by
      rw [List.getD_eq_getElem?_getD (l := u), List.getElem?_eq_getElem hk, Option.getD_some]
      exact h hk)⟩

private def decPosList (a : ℕ → ℕ) (d : List Bool) (c : ℕ) : Bool :=
  if cxTag c = 0 then !(isBrWord (cxW c)) && decCylList d (cxW c)
  else if cxTag c = 1 then
    decCylList d (zPrefix (cxM c)) || decCylList d (branchPrefix (cxM c) (cxI c))
  else if cxTag c = 2 then decCylList d (branchPrefix (cxM c) (cxI c) ++ cxW c) ||
    anyRange d.length fun s ↦
      decide (a s = cxM c) && decCylList d (haltTailPrefix (cxM c) (cxI c) s)
  else if cxTag c = 3 then decide (a (cxS c) = cxM c) &&
    decCylList d (branchPrefix (cxM c) (cxI c) ++ cxW c)
  else false

/-- Decidable check for `finSupSeq d ∈ cxSet a c`. -/
def decMemList (a : ℕ → ℕ) (d : List Bool) (c : ℕ) : Bool :=
  if cxNeg c = true then !(decPosList a d c) else decPosList a d c

/-- Correctness of `decMemList`. -/
lemma decMemList_iff (a : ℕ → ℕ) (d : List Bool) (c : ℕ) :
    decMemList a d c = true ↔ finSupSeq d ∈ cxSet a c := by
  have hpos : decPosList a d c = true ↔ finSupSeq d ∈ cxPosSet a c := by
    dsimp only [decPosList, cxPosSet]; by_cases h0 : cxTag c = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
      by_cases hbr : isBrWord (cxW c) = true <;> simp [hbr, decCylList_iff]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
      by_cases h1 : cxTag c = 1
      · simp [h1, Bool.or_eq_true, decCylList_iff]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
        by_cases h2 : cxTag c = 2
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), Bool.or_eq_true, decCylList_iff,
            Set.mem_union]
          refine or_congr Iff.rfl ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
          · obtain ⟨s, _, hs⟩ := anyRange_eq_true.mp hs
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
            exact Set.mem_iUnion.mpr ⟨s, by simp [hs.1, (decCylList_iff _ _).mp hs.2]⟩
          · obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hs; split_ifs at hs with heq
            · dsimp only [haltTailPrefix] at hs
              have hpt := mem_cyl_mkWord.mp hs (cxM c + 2 + Nat.pair (cxI c) s) (by omega)
              have hd_lt : cxM c + 2 + Nat.pair (cxI c) s < d.length := by
                by_contra hge
                have hf : finSupSeq d (cxM c + 2 + Nat.pair (cxI c) s) = false := by
                  simp [finSupSeq, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none (not_lt.mp hge)]
                exact Bool.false_ne_true (hf.symm.trans (by simpa using hpt))
              exact anyRange_eq_true.mpr ⟨s, lt_of_le_of_lt (Nat.right_le_pair (cxI c) s)
                (by omega), by
                  rw [Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨heq, (decCylList_iff _ _).mpr hs⟩⟩
            · exact False.elim hs
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
          by_cases h3 : cxTag c = 3
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h3 h),
              ite_eq_left_iff.mpr (fun h ↦ absurd h3 h)]
            by_cases ha : a (cxS c) = cxM c <;> simp [ha, decCylList_iff]
          · simp [h3]
  dsimp only [decMemList, cxSet]; split_ifs
  · rw [Bool.not_eq_true', Bool.eq_false_iff, Set.mem_compl_iff]; exact not_congr hpos
  · exact hpos

/-- Computability of `decMemList a` for computable `a`. -/
lemma computable_decMemList {a : ℕ → ℕ} (ha : Computable a) :
    Computable₂ (decMemList a) := by
  have hgetF : Computable₂ fun (l : List Bool) (k : ℕ) ↦ l.getD k false :=
    (Primrec.list_getD false).to_comp
  have hdecCyl : Computable₂ decCylList := computable_allRange
    (Computable.list_length.comp Computable.snd) (computable₂_mk (Primrec.eq.decide.to_comp.comp
      (hgetF.comp (Computable.fst.comp Computable.fst) Computable.snd)
      (hgetF.comp (Computable.snd.comp Computable.fst) Computable.snd)) fun _ _ ↦ rfl)
  have hmk : ∀ {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ → Bool},
      Computable n → Computable₂ f → Computable fun a ↦ mkWord (n a) (f a) :=
    fun hn hf ↦ Computable.list_map (Primrec.list_range.to_comp.comp hn) hf
  have hmkZ : Computable zPrefix := computable_zPrefix
  have hmkH : Computable fun mis : (ℕ × ℕ) × ℕ ↦ haltTailPrefix mis.1.1 mis.1.2 mis.2 := by
    have hp : Computable fun mis : (ℕ × ℕ) × ℕ ↦ Nat.pair mis.1.2 mis.2 :=
      Primrec₂.natPair.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd
    exact (hmk (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
      (Computable.fst.comp Computable.fst) (Computable.const 3)) hp)
      (computable₂_mk (Primrec.or.to_comp.comp (Primrec.eq.decide.to_comp.comp Computable.snd
        (Computable.fst.comp (Computable.fst.comp Computable.fst)))
        (Primrec.eq.decide.to_comp.comp Computable.snd (Primrec.nat_add.to_comp.comp
          (Primrec.nat_add.to_comp.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
            (Computable.const 2)) (hp.comp Computable.fst)))) fun _ _ ↦ rfl)).of_eq fun _ ↦ rfl
  let pf : Computable fun p : List Bool × ℕ ↦ p.1 := Computable.fst
  let ps : Computable fun p : List Bool × ℕ ↦ p.2 := Computable.snd
  have hneg := Primrec.eq.decide.to_comp.comp (computable_epField 0) (Computable.const 1)
  have htag := computable_epField 1; have hm := computable_epField 2
  have hi := computable_epField 3; have hs := computable_epField 4
  have hw := computable_binaryWordEquiv.comp (computable_epField 5)
  have hbrApp := Primrec.list_append.to_comp.comp
    (computable_branchPrefix.comp (hm.comp ps) (hi.comp ps)) (hw.comp ps)
  have hc0 := Primrec.and.to_comp.comp (Primrec.not.to_comp.comp
    (computable_isBrWord.comp (hw.comp ps))) (hdecCyl.comp pf (hw.comp ps))
  have hc1 := Primrec.or.to_comp.comp (hdecCyl.comp pf (hmkZ.comp (hm.comp ps)))
    (hdecCyl.comp pf (computable_branchPrefix.comp (hm.comp ps) (hi.comp ps)))
  have hq0 : Computable fun q : (List Bool × ℕ) × ℕ ↦ q.1.1 := Computable.fst.comp Computable.fst
  have hq1 : Computable fun q : (List Bool × ℕ) × ℕ ↦ q.1.2 := Computable.snd.comp Computable.fst
  have hq2 : Computable fun q : (List Bool × ℕ) × ℕ ↦ q.2 := Computable.snd
  have hc2 := Primrec.or.to_comp.comp (hdecCyl.comp pf hbrApp)
    (computable_anyRange (Computable.list_length.comp pf) (computable₂_mk
      (Primrec.and.to_comp.comp (Primrec.eq.decide.to_comp.comp (ha.comp hq2) (hm.comp hq1))
        (hdecCyl.comp hq0 (hmkH.comp (((hm.comp hq1).pair (hi.comp hq1)).pair hq2))))
      fun _ _ ↦ rfl))
  have hc3 := Primrec.and.to_comp.comp
    (Primrec.eq.decide.to_comp.comp (ha.comp (hs.comp ps)) (hm.comp ps)) (hdecCyl.comp pf hbrApp)
  have hpos := computable_ite_bool
    (Primrec.eq.decide.to_comp.comp (htag.comp ps) (Computable.const 0)) hc0
    (computable_ite_bool
      (Primrec.eq.decide.to_comp.comp (htag.comp ps) (Computable.const 1)) hc1
      (computable_ite_bool
        (Primrec.eq.decide.to_comp.comp (htag.comp ps) (Computable.const 2)) hc2
        (computable_ite_bool
          (Primrec.eq.decide.to_comp.comp (htag.comp ps) (Computable.const 3))
          hc3 (Computable.const false))))
  exact computable₂_mk (computable_ite_bool (hneg.comp ps)
    (Primrec.not.to_comp.comp hpos) hpos) fun d c ↦ by
      dsimp only [decMemList, decPosList, cxNeg, cxTag, cxM, cxI, cxS, cxW]
      simp only [decide_eq_true_eq]
      by_cases hn : epField 0 c = 1 <;> simp only [hn, ↓reduceIte] <;>
        by_cases ht : epField 1 c = 0 <;> by_cases ht1 : epField 1 c = 1 <;>
        by_cases ht2 : epField 1 c = 2 <;> by_cases ht3 : epField 1 c = 3 <;>
        simp [ht, ht1, ht2, ht3]
      all_goals rfl

/-- Branch index threshold above which `finSupSeq (haltTailPrefix m I s)` mimics `xWord m`. -/
def cxBound (c : ℕ) : ℕ := max (binaryWordEquiv (epField 5 c)).length (epField 3 c + 1)

/-- Definitional equality for `cxBound`. -/
lemma cxBound_def (c : ℕ) :
    cxBound c = max (binaryWordEquiv (epField 5 c)).length (epField 3 c + 1) := by rfl

/-- Computability of `cxBound`. -/
lemma computable_cxBound : Computable cxBound :=
  Primrec.nat_max.to_comp.comp
    (Computable.list_length.comp (computable_binaryWordEquiv.comp (computable_epField 5)))
    (Computable.succ.comp (computable_epField 3))

private lemma wPt_mem_cxSet {a : ℕ → ℕ} {m q I s : ℕ}
    (hx : finSupSeq (xWord m) ∈ cxSet a q) (hI : cxBound q ≤ I) :
    finSupSeq (haltTailPrefix m I s) ∈ cxSet a q := by
  have hagree : ∀ k < m + 2 + I, finSupSeq (haltTailPrefix m I s) k = finSupSeq (xWord m) k := by
    intro k hk; simp only [xWord, haltTailPrefix, finSupSeq_mkWord_eq]
    have hIp := Nat.left_le_pair I s
    have hlt : k < m + 3 + Nat.pair I s := by omega
    by_cases hm : k < m + 1 <;>
      simp [hm, hlt, show k ≠ m + 2 + Nat.pair I s by omega]; simp [show k ≠ m by omega]
  have hpos_iff : finSupSeq (xWord m) ∈ cxPosSet a q ↔
      finSupSeq (haltTailPrefix m I s) ∈ cxPosSet a q := by
    dsimp only [cxPosSet]; split_ifs with h0 hbr h1 h2 h3 h4
    · exact Iff.rfl
    · have hwlen : (cxW q).length ≤ I := le_trans (le_max_left _ _) hI
      rw [PiNat.mem_wordCylinder_iff, PiNat.mem_wordCylinder_iff]
      exact forall_congr' fun k ↦
        ⟨fun h hk ↦ by rw [hagree k (lt_of_lt_of_le hk (by omega))]; exact h hk,
         fun h hk ↦ by rw [← hagree k (lt_of_lt_of_le hk (by omega))]; exact h hk⟩
    · simp only [Set.mem_union, xWord_not_mem_br, halt_not_mem_br, or_false,
        xWord_mem_zCyl_iff, halt_mem_zCyl_iff]
    · have hx_nh : finSupSeq (xWord m) ∉ ⋃ s',
          if a s' = cxM q then PiNat.wordCylinder (haltTailPrefix (cxM q) (cxI q) s') else ∅ := by
        rintro ⟨_, ⟨s', rfl⟩, hs'⟩; dsimp only at hs'; split_ifs at hs'
        · exact xWord_not_mem_ht hs'
        · exact hs'
      have hh_nh : finSupSeq (haltTailPrefix m I s) ∉ ⋃ s',
          if a s' = cxM q then PiNat.wordCylinder (haltTailPrefix (cxM q) (cxI q) s') else ∅ := by
        rintro ⟨_, ⟨s', rfl⟩, hs'⟩; dsimp only at hs'; split_ifs at hs'
        · dsimp only [haltTailPrefix] at hs'; rw [mem_cyl_mkWord] at hs'
          have hI_lt : cxI q < I := by
            have := le_trans (le_max_right (binaryWordEquiv (epField 5 q)).length
              (epField 3 q + 1)) hI
            change epField 3 q < I; omega
          have a1 := hs' (cxM q) (by omega)
          have a2 := hs' (cxM q + 2 + Nat.pair (cxI q) s') (by omega)
          simp only [finSupSeq_mkWord_eq] at a1 a2
          have hdisj : cxM q = m ∨ cxM q = m + 2 + Nat.pair I s := by
            split_ifs at a1 <;> simp at a1; omega
          rcases hdisj with hm_eq | hm_eq
          · rw [hm_eq] at a2
            split_ifs at a2 with hlt
            · simp only [or_true, decide_true, decide_eq_true_eq] at a2
              exact hI_lt.ne (Nat.pair_eq_pair.mp (by omega : Nat.pair (cxI q) s' = Nat.pair I s)).1
            · simp only [or_true, decide_true] at a2; exact Bool.false_ne_true a2
          · rw [hm_eq] at a2; rw [ite_eq_right_iff.mpr fun h ↦ by omega] at a2
            simp only [or_true, decide_true] at a2; exact Bool.false_ne_true a2
        · exact hs'
      have hx_nb : finSupSeq (xWord m) ∉
          PiNat.wordCylinder (branchPrefix (cxM q) (cxI q) ++ cxW q) := fun hm ↦
        xWord_not_mem_br ((List.prefix_append _ _).wordCylinder_subset hm)
      have hh_nb : finSupSeq (haltTailPrefix m I s) ∉
          PiNat.wordCylinder (branchPrefix (cxM q) (cxI q) ++ cxW q) := fun hm ↦
        halt_not_mem_br ((List.prefix_append _ _).wordCylinder_subset hm)
      simp [hx_nb, hh_nb, hx_nh, hh_nh]
    · have hx_nb : finSupSeq (xWord m) ∉
          PiNat.wordCylinder (branchPrefix (cxM q) (cxI q) ++ cxW q) := fun hm ↦
        xWord_not_mem_br ((List.prefix_append _ _).wordCylinder_subset hm)
      have hh_nb : finSupSeq (haltTailPrefix m I s) ∉
          PiNat.wordCylinder (branchPrefix (cxM q) (cxI q) ++ cxW q) := fun hm ↦
        halt_not_mem_br ((List.prefix_append _ _).wordCylinder_subset hm)
      simp [hx_nb, hh_nb]
    · exact Iff.rfl
    · exact Iff.rfl
  dsimp only [cxSet] at hx ⊢; split_ifs at hx ⊢
  · exact fun hn ↦ hx (hpos_iff.mpr hn)
  · exact hpos_iff.mp hx

private lemma zero_not_mem_cxPosSet_of_ne {a : ℕ → ℕ} {c : ℕ} (h0 : cxTag c ≠ 0) :
    (fun _ : ℕ ↦ false) ∉ cxPosSet a c := by
  dsimp only [cxPosSet]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]; split_ifs with h1 h2 h3
  · rintro (hz | hbr)
    · dsimp only [zPrefix] at hz; have := mem_cyl_mkWord.mp hz (cxM c) (by omega); simp at this
    · dsimp only [branchPrefix] at hbr
      have := mem_cyl_mkWord.mp hbr (cxM c) (by omega); simp at this
  · rintro (hbr | ⟨_, ⟨s, rfl⟩, hs⟩)
    · have h' := (List.prefix_append _ _).wordCylinder_subset hbr
      dsimp only [branchPrefix] at h'; have a0 := mem_cyl_mkWord.mp h' (cxM c) (by omega)
      simp at a0
    · dsimp only at hs; split_ifs at hs
      · dsimp only [haltTailPrefix] at hs
        have a0 := mem_cyl_mkWord.mp hs (cxM c) (by omega); simp at a0
      · exact hs
  · intro hx; have h' := (List.prefix_append _ _).wordCylinder_subset hx
    dsimp only [branchPrefix] at h'; have a0 := mem_cyl_mkWord.mp h' (cxM c) (by omega)
    simp at a0
  · exact id
  · exact id

/-- Halting detection lemma: a basic set `cxSet a c` witnessing `branchPrefix m I` inside
`zPrefix m ∪ branchPrefix m I` disjoint from `cxSet a q₀` has tag `3` iff `m ∈ A`. -/
lemma cxTag_of_mem_sub {A : Set ℕ} {a : ℕ → ℕ} (ha_range : Set.range a = A)
    {m I q₀ c : ℕ} (hq₀ : finSupSeq (xWord m) ∈ cxSet a q₀) (hI : cxBound q₀ ≤ I)
    (hc_mem : finSupSeq (branchPrefix m I) ∈ cxSet a c)
    (hc_sub : cxSet a c ⊆
      PiNat.wordCylinder (zPrefix m) ∪ PiNat.wordCylinder (branchPrefix m I))
    (hc_disj : Disjoint (cxSet a c) (cxSet a q₀)) :
    (decide (cxTag c = 3) = true) ↔ m ∈ A := by
  have hneg_false : cxNeg c = false := by
    by_contra hnt; have hneg : cxNeg c = true := Bool.eq_true_of_not_eq_false hnt
    have hpt0_notin : (fun _ : ℕ ↦ false) ∉
        PiNat.wordCylinder (zPrefix m) ∪ PiNat.wordCylinder (branchPrefix m I) := by
      rintro (hz | hbr)
      · dsimp only [zPrefix] at hz; have := mem_cyl_mkWord.mp hz m (by omega); simp at this
      · dsimp only [branchPrefix] at hbr; have := mem_cyl_mkWord.mp hbr m (by omega); simp at this
    have hpt0_pos : (fun _ : ℕ ↦ false) ∈ cxPosSet a c := by
      by_contra hno
      exact hpt0_notin (hc_sub (by change (fun _ ↦ false) ∈ cxSet a c; simp [cxSet, hneg, hno]))
    have htag0 : cxTag c = 0 := by
      by_contra hne; exact zero_not_mem_cxPosSet_of_ne hne hpt0_pos
    dsimp only [cxPosSet] at hpt0_pos; simp only [htag0, ite_true] at hpt0_pos
    split_ifs at hpt0_pos with hbr
    · exact hpt0_pos
    · have hpt1_notin : finSupSeq (branchPrefix m (I + 1)) ∉
          PiNat.wordCylinder (zPrefix m) ∪ PiNat.wordCylinder (branchPrefix m I) := by
        rintro (hz | hbr')
        · exact (Set.disjoint_left.mp brCyl_disjoint_zCyl) finSupSeq_mkWord_mem_self hz
        · exact (Set.disjoint_left.mp (brCyl_disjoint_of_ne (by omega : I + 1 ≠ I)))
            finSupSeq_mkWord_mem_self hbr'
      have hpt1_pos : finSupSeq (branchPrefix m (I + 1)) ∈ PiNat.wordCylinder (cxW c) := by
        by_contra hno; exact hpt1_notin (hc_sub (by simp [cxSet, cxPosSet, hneg, htag0, hbr, hno]))
      have hallf : ∀ i (hi : i < (cxW c).length), (cxW c)[i] = false := fun i hi ↦
        (PiNat.mem_wordCylinder_iff.mp hpt0_pos i hi).symm
      have hlen : (cxW c).length ≤ m := by
        by_contra hgt
        have hltm : m < (cxW c).length := by omega
        have hm1 := PiNat.mem_wordCylinder_iff.mp hpt1_pos m hltm
        rw [hallf m hltm] at hm1; simp [branchPrefix, finSupSeq_mkWord_eq] at hm1; omega
      have hy_in : finSupSeq (branchPrefix m I) ∈ PiNat.wordCylinder (cxW c) :=
        PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ by
          rw [hallf i hi]; simp [branchPrefix, finSupSeq_mkWord_eq,
            show i ≠ m by omega, show i ≠ m + 1 by omega, show i ≠ m + 2 + I by omega]
      exact (show finSupSeq (branchPrefix m I) ∉ cxSet a c by
        simp [cxSet, cxPosSet, hneg, htag0, hbr, hy_in]) hc_mem
  dsimp only [cxSet, cxPosSet] at hc_mem
  rw [ite_eq_right_iff.mpr (by simp [hneg_false])] at hc_mem
  split_ifs at hc_mem with h0 hbr h1 h2 h3 h3'
  · exact False.elim hc_mem
  · have hpt1_notin : finSupSeq (branchPrefix m (I + 1)) ∉
        PiNat.wordCylinder (zPrefix m) ∪ PiNat.wordCylinder (branchPrefix m I) := by
      rintro (hz | hbr')
      · exact (Set.disjoint_left.mp brCyl_disjoint_zCyl) finSupSeq_mkWord_mem_self hz
      · exact (Set.disjoint_left.mp (brCyl_disjoint_of_ne (by omega : I + 1 ≠ I)))
          finSupSeq_mkWord_mem_self hbr'
    have hlen_lt : (cxW c).length < (branchPrefix m I).length := by
      by_contra hge_len
      have hpref : branchPrefix m I <+: cxW c :=
        List.prefix_iff_eq_take.mpr (List.ext_getElem
          (by simp [Nat.min_eq_left (not_lt.mp hge_len)]) fun i hi _ ↦ by
            have := PiNat.mem_wordCylinder_iff.mp hc_mem i (lt_of_lt_of_le hi (not_lt.mp hge_len))
            simp only [branchPrefix, finSupSeq_mkWord_eq] at this ⊢
            have hi' : i < m + I + 3 := by simpa [length_branchPrefix] using hi
            rw [List.getElem_take, ← this]; simp [mkWord, hi'])
      exact absurd (isBrWord_iff.mpr ⟨m, I, hpref⟩) hbr
    rw [length_branchPrefix] at hlen_lt
    have hpt1_in : finSupSeq (branchPrefix m (I + 1)) ∈ PiNat.wordCylinder (cxW c) :=
      PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ by
        have h1 := PiNat.mem_wordCylinder_iff.mp hc_mem i hi
        have hi1 : i < m + I + 3 := by omega
        have hi2 : i < m + (I + 1) + 3 := by omega
        have hne1 : i ≠ m + 2 + I := by omega
        have hne2 : i ≠ m + 2 + (I + 1) := by omega
        simp only [branchPrefix, finSupSeq_mkWord_eq, hi1, hi2, ↓reduceIte, hne1, hne2,
          or_false] at h1 ⊢
        exact h1
    exact False.elim (hpt1_notin (hc_sub (by
      simp [cxSet, cxPosSet, hneg_false, h0, hbr, hpt1_in])))
  · rcases hc_mem with hz | hbr'
    · exact False.elim ((Set.disjoint_left.mp brCyl_disjoint_zCyl) finSupSeq_mkWord_mem_self hz)
    · have hm_eq := (branchPrefix_mem_branchPrefix_iff hbr').1
      have hx_in_c : finSupSeq (xWord m) ∈ cxSet a c := by
        simp [cxSet, cxPosSet, hneg_false, h1, hm_eq, xPt_mem_zCyl m]
      exact False.elim ((Set.disjoint_left.mp hc_disj) hx_in_c hq₀)
  · have hmi : cxM c = m ∧ cxI c = I := by
      rcases hc_mem with hbr' | hs'
      · exact branchPrefix_mem_branchPrefix_iff ((List.prefix_append _ _).wordCylinder_subset hbr')
      · obtain ⟨_, ⟨s', rfl⟩, hs''⟩ := hs'; dsimp only at hs''; split_ifs at hs''
        · exact False.elim (br_not_mem_ht hs'')
        · exact False.elim hs''
    have hnotA : m ∉ A := fun hmA ↦ by
      rw [← ha_range] at hmA; obtain ⟨s, hs⟩ := hmA
      have hws_c : finSupSeq (haltTailPrefix m I s) ∈ cxSet a c := by
        change finSupSeq (haltTailPrefix m I s) ∈
          (if cxNeg c = true then (cxPosSet a c)ᶜ else cxPosSet a c)
        rw [ite_eq_right_iff.mpr (by simp [hneg_false])]
        change finSupSeq (haltTailPrefix m I s) ∈
          (if cxTag c = 0 then _ else if cxTag c = 1 then _ else if cxTag c = 2 then _ else _)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
        refine Or.inr (Set.mem_iUnion.mpr ⟨s, ?_⟩)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (hs.trans hmi.1.symm) h, hmi.1, hmi.2]
        exact finSupSeq_mkWord_mem_self
      exact (Set.disjoint_left.mp hc_disj) hws_c (wPt_mem_cxSet hq₀ hI)
    simp [h2, hnotA]
  · have hcm := (branchPrefix_mem_branchPrefix_iff
      ((List.prefix_append _ _).wordCylinder_subset hc_mem)).1
    have hmA : m ∈ A := ha_range ▸ ⟨cxS c, h3'.trans hcm⟩
    simp [h3, hmA]
  · exact False.elim hc_mem
  · exact False.elim hc_mem

end Papers.arxiv_1801_10280.Ax1Counterexample

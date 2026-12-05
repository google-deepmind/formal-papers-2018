module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Snytsar, "Vectorized Character
   Counting for Faster Pattern Matching", arXiv:1811.06127, https://arxiv.org/abs/1811.06127,
   DOI: https://doi.org/10.5220/0007258201490154. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Rotate
public import Mathlib.Order.WithBot

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Infix

/-!
# FM-Index Foundations for Vectorized Character Counting

This module formalizes the FM-index data structures and exact-matching / inverse-suffix-array
relationships from Section 2 (`main.tex:48-138`) of Roman Snytsar, *Vectorized Character Counting
for Faster Pattern Matching* (`arXiv:1811.06127`).

## Main definitions

- `appendSentinel`, `suffix`, `rotation`: sentinel-terminated string `R ++ [$]` over `WithBot α`,
  its suffixes, and its cyclic rotations.
- `suffixArray`: suffix array `SA(R)` via `Tuple.sort` on lexicographically ordered suffixes
  (`eqSA`, `main.tex:51-53`).
- `bwmRow`, `bwt`: Burrows–Wheeler matrix `BWM(R)` and Burrows–Wheeler transform `BWT(R)`
  (`eqBWT`, `main.tex:75-80`).
- `occPrefix`, `occ`, `countLess`: occurrence table `Occ(b, k)` and cumulative count table `C(b)`
  (`main.tex:84`).
- `backwardStep`, `exactRecur`, `initialInterval`: backward exact match (`eqInit`, Listing 1,
  `main.tex:86-102`).
- `psiInv`, `sampledSARecover`: inverse suffix array / LF-mapping `Ψ⁻¹`
  (`eqISA`, `main.tex:130-132`) and sampled suffix array recovery (`eqSAM`, `main.tex:133-136`).

## Main results

- `suffixArray_strictMono`, `suffixArray_unique`: strict sortedness and uniqueness of `SA(R)`.
- `rotation_lt_iff_suffix_lt`, `bwm_strictMono`: equivalence of suffix order and rotation order.
- `bwt_eq_piecewise`: closed-form formula `eqBWT` for `BWT[i]` in terms of `SA[i]`.
- `countLess_eq_sum_occ_last`: `C(b)` as exclusive prefix sum of the last row of `Occ`.
- `exactRecur_spec`, `exactRecur_matches_positions`: soundness and completeness of Listing 1.
- `psiInv_val_eq`, `sa_psiInv_add_one`, `psiInv_bijective`: LF-mapping identity `eqISA`.
- `sa_eq_sa_iterate_psiInv_add`, `sa_eq_sa_iterate_psiInv_add_mod`, `sampledSARecover_eq`:
  exact suffix-array recovery (`eqSAM`) and wrap-around behavior.
-/

public section

namespace Papers.arxiv_1811_06127

section AppendSuffixRotation

variable {α : Type*}

/-- Append the unique sentinel character `$` (`⊥ : WithBot α`), which is strictly smaller than
every character in `α`, to the end of `R` (`main.tex:50`). -/
def appendSentinel (R : List α) : List (WithBot α) :=
  R.map WithBot.some ++ [⊥]

@[simp]
theorem appendSentinel_length (R : List α) : (appendSentinel R).length = R.length + 1 := by
  simp [appendSentinel]

theorem appendSentinel_getElem_of_lt (R : List α) {k : ℕ} (hk : k < R.length) :
    (appendSentinel R)[k]'(by rw [appendSentinel_length]; omega) = WithBot.some (R[k]'hk) := by
  simp [appendSentinel, List.getElem_append_left, hk]

theorem appendSentinel_getElem_last (R : List α) :
    (appendSentinel R)[R.length]'(by rw [appendSentinel_length]; omega) = ⊥ := by
  simp [appendSentinel]

theorem appendSentinel_getElem_eq_bot_iff (R : List α) {k : ℕ} (hk : k < R.length + 1) :
    (appendSentinel R)[k]'(by rw [appendSentinel_length]; exact hk) = ⊥ ↔ k = R.length := by
  by_cases hlt : k < R.length
  · rw [appendSentinel_getElem_of_lt R hlt]
    constructor
    · intro h; exact absurd h WithBot.coe_ne_bot
    · intro h; omega
  · have heq : k = R.length := by omega
    subst heq
    simp [appendSentinel_getElem_last]

/-- The suffix of `R ++ [$]` starting at 0-based position `p` (`main.tex:50-53`). -/
def suffix (R : List α) (p : Fin (R.length + 1)) : List (WithBot α) :=
  (appendSentinel R).drop p.val

@[simp]
theorem suffix_length (R : List α) (p : Fin (R.length + 1)) :
    (suffix R p).length = R.length + 1 - p.val := by
  simp [suffix]

theorem suffix_getElem (R : List α) (p : Fin (R.length + 1)) {t : ℕ}
    (ht : t < R.length + 1 - p.val) :
    (suffix R p)[t]'(by rw [suffix_length]; exact ht) =
      (appendSentinel R)[p.val + t]'(by rw [appendSentinel_length]; omega) := by
  simp [suffix]

theorem suffix_eq_map_drop_append_bot (R : List α) (p : Fin (R.length + 1)) :
    suffix R p = (R.drop p.val).map WithBot.some ++ [⊥] := by
  unfold suffix appendSentinel
  rw [List.drop_append_of_le_length
    (by rw [List.length_map]; exact Nat.lt_succ_iff.1 p.isLt), List.map_drop]

theorem suffix_injective (R : List α) : Function.Injective (suffix R) := by
  intro p q h
  have hlen := congrArg List.length h
  simp only [suffix_length] at hlen
  exact Fin.ext (by omega)

/-- The cyclic rotation of `R ++ [$]` starting at 0-based position `p` (`main.tex:75`). -/
def rotation (R : List α) (p : Fin (R.length + 1)) : List (WithBot α) :=
  (appendSentinel R).rotate p.val

@[simp]
theorem rotation_length (R : List α) (p : Fin (R.length + 1)) :
    (rotation R p).length = R.length + 1 := by
  simp [rotation]

theorem rotation_eq_suffix_append_take (R : List α) (p : Fin (R.length + 1)) :
    rotation R p = suffix R p ++ (appendSentinel R).take p.val := by
  unfold rotation suffix
  rw [List.rotate_eq_drop_append_take]
  rw [appendSentinel_length]
  omega

theorem rotation_getElem (R : List α) (p : Fin (R.length + 1)) {t : ℕ}
    (ht : t < R.length + 1) :
    (rotation R p)[t]'(by rw [rotation_length]; exact ht) =
      (appendSentinel R)[(p.val + t) % (R.length + 1)]'(by
        rw [appendSentinel_length]
        exact Nat.mod_lt _ (Nat.succ_pos _)) := by
  have hlen : (suffix R p ++ (appendSentinel R).take p.val).length = R.length + 1 := by
    simp only [List.length_append, suffix_length, List.length_take, appendSentinel_length]
    omega
  have hget : (rotation R p)[t]'(by rw [rotation_length]; exact ht) =
      (suffix R p ++ (appendSentinel R).take p.val)[t]'(by rw [hlen]; exact ht) := by
    simp only [rotation_eq_suffix_append_take]
  rw [hget]
  by_cases h : t < R.length + 1 - p.val
  · rw [List.getElem_append_left (by rw [suffix_length]; exact h)]
    rw [suffix_getElem R p h]
    have hmod : (p.val + t) % (R.length + 1) = p.val + t := Nat.mod_eq_of_lt (by omega)
    simp [hmod]
  · rw [List.getElem_append_right (by rw [suffix_length]; omega)]
    rw [List.getElem_take]
    have hmod : (p.val + t) % (R.length + 1) = t - (R.length + 1 - p.val) := by
      have h1 : p.val + t = (R.length + 1) + (t - (R.length + 1 - p.val)) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simp [suffix_length, hmod]

theorem rotation_getElem_of_lt_suffix (R : List α) (p : Fin (R.length + 1)) {s : ℕ}
    (hs : s < (suffix R p).length) :
    (rotation R p)[s]'(by rw [rotation_length]; rw [suffix_length] at hs; omega) =
      (suffix R p)[s]'hs := by
  have hs' : s < R.length + 1 - p.val := by rwa [suffix_length] at hs
  have hs_lt : s < R.length + 1 := by omega
  rw [rotation_getElem R p hs_lt, suffix_getElem R p hs']
  have hmod : (p.val + s) % (R.length + 1) = p.val + s := Nat.mod_eq_of_lt (by omega)
  simp [hmod]

/-- Cyclic predecessor of a position in `Fin (n + 1)`. -/
def predPos {n : ℕ} (p : Fin (n + 1)) : Fin (n + 1) :=
  if h : 0 < p.val then ⟨p.val - 1, by omega⟩ else ⟨n, Nat.lt_succ_self n⟩

/-- Cyclic successor of a position in `Fin (n + 1)`. -/
def succPos {n : ℕ} (p : Fin (n + 1)) : Fin (n + 1) :=
  if h : p.val < n then ⟨p.val + 1, by omega⟩ else ⟨0, Nat.succ_pos n⟩

/-- Cyclic predecessor as a permutation of `Fin (n + 1)`. -/
def predPosEquiv (n : ℕ) : Equiv.Perm (Fin (n + 1)) where
  toFun := predPos
  invFun := succPos
  left_inv p := by
    have hp := p.isLt
    unfold predPos succPos
    by_cases h : 0 < p.val
    · simp only [h, ↓reduceDIte]
      have h1 : p.val - 1 < n := by omega
      simp only [h1, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      omega
    · simp only [h, ↓reduceDIte, lt_irrefl]
      apply Fin.ext
      dsimp only
      omega
  right_inv p := by
    have hp := p.isLt
    unfold predPos succPos
    by_cases h : p.val < n
    · simp only [h, ↓reduceDIte]
      have h1 : 0 < p.val + 1 := by omega
      simp only [h1, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      omega
    · simp only [h, ↓reduceDIte, lt_irrefl]
      apply Fin.ext
      dsimp only
      omega

end AppendSuffixRotation

section GeneralFMIndex

variable {α : Type*} [LinearOrder α]

private theorem list_lt_of_first_diff {β : Type*} [LinearOrder β] {u v : List β}
    {t : ℕ} (hu : t < u.length) (hv : t < v.length)
    (heq : ∀ s, (hs : s < t) → u[s]'(lt_trans hs hu) = v[s]'(lt_trans hs hv))
    (hlt : u[t]'hu < v[t]'hv) :
    u < v := by
  change List.Lex (· < ·) u v
  induction t generalizing u v with
  | zero =>
    match u, v with
    | a :: as, b :: bs =>
      exact List.Lex.rel hlt
  | succ t ih =>
    match u, v with
    | a :: as, b :: bs =>
      have hab : a = b := heq 0 (Nat.succ_pos t)
      subst hab
      apply List.Lex.cons
      exact ih (Nat.lt_of_succ_lt_succ hu) (Nat.lt_of_succ_lt_succ hv)
        (fun s hs ↦ heq (s + 1) (Nat.succ_lt_succ hs)) hlt

private theorem exists_first_diff_suffix (R : List α) {p q : Fin (R.length + 1)} (hpq : p ≠ q) :
    ∃ t : ℕ, ∃ hp : t < (suffix R p).length, ∃ hq : t < (suffix R q).length,
      (∀ s, (hs : s < t) → (suffix R p)[s]'(lt_trans hs hp) =
        (suffix R q)[s]'(lt_trans hs hq)) ∧
      (suffix R p)[t]'hp ≠ (suffix R q)[t]'hq := by
  let m := min (suffix R p).length (suffix R q).length
  have hm_pos : 0 < m := by
    simp only [m, suffix_length, lt_min_iff]
    omega
  have hex : ∃ t, ∃ ht : t < m,
      (suffix R p)[t]'(lt_of_lt_of_le ht (min_le_left _ _)) ≠
      (suffix R q)[t]'(lt_of_lt_of_le ht (min_le_right _ _)) := by
    refine ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos, ?_⟩
    have hp_lt : m - 1 < R.length + 1 - p.val := by
      have : m ≤ R.length + 1 - p.val := by simp [m, suffix_length]
      omega
    have hq_lt : m - 1 < R.length + 1 - q.val := by
      have : m ≤ R.length + 1 - q.val := by simp [m, suffix_length]
      omega
    rw [suffix_getElem R p hp_lt, suffix_getElem R q hq_lt]
    have hne_val : p.val ≠ q.val := fun h ↦ hpq (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have hm_eq : m = R.length + 1 - q.val := by
        simp only [m, suffix_length]
        omega
      have hq_last : q.val + (m - 1) = R.length := by omega
      have hp_small : p.val + (m - 1) < R.length := by omega
      rw [appendSentinel_getElem_of_lt R hp_small]
      simp only [hq_last, appendSentinel_getElem_last]
      exact WithBot.coe_ne_bot
    · have hm_eq : m = R.length + 1 - p.val := by
        simp only [m, suffix_length]
        omega
      have hp_last : p.val + (m - 1) = R.length := by omega
      have hq_small : q.val + (m - 1) < R.length := by omega
      rw [appendSentinel_getElem_of_lt R hq_small]
      simp only [hp_last, appendSentinel_getElem_last]
      exact WithBot.bot_ne_coe
  classical
  let t := Nat.find hex
  obtain ⟨ht_lt_m, ht_ne⟩ := Nat.find_spec hex
  have htp : t < (suffix R p).length := lt_of_lt_of_le ht_lt_m (min_le_left _ _)
  have htq : t < (suffix R q).length := lt_of_lt_of_le ht_lt_m (min_le_right _ _)
  refine ⟨t, htp, htq, ?_, ht_ne⟩
  intro s hs
  by_contra hne
  exact Nat.find_min hex hs ⟨lt_trans hs ht_lt_m, hne⟩

/-- Comparing cyclic rotations of `R ++ [$]` lexicographically is identical to comparing suffixes
(`main.tex:75`). -/
theorem rotation_lt_iff_suffix_lt (R : List α) (p q : Fin (R.length + 1)) :
    rotation R p < rotation R q ↔ suffix R p < suffix R q := by
  by_cases hpq : p = q
  · subst hpq; simp
  · obtain ⟨t, htp, htq, heq, hne⟩ := exists_first_diff_suffix R hpq
    have htp' : t < R.length + 1 := by rw [suffix_length] at htp; omega
    have htq' : t < R.length + 1 := by rw [suffix_length] at htq; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsuf : suffix R p < suffix R q := list_lt_of_first_diff htp htq heq hlt
      have hrot : rotation R p < rotation R q := by
        apply list_lt_of_first_diff (t := t)
          (by rw [rotation_length]; exact htp') (by rw [rotation_length]; exact htq')
        · intro s hs
          rw [rotation_getElem_of_lt_suffix R p (lt_trans hs htp),
              rotation_getElem_of_lt_suffix R q (lt_trans hs htq)]
          exact heq s hs
        · rw [rotation_getElem_of_lt_suffix R p htp, rotation_getElem_of_lt_suffix R q htq]
          exact hlt
      exact iff_of_true hrot hsuf
    · have hsuf : suffix R q < suffix R p :=
        list_lt_of_first_diff htq htp (fun s hs ↦ (heq s hs).symm) hgt
      have hrot : rotation R q < rotation R p := by
        apply list_lt_of_first_diff (t := t)
          (by rw [rotation_length]; exact htq') (by rw [rotation_length]; exact htp')
        · intro s hs
          rw [rotation_getElem_of_lt_suffix R q (lt_trans hs htq),
              rotation_getElem_of_lt_suffix R p (lt_trans hs htp)]
          exact (heq s hs).symm
        · rw [rotation_getElem_of_lt_suffix R q htq, rotation_getElem_of_lt_suffix R p htp]
          exact hgt
      exact iff_of_false (not_lt_of_gt hrot) (not_lt_of_gt hsuf)

private theorem strictMono_fin_id_le {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) :
    ∀ i : Fin n, i ≤ f i := by
  intro ⟨k, hk⟩
  induction k with
  | zero => exact Fin.mk_le_mk.2 (Nat.zero_le _)
  | succ k ih =>
    have hlt : (f ⟨k, by omega⟩).val < (f ⟨k + 1, hk⟩).val :=
      hf (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))
    have h1 : k ≤ (f ⟨k, by omega⟩).val := ih (by omega)
    exact Fin.mk_le_mk.2 (by omega)

private theorem strictMono_perm_fin_eq_id {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : StrictMono σ) :
    σ = Equiv.refl (Fin n) := by
  have hle : ∀ i : Fin n, i ≤ σ i := strictMono_fin_id_le hσ
  have hinv_mono : StrictMono σ.symm := by
    intro i j hij
    by_contra hge
    exact not_lt_of_ge (hσ.monotone (le_of_not_gt hge)) (by simpa using hij)
  have hge : ∀ i : Fin n, σ i ≤ i := by
    intro i
    simpa using strictMono_fin_id_le hinv_mono (σ i)
  ext i
  exact congrArg Fin.val (le_antisymm (hge i) (hle i))

/-- The suffix array `SA(R)` as the permutation of `Fin (R.length + 1)` sorting all suffixes of
`R ++ [$]` in strictly ascending lexicographic order (`eqSA`, `main.tex:51-53`). -/
def suffixArray (R : List α) : Equiv.Perm (Fin (R.length + 1)) :=
  Tuple.sort (suffix R)

/-- Equation `eqSA` (`main.tex:51-53`): the suffixes indexed by `SA(R)` are strictly increasing in
lexicographic order. -/
theorem suffixArray_strictMono (R : List α) :
    StrictMono (fun i : Fin (R.length + 1) ↦ suffix R (suffixArray R i)) := by
  intro i j hij
  have hle : suffix R (suffixArray R i) ≤ suffix R (suffixArray R j) :=
    Tuple.monotone_sort (suffix R) (le_of_lt hij)
  refine lt_of_le_of_ne hle ?_
  intro heq
  exact ne_of_lt hij ((suffixArray R).injective (suffix_injective R heq))

/-- Uniqueness of the suffix array: any permutation of `Fin (R.length + 1)` whose induced suffix
sequence is strictly increasing equals `suffixArray R`. -/
theorem suffixArray_unique (R : List α) (σ : Equiv.Perm (Fin (R.length + 1)))
    (hσ : StrictMono (fun i ↦ suffix R (σ i))) :
    σ = suffixArray R := by
  have hmono : StrictMono (σ.trans (suffixArray R).symm) := by
    intro i j hij
    have hlt := hσ hij
    by_contra hge
    have hle := (suffixArray_strictMono R).monotone (le_of_not_gt hge)
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at hle
    exact not_lt_of_ge hle hlt
  have hid := strictMono_perm_fin_eq_id (σ.trans (suffixArray R).symm) hmono
  ext i
  have h2 := congrFun (congrArg DFunLike.coe hid) i
  simp only [Equiv.trans_apply, Equiv.refl_apply] at h2
  have h3 := congrArg (suffixArray R) h2
  simp only [Equiv.apply_symm_apply] at h3
  exact congrArg Fin.val h3

/-- Row `i` of the Burrows–Wheeler matrix `BWM(R)` (`main.tex:75`). -/
def bwmRow (R : List α) (i : Fin (R.length + 1)) : List (WithBot α) :=
  rotation R (suffixArray R i)

/-- The Burrows–Wheeler matrix `BWM(R)` has strictly increasing rows in lexicographic order
(`main.tex:75`). -/
theorem bwm_strictMono (R : List α) :
    StrictMono (fun i : Fin (R.length + 1) ↦ bwmRow R i) := by
  intro i j hij
  exact (rotation_lt_iff_suffix_lt R _ _).2 (suffixArray_strictMono R hij)

/-- Sorting rotations produces the same permutation as sorting suffixes (`main.tex:75`). -/
theorem suffixArray_eq_rotation_sort (R : List α) :
    suffixArray R = Tuple.sort (rotation R) := by
  symm
  apply suffixArray_unique R
  intro i j hij
  have hle : rotation R (Tuple.sort (rotation R) i) ≤ rotation R (Tuple.sort (rotation R) j) :=
    Tuple.monotone_sort (rotation R) (le_of_lt hij)
  have hne : Tuple.sort (rotation R) i ≠ Tuple.sort (rotation R) j :=
    fun h ↦ ne_of_lt hij ((Tuple.sort _).injective h)
  have hlt : rotation R (Tuple.sort (rotation R) i) < rotation R (Tuple.sort (rotation R) j) := by
    rcases lt_or_eq_of_le hle with h | heq
    · exact h
    · exfalso
      have hrot_inj : ∀ p q, rotation R p = rotation R q → p = q := by
        intro p q h
        by_contra hne'
        rcases lt_or_gt_of_ne (fun hs ↦ hne' (suffix_injective R hs)) with h1 | h2
        · exact ne_of_lt ((rotation_lt_iff_suffix_lt R p q).2 h1) h
        · exact ne_of_gt ((rotation_lt_iff_suffix_lt R q p).2 h2) h
      exact hne (hrot_inj _ _ heq)
  exact (rotation_lt_iff_suffix_lt R _ _).1 hlt

/-- First character of row `i` of `BWM(R)`. -/
def bwmFirstChar (R : List α) (i : Fin (R.length + 1)) : WithBot α :=
  (bwmRow R i)[0]'(by rw [bwmRow, rotation_length]; exact Nat.succ_pos _)

theorem bwmFirstChar_eq (R : List α) (i : Fin (R.length + 1)) :
    bwmFirstChar R i =
      (appendSentinel R)[(suffixArray R i).val]'(by
        rw [appendSentinel_length]; exact (suffixArray R i).isLt) := by
  change (rotation R (suffixArray R i))[0]'(by rw [rotation_length]; exact Nat.succ_pos _) = _
  rw [rotation_getElem R (suffixArray R i) (Nat.succ_pos _)]
  simp [Nat.mod_eq_of_lt (suffixArray R i).isLt]

theorem bwmFirstChar_monotone (R : List α) : Monotone (bwmFirstChar R) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hrow : List.Lex (· < ·) (bwmRow R i) (bwmRow R j) :=
      (List.lt_iff_lex_lt _ _).1 (bwm_strictMono R hlt)
    have hi : 0 < (bwmRow R i).length := by rw [bwmRow, rotation_length]; exact Nat.succ_pos _
    have hj : 0 < (bwmRow R j).length := by rw [bwmRow, rotation_length]; exact Nat.succ_pos _
    match hri : bwmRow R i, hrj : bwmRow R j with
    | a :: as, b :: bs =>
      have hfi : bwmFirstChar R i = a := by simp [bwmFirstChar, hri]
      have hfj : bwmFirstChar R j = b := by simp [bwmFirstChar, hrj]
      rw [hfi, hfj]
      rw [hri, hrj] at hrow
      cases hrow with
      | rel h => exact le_of_lt h
      | cons _ => exact le_rfl
    | [], _ => rw [hri] at hi; exact absurd hi (Nat.not_lt_zero _)
    | _, [] => rw [hrj] at hj; exact absurd hj (Nat.not_lt_zero _)

/-- Row `0` of `SA(R)` always points to the sentinel position `R.length` (`main.tex:50-72`). -/
theorem suffixArray_zero (R : List α) :
    (suffixArray R ⟨0, Nat.succ_pos _⟩).val = R.length := by
  let p_last : Fin (R.length + 1) := ⟨R.length, Nat.lt_succ_self _⟩
  let i0 : Fin (R.length + 1) := (suffixArray R).symm p_last
  have hi0 : i0 = ⟨0, Nat.succ_pos _⟩ := by
    by_contra hne
    have hpos : (⟨0, Nat.succ_pos _⟩ : Fin (R.length + 1)) < i0 :=
      Fin.mk_lt_mk.2 (Nat.pos_of_ne_zero (fun h ↦ hne (Fin.ext h)))
    have hlt := bwmFirstChar_monotone R (le_of_lt hpos)
    have hval : (suffixArray R i0).val = R.length :=
      congrArg Fin.val (Equiv.apply_symm_apply (suffixArray R) p_last)
    have hbot : bwmFirstChar R i0 = ⊥ := by
      rw [bwmFirstChar_eq]
      simp only [hval, appendSentinel_getElem_last]
    rw [hbot] at hlt
    have h0bot : bwmFirstChar R ⟨0, Nat.succ_pos _⟩ = ⊥ := le_bot_iff.1 hlt
    rw [bwmFirstChar_eq,
      appendSentinel_getElem_eq_bot_iff R (suffixArray R ⟨0, Nat.succ_pos _⟩).isLt] at h0bot
    have heq : suffixArray R ⟨0, Nat.succ_pos _⟩ = suffixArray R i0 := by
      apply Fin.ext
      rw [h0bot, hval]
    exact ne_of_lt hpos ((suffixArray R).injective heq)
  have h1 := congrArg (suffixArray R) hi0
  have h2 : suffixArray R i0 = p_last := Equiv.apply_symm_apply _ _
  rw [h2] at h1
  exact congrArg Fin.val h1.symm

theorem bwmFirstChar_eq_bot_iff (R : List α) (i : Fin (R.length + 1)) :
    bwmFirstChar R i = ⊥ ↔ i.val = 0 := by
  rw [bwmFirstChar_eq, appendSentinel_getElem_eq_bot_iff R (suffixArray R i).isLt]
  constructor
  · intro h
    have heq : suffixArray R i = suffixArray R ⟨0, Nat.succ_pos _⟩ :=
      Fin.ext (by rw [h, suffixArray_zero])
    exact congrArg Fin.val ((suffixArray R).injective heq)
  · intro h
    have hi : i = ⟨0, Nat.succ_pos _⟩ := Fin.ext h
    rw [hi, suffixArray_zero]

/-- The Burrows–Wheeler transform `BWT(R)`: the last column of `BWM(R)` (`main.tex:75-80`). -/
def bwt (R : List α) (i : Fin (R.length + 1)) : WithBot α :=
  (bwmRow R i)[R.length]'(by rw [bwmRow, rotation_length]; exact Nat.lt_succ_self _)

/-- Equation `eqBWT` (`main.tex:76-80`): `BWT[i] = R[SA[i] - 1]` if `SA[i] > 0`, and `$` if
`SA[i] = 0`. -/
theorem bwt_eq_piecewise (R : List α) (i : Fin (R.length + 1)) :
    bwt R i =
      if h : 0 < (suffixArray R i).val then
        WithBot.some (R[(suffixArray R i).val - 1]'(by have := (suffixArray R i).isLt; omega))
      else
        ⊥ := by
  change (rotation R (suffixArray R i))[R.length]'(by
    rw [rotation_length]; exact Nat.lt_succ_self _) = _
  rw [rotation_getElem R (suffixArray R i) (Nat.lt_succ_self _)]
  split_ifs with h
  · have hmod : ((suffixArray R i).val + R.length) % (R.length + 1) =
        (suffixArray R i).val - 1 := by
      have h1 : (suffixArray R i).val + R.length =
          (R.length + 1) + ((suffixArray R i).val - 1) := by omega
      have h2 : (suffixArray R i).val - 1 < R.length + 1 := by
        have := (suffixArray R i).isLt; omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2]
    have hlt : (suffixArray R i).val - 1 < R.length := by
      have := (suffixArray R i).isLt; omega
    simp only [hmod]
    exact appendSentinel_getElem_of_lt R hlt
  · have hzero : (suffixArray R i).val = 0 := by omega
    simp only [hzero, zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self R.length)]
    exact appendSentinel_getElem_last R

/-- The unique row `primary R` where `SA[primary R] = 0` and `BWT[primary R] = $`. -/
def primary (R : List α) : Fin (R.length + 1) :=
  (suffixArray R).symm ⟨0, Nat.succ_pos _⟩

@[simp]
theorem suffixArray_primary (R : List α) :
    (suffixArray R (primary R)).val = 0 := by
  unfold primary
  simp

theorem bwt_eq_bot_iff (R : List α) (i : Fin (R.length + 1)) :
    bwt R i = ⊥ ↔ i = primary R := by
  rw [bwt_eq_piecewise]
  split_ifs with h
  · constructor
    · intro hb; exact absurd hb WithBot.coe_ne_bot
    · intro hi; subst hi; simp [primary] at h
  · constructor
    · intro _
      apply (suffixArray R).injective
      apply Fin.ext
      simp only [suffixArray_primary]
      omega
    · intro _; rfl

theorem bwt_eq_appendSentinel_predPos (R : List α) (i : Fin (R.length + 1)) :
    bwt R i =
      (appendSentinel R)[(predPos (suffixArray R i)).val]'(by
        rw [appendSentinel_length]; exact (predPos _).isLt) := by
  rw [bwt_eq_piecewise]
  unfold predPos
  split_ifs with h
  · exact (appendSentinel_getElem_of_lt R (by have := (suffixArray R i).isLt; omega)).symm
  · exact (appendSentinel_getElem_last R).symm

/-- Number of occurrences of `b` in the strict prefix `BWT[0 .. m - 1]` (first `m` entries). -/
def occPrefix (R : List α) (b : α) (m : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (R.length + 1))).filter
    (fun j ↦ j.val < m ∧ bwt R j = WithBot.some b)).card

/-- Inclusive occurrence count `Occ(b, k)` in `BWT[0, k]` (`main.tex:84`). -/
def occ (R : List α) (b : α) (k : Fin (R.length + 1)) : ℕ :=
  occPrefix R b (k.val + 1)

theorem occ_eq_occPrefix (R : List α) (b : α) (k : Fin (R.length + 1)) :
    occ R b k = occPrefix R b (k.val + 1) := by rfl

theorem occPrefix_le (R : List α) (b : α) (m : ℕ) :
    occPrefix R b m ≤ R.length + 1 := by
  unfold occPrefix
  calc _ ≤ (Finset.univ : Finset (Fin (R.length + 1))).card := Finset.card_filter_le _ _
    _ = R.length + 1 := by simp

@[simp]
theorem occPrefix_zero (R : List α) (b : α) : occPrefix R b 0 = 0 := by
  simp [occPrefix]

theorem occPrefix_monotone (R : List α) (b : α) : Monotone (occPrefix R b) := by
  intro m₁ m₂ hm
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact ⟨lt_of_lt_of_le hj.1 hm, hj.2⟩

theorem occPrefix_eq_of_ge (R : List α) (b : α) {m : ℕ} (hm : R.length + 1 ≤ m) :
    occPrefix R b m = occPrefix R b (R.length + 1) := by
  unfold occPrefix
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ ⟨j.isLt, h.2⟩, fun h ↦ ⟨lt_of_lt_of_le j.isLt hm, h.2⟩⟩

theorem occPrefix_succ (R : List α) (b : α) (k : Fin (R.length + 1)) :
    occPrefix R b (k.val + 1) =
      occPrefix R b k.val + if bwt R k = WithBot.some b then 1 else 0 := by
  unfold occPrefix
  by_cases hb : bwt R k = WithBot.some b
  · simp only [hb, ↓reduceIte]
    have hset : (Finset.univ.filter (fun j : Fin (R.length + 1) ↦
        j.val < k.val + 1 ∧ bwt R j = WithBot.some b)) =
        insert k (Finset.univ.filter (fun j : Fin (R.length + 1) ↦
          j.val < k.val ∧ bwt R j = WithBot.some b)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro ⟨h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with hlt | heq
        · exact Or.inr ⟨hlt, h2⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hlt, h2⟩)
        · exact ⟨Nat.lt_succ_self _, hb⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, h2⟩
    rw [hset, Finset.card_insert_of_notMem]
    simp
  · simp only [hb, ↓reduceIte, add_zero]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with hlt | heq
      · exact hlt
      · exfalso; exact hb (by rw [← Fin.ext heq]; exact h2)
    · intro ⟨h1, h2⟩
      exact ⟨Nat.lt_succ_of_lt h1, h2⟩

theorem occ_eq_occPrefix_add_one (R : List α) (b : α) (k : Fin (R.length + 1))
    (hb : bwt R k = WithBot.some b) :
    occ R b k = occPrefix R b k.val + 1 := by
  unfold occ
  rw [occPrefix_succ]
  simp [hb]

/-- Total number of occurrences in `BWT(R)` of alphabet characters strictly preceding `b`
(table `C[b]`, `main.tex:84`). -/
def countLess (R : List α) (b : α) : ℕ :=
  ((Finset.univ : Finset (Fin (R.length + 1))).filter
    (fun j ↦ bwt R j ≠ ⊥ ∧ bwt R j < WithBot.some b)).card

theorem countLess_le (R : List α) (b : α) : countLess R b ≤ R.length + 1 := by
  unfold countLess
  calc _ ≤ (Finset.univ : Finset (Fin (R.length + 1))).card := Finset.card_filter_le _ _
    _ = R.length + 1 := by simp

theorem occPrefix_eq_card_filter (R : List α) (b : α) (m : ℕ) :
    occPrefix R b m =
      ((Finset.univ : Finset (Fin (R.length + 1))).filter
        (fun j ↦ j.val < m ∧ bwt R j = WithBot.some b)).card := by rfl

/-- `C[b]` equals the exclusive prefix sum of the last row of `Occ` (`main.tex:84`). -/
theorem countLess_eq_sum_occ_last [Fintype α] (R : List α) (b : α) :
    countLess R b =
      ∑ a ∈ (Finset.univ : Finset α).filter (· < b),
        occ R a ⟨R.length, Nat.lt_succ_self _⟩ := by
  unfold countLess occ occPrefix
  classical
  rw [← Finset.card_biUnion]
  · congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    cases hbj : bwt R j with
    | bot => simp
    | coe a =>
      simp only [ne_eq, WithBot.coe_ne_bot, not_false_eq_true, WithBot.coe_lt_coe, true_and,
        WithBot.coe_inj, j.isLt]
      constructor
      · intro hab; exact ⟨a, hab, rfl⟩
      · rintro ⟨a', ha'b, rfl⟩; exact ha'b
  · intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact hne (WithBot.coe_injective (hj₁.2.symm.trans hj₂.2))

/-- The bijection `j ↦ SA⁻¹(predPos(SA j))` underlying the LF-mapping `Ψ⁻¹`. -/
def lfPerm (R : List α) : Equiv.Perm (Fin (R.length + 1)) :=
  (suffixArray R).trans ((predPosEquiv R.length).trans (suffixArray R).symm)

theorem suffixArray_lfPerm (R : List α) (i : Fin (R.length + 1)) :
    suffixArray R (lfPerm R i) = predPos (suffixArray R i) := by
  simp [lfPerm, predPosEquiv]

theorem bwmFirstChar_lfPerm (R : List α) (i : Fin (R.length + 1)) :
    bwmFirstChar R (lfPerm R i) = bwt R i := by
  simp only [bwmFirstChar_eq, bwt_eq_appendSentinel_predPos, suffixArray_lfPerm]

theorem bwmRow_lfPerm_getElem_succ (R : List α) (i : Fin (R.length + 1)) {t : ℕ}
    (ht : t < R.length) :
    (bwmRow R (lfPerm R i))[t + 1]'(by rw [bwmRow, rotation_length]; omega) =
      (bwmRow R i)[t]'(by rw [bwmRow, rotation_length]; omega) := by
  change (rotation R (suffixArray R (lfPerm R i)))[t + 1]'(by rw [rotation_length]; omega) =
    (rotation R (suffixArray R i))[t]'(by rw [rotation_length]; omega)
  rw [rotation_getElem R _ (by omega), rotation_getElem R _ (by omega)]
  have hmod : ((suffixArray R (lfPerm R i)).val + (t + 1)) % (R.length + 1) =
      ((suffixArray R i).val + t) % (R.length + 1) := by
    rw [suffixArray_lfPerm]
    unfold predPos
    split_ifs with h
    · have h1 : (suffixArray R i).val - 1 + (t + 1) = (suffixArray R i).val + t := by omega
      rw [h1]
    · have hzero : (suffixArray R i).val = 0 := by omega
      have h1 : R.length + (t + 1) = (R.length + 1) + t := by omega
      rw [hzero, zero_add, h1, Nat.add_mod_left]
  simp only [hmod]

/-- Order preservation of `lfPerm` on rows sharing the same `BWT` character. -/
theorem lfPerm_lt_iff_of_bwt_eq (R : List α) {i j : Fin (R.length + 1)}
    (hb : bwt R i = bwt R j) :
    lfPerm R i < lfPerm R j ↔ i < j := by
  have hiff : ∀ u v : Fin (R.length + 1), bwt R u = bwt R v → u < v →
      lfPerm R u < lfPerm R v := by
    intro u v huv hlt
    have hrow : bwmRow R u < bwmRow R v := bwm_strictMono R hlt
    have hfirst_eq : bwmFirstChar R (lfPerm R u) = bwmFirstChar R (lfPerm R v) := by
      rw [bwmFirstChar_lfPerm, bwmFirstChar_lfPerm, huv]
    have hex : ∃ t, ∃ ht : t < R.length,
        (bwmRow R u)[t]'(by rw [bwmRow, rotation_length]; omega) ≠
        (bwmRow R v)[t]'(by rw [bwmRow, rotation_length]; omega) := by
      by_contra hall
      push Not at hall
      have heq_row : bwmRow R u = bwmRow R v := by
        apply List.ext_getElem (by simp [bwmRow])
        intro t ht1 _
        rw [bwmRow, rotation_length] at ht1
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ht1) with htlt | rfl
        · exact hall t htlt
        · exact huv
      exact ne_of_lt hrow heq_row
    classical
    let t := Nat.find hex
    obtain ⟨ht_lt, ht_ne⟩ := Nat.find_spec hex
    have ht_eq : ∀ s, (hs : s < t) →
        (bwmRow R u)[s]'(by rw [bwmRow, rotation_length]; omega) =
        (bwmRow R v)[s]'(by rw [bwmRow, rotation_length]; omega) := by
      intro s hs
      by_contra h
      exact Nat.find_min hex hs ⟨lt_trans hs ht_lt, h⟩
    have ht_lt_val : (bwmRow R u)[t]'(by rw [bwmRow, rotation_length]; omega) <
        (bwmRow R v)[t]'(by rw [bwmRow, rotation_length]; omega) := by
      rcases lt_or_gt_of_ne ht_ne with h1 | h2
      · exact h1
      · exfalso
        have hgt : bwmRow R v < bwmRow R u :=
          list_lt_of_first_diff
            (by rw [bwmRow, rotation_length]; omega)
            (by rw [bwmRow, rotation_length]; omega)
            (fun s hs ↦ (ht_eq s hs).symm) h2
        exact lt_asymm hrow hgt
    have hlf_row : bwmRow R (lfPerm R u) < bwmRow R (lfPerm R v) := by
      apply list_lt_of_first_diff (t := t + 1)
        (by rw [bwmRow, rotation_length]; omega)
        (by rw [bwmRow, rotation_length]; omega)
      · intro s hs
        cases s with
        | zero => exact hfirst_eq
        | succ s' =>
          rw [bwmRow_lfPerm_getElem_succ R u (by omega), bwmRow_lfPerm_getElem_succ R v (by omega)]
          exact ht_eq s' (Nat.lt_of_succ_lt_succ hs)
      · rw [bwmRow_lfPerm_getElem_succ R u ht_lt, bwmRow_lfPerm_getElem_succ R v ht_lt]
        exact ht_lt_val
    by_contra hge
    have hle := (bwm_strictMono R).monotone (le_of_not_gt hge)
    exact not_lt_of_ge hle hlf_row
  constructor
  · intro hlf
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hlt
    · exact absurd hlf (lt_irrefl _)
    · exact absurd (hiff j i hb.symm hgt) (lt_asymm hlf)
  · exact hiff i j hb

private theorem card_firstChar_lt (R : List α) (b : α) :
    (Finset.univ.filter
      (fun x : Fin (R.length + 1) ↦ bwmFirstChar R x < WithBot.some b)).card =
      countLess R b + 1 := by
  have hbij : Finset.univ.filter
      (fun x : Fin (R.length + 1) ↦ bwmFirstChar R x < WithBot.some b) =
      (Finset.univ.filter (fun u : Fin (R.length + 1) ↦
        bwt R u < WithBot.some b)).map (lfPerm R).toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · intro hx
      refine ⟨(lfPerm R).symm x, ?_, (lfPerm R).apply_symm_apply x⟩
      rw [← bwmFirstChar_lfPerm, (lfPerm R).apply_symm_apply]; exact hx
    · rintro ⟨u, hu, rfl⟩; rw [bwmFirstChar_lfPerm]; exact hu
  rw [hbij, Finset.card_map]
  have hsplit : Finset.univ.filter (fun u : Fin (R.length + 1) ↦ bwt R u < WithBot.some b) =
      insert (primary R) (Finset.univ.filter (fun u : Fin (R.length + 1) ↦
        bwt R u ≠ ⊥ ∧ bwt R u < WithBot.some b)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    cases hbu : bwt R u with
    | bot => simp [(bwt_eq_bot_iff R u).1 hbu]
    | coe a =>
      have hne : u ≠ primary R := fun h ↦
        WithBot.coe_ne_bot (hbu.symm.trans ((bwt_eq_bot_iff R u).2 h))
      simp [hne]
  rw [hsplit, Finset.card_insert_of_notMem]
  · unfold countLess; omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro hne
    exact absurd ((bwt_eq_bot_iff R (primary R)).2 rfl) hne

private theorem card_firstChar_le (R : List α) (b : α) :
    (Finset.univ.filter
      (fun x : Fin (R.length + 1) ↦ bwmFirstChar R x ≤ WithBot.some b)).card =
      countLess R b + 1 + occPrefix R b (R.length + 1) := by
  have hunion : Finset.univ.filter
      (fun x : Fin (R.length + 1) ↦ bwmFirstChar R x ≤ WithBot.some b) =
      Finset.univ.filter (fun x : Fin (R.length + 1) ↦ bwmFirstChar R x < WithBot.some b) ∪
      Finset.univ.filter (fun x : Fin (R.length + 1) ↦ bwmFirstChar R x = WithBot.some b) := by
    ext x; simp [le_iff_lt_or_eq]
  have hdisj : Disjoint
      (Finset.univ.filter (fun x : Fin (R.length + 1) ↦ bwmFirstChar R x < WithBot.some b))
      (Finset.univ.filter (fun x : Fin (R.length + 1) ↦ bwmFirstChar R x = WithBot.some b)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact ne_of_lt hx1 hx2
  rw [hunion, Finset.card_union_of_disjoint hdisj, card_firstChar_lt]
  congr 1
  have hbij : Finset.univ.filter
      (fun x : Fin (R.length + 1) ↦ bwmFirstChar R x = WithBot.some b) =
      (Finset.univ.filter (fun u : Fin (R.length + 1) ↦
        u.val < R.length + 1 ∧ bwt R u = WithBot.some b)).map (lfPerm R).toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · intro hx
      refine ⟨(lfPerm R).symm x, ⟨((lfPerm R).symm x).isLt, ?_⟩, (lfPerm R).apply_symm_apply x⟩
      rw [← bwmFirstChar_lfPerm, (lfPerm R).apply_symm_apply]; exact hx
    · rintro ⟨u, ⟨_, hu⟩, rfl⟩; rw [bwmFirstChar_lfPerm]; exact hu
  rw [hbij, Finset.card_map]
  rfl

private theorem card_fin_lt {n : ℕ} (r : Fin n) :
    (Finset.univ.filter (fun x : Fin n ↦ x < r)).card = r.val := by
  have h : (Finset.univ.filter (fun x : Fin n ↦ x < r)).card =
      (Finset.univ : Finset (Fin r.val)).card := by
    apply Finset.card_bij
      (fun x hx ↦ ⟨x.val, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hx⟩)
    · intro _ _; simp
    · intro x₁ _ x₂ _ heq
      exact Fin.ext (Fin.mk.inj heq)
    · intro y _
      refine ⟨⟨y.val, lt_trans y.isLt r.isLt⟩, ?_, by ext; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Fin.mk_lt_mk.2 y.isLt
  simpa using h

private theorem card_fin_le {n : ℕ} (r : Fin n) :
    (Finset.univ.filter (fun x : Fin n ↦ x ≤ r)).card = r.val + 1 := by
  have hset : Finset.univ.filter (fun x : Fin n ↦ x ≤ r) =
      insert r (Finset.univ.filter (fun x : Fin n ↦ x < r)) := by
    ext x
    simp [le_iff_lt_or_eq, or_comm]
  rw [hset, Finset.card_insert_of_notMem (by simp), card_fin_lt]

/-- Exact rank formula for `lfPerm`: when `BWT[i] = b`, `(lfPerm R i).val = C[b] + Occ(b, i)`
(`eqISA`, `main.tex:130-132`). -/
theorem lfPerm_val_eq_countLess_add_occ (R : List α) {i : Fin (R.length + 1)} {b : α}
    (hb : bwt R i = WithBot.some b) :
    (lfPerm R i).val = countLess R b + occ R b i := by
  let r := lfPerm R i
  have hr_first : bwmFirstChar R r = WithBot.some b := by
    simpa [r] using (bwmFirstChar_lfPerm R i).trans hb
  have hcard_lt : (Finset.univ.filter (fun x : Fin (R.length + 1) ↦ x < r)).card = r.val :=
    card_fin_lt r
  let S_lt := Finset.univ.filter (fun x : Fin (R.length + 1) ↦ bwmFirstChar R x < WithBot.some b)
  let S_eq := Finset.univ.filter
    (fun x : Fin (R.length + 1) ↦ bwmFirstChar R x = WithBot.some b ∧ x < r)
  have hpart : Finset.univ.filter (fun x : Fin (R.length + 1) ↦ x < r) = S_lt ∪ S_eq := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S_lt, S_eq]
    constructor
    · intro hxr
      have hle : bwmFirstChar R x ≤ WithBot.some b :=
        hr_first ▸ bwmFirstChar_monotone R (le_of_lt hxr)
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, hxr⟩
    · rintro (hlt | ⟨_, hxr⟩)
      · by_contra hge
        have hle := bwmFirstChar_monotone R (le_of_not_gt hge)
        rw [hr_first] at hle
        exact not_lt_of_ge hle hlt
      · exact hxr
  have hdisj : Disjoint S_lt S_eq := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S_lt, S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact ne_of_lt hx1 hx2.1
  have hS_eq_card : S_eq.card = occPrefix R b i.val := by
    have hbij : S_eq = (Finset.univ.filter (fun j : Fin (R.length + 1) ↦
        j.val < i.val ∧ bwt R j = WithBot.some b)).map (lfPerm R).toEmbedding := by
      ext x
      simp only [S_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨hx1, hx2⟩
        let j := (lfPerm R).symm x
        have hj_bwt : bwt R j = WithBot.some b := by
          rw [← bwmFirstChar_lfPerm, Equiv.apply_symm_apply]; exact hx1
        have hji : j < i := (lfPerm_lt_iff_of_bwt_eq R (hj_bwt.trans hb.symm)).1 (by
          simpa [j, r] using hx2)
        exact ⟨j, ⟨hji, hj_bwt⟩, Equiv.apply_symm_apply _ _⟩
      · rintro ⟨j, ⟨hji, hjb⟩, rfl⟩
        refine ⟨by rw [bwmFirstChar_lfPerm]; exact hjb, ?_⟩
        exact (lfPerm_lt_iff_of_bwt_eq R (hjb.trans hb.symm)).2 hji
    rw [hbij, Finset.card_map]
    rfl
  rw [← hcard_lt, hpart, Finset.card_union_of_disjoint hdisj, card_firstChar_lt, hS_eq_card,
    occ_eq_occPrefix_add_one R b i hb]
  omega

/-- The inverse suffix array / LF-mapping `Ψ⁻¹` (`eqISA`, `main.tex:130-132`): maps row `i` with
`BWT[i] = b` to `C[b] + Occ(b, i)` and maps the sentinel row `primary R` to row `0`. -/
def psiInv (R : List α) (i : Fin (R.length + 1)) : Fin (R.length + 1) :=
  lfPerm R i

/-- Equation `eqISA` (`main.tex:130-132`): for every row `i` with `BWT[i] = b ∈ Σ`,
`Ψ⁻¹(i) = C[b] + Occ(b, i)`. -/
theorem psiInv_val_eq (R : List α) {i : Fin (R.length + 1)} {b : α}
    (hb : bwt R i = WithBot.some b) :
    (psiInv R i).val = countLess R b + occ R b i :=
  lfPerm_val_eq_countLess_add_occ R hb

theorem psiInv_primary (R : List α) :
    psiInv R (primary R) = ⟨0, Nat.succ_pos _⟩ := by
  apply (suffixArray R).injective
  rw [psiInv, suffixArray_lfPerm]
  apply Fin.ext
  rw [suffixArray_zero]
  simp [predPos, suffixArray_primary]

/-- `Ψ⁻¹` is a bijection on the `R.length + 1` rows of the FM-index. -/
theorem psiInv_bijective (R : List α) : Function.Bijective (psiInv R) :=
  (lfPerm R).bijective

/-- One step of `Ψ⁻¹` decrements `SA[i]` by 1 whenever `SA[i] > 0`. -/
theorem sa_psiInv_add_one (R : List α) {i : Fin (R.length + 1)}
    (hpos : 0 < (suffixArray R i).val) :
    (suffixArray R (psiInv R i)).val + 1 = (suffixArray R i).val := by
  rw [psiInv, suffixArray_lfPerm]
  simp only [predPos, hpos, ↓reduceDIte]
  omega

/-- Equation `eqSAM` (`main.tex:133-135`): for `j ≤ SA[k]`,
`SA[k] = SA[(Ψ⁻¹)^j(k)] + j`. -/
theorem sa_eq_sa_iterate_psiInv_add (R : List α) (k : Fin (R.length + 1)) :
    ∀ j : ℕ, j ≤ (suffixArray R k).val →
      (suffixArray R k).val = (suffixArray R ((psiInv R)^[j] k)).val + j
  | 0, _ => by simp
  | j + 1, hj => by
    have ih := sa_eq_sa_iterate_psiInv_add R k j (Nat.le_of_succ_le hj)
    have hpos : 0 < (suffixArray R ((psiInv R)^[j] k)).val := by omega
    have hstep := sa_psiInv_add_one R hpos
    rw [Function.iterate_succ_apply']
    omega

/-- Modular form of `eqSAM` valid for all `j : ℕ`, including steps wrapping past `SA = 0`. -/
theorem sa_eq_sa_iterate_psiInv_add_mod (R : List α) (k : Fin (R.length + 1)) :
    ∀ j : ℕ, (suffixArray R k).val =
      ((suffixArray R ((psiInv R)^[j] k)).val + j) % (R.length + 1)
  | 0 => by
    simp [Nat.mod_eq_of_lt (suffixArray R k).isLt]
  | j + 1 => by
    have ih := sa_eq_sa_iterate_psiInv_add_mod R k j
    rw [Function.iterate_succ_apply']
    let r := (psiInv R)^[j] k
    by_cases hpos : 0 < (suffixArray R r).val
    · have hstep := sa_psiInv_add_one R hpos
      have : (suffixArray R (psiInv R r)).val + (j + 1) = (suffixArray R r).val + j := by omega
      rw [this]
      exact ih
    · have hzero : (suffixArray R r).val = 0 := by omega
      have hrp : r = primary R := by
        apply (suffixArray R).injective
        exact Fin.ext (by simp [hzero])
      have hnext : (suffixArray R (psiInv R r)).val = R.length := by
        rw [hrp, psiInv_primary, suffixArray_zero]
      rw [ih, hzero, hnext]
      have h1 : R.length + (j + 1) = (R.length + 1) + j := by omega
      rw [h1, Nat.add_mod_left, zero_add]

/-- Sampled suffix array recovery (`main.tex:129-136`): given sampling stride `s > 0` (such as
`s = 32`), iterate `Ψ⁻¹` at most `R.length` times until hitting either a sampled index (`s ∣ r.val`)
or the sentinel row `primary R` (where `SA = 0`), then add the step count `j`. -/
def sampledSARecoverAux (R : List α) (s : ℕ) :
    ℕ → Fin (R.length + 1) → ℕ → ℕ
  | 0, r, j => (suffixArray R r).val + j
  | fuel + 1, r, j =>
    if r.val % s = 0 then (suffixArray R r).val + j
    else if r = primary R then j
    else sampledSARecoverAux R s fuel (psiInv R r) (j + 1)

/-- Recover `SA[k]` using only sampled entries at multiples of `s` (e.g. `s = 32`, `main.tex:129`).
-/
def sampledSARecover (R : List α) (s : ℕ) (k : Fin (R.length + 1)) : ℕ :=
  sampledSARecoverAux R s R.length k 0

private theorem sampledSARecoverAux_eq (R : List α) (s : ℕ) :
    ∀ fuel (r : Fin (R.length + 1)) (j : ℕ),
      (suffixArray R r).val ≤ fuel →
      sampledSARecoverAux R s fuel r j = (suffixArray R r).val + j
  | 0, r, j, _ => by
    simp [sampledSARecoverAux]
  | fuel + 1, r, j, hle => by
    unfold sampledSARecoverAux
    split_ifs with h1 h2
    · rfl
    · subst h2; simp [suffixArray_primary]
    · have hpos : 0 < (suffixArray R r).val := by
        by_contra h0
        have hz : (suffixArray R r).val = 0 := by omega
        exact h2 ((suffixArray R).injective (Fin.ext (by simp [hz])))
      have hstep := sa_psiInv_add_one R hpos
      have hle' : (suffixArray R (psiInv R r)).val ≤ fuel := by omega
      rw [sampledSARecoverAux_eq R s fuel (psiInv R r) (j + 1) hle']
      omega

/-- Sampled suffix array recovery (`main.tex:129-136`) reconstructs `SA[k]` exactly for every
stride `s` (in particular `s = 32`) and every row `k`. -/
theorem sampledSARecover_eq (R : List α) (s : ℕ) (k : Fin (R.length + 1)) :
    sampledSARecover R s k = (suffixArray R k).val := by
  unfold sampledSARecover
  have hle : (suffixArray R k).val ≤ R.length := Nat.lt_succ_iff.1 (suffixArray R k).isLt
  simpa using sampledSARecoverAux_eq R s R.length k 0 hle

/-- Every row `k` reaches a multiple of `s` (`s ∣ r.val`, in fact row `0`) within at most
`R.length` applications of `Ψ⁻¹` (`main.tex:136`). -/
theorem exists_iterate_psiInv_dvd (R : List α) (s : ℕ) (k : Fin (R.length + 1)) :
    ∃ j ≤ R.length, s ∣ ((psiInv R)^[j] k).val := by
  by_cases h0 : k = ⟨0, Nat.succ_pos _⟩
  · refine ⟨0, Nat.zero_le _, ?_⟩
    simp [h0]
  · refine ⟨(suffixArray R k).val + 1, ?_, ?_⟩
    · have hne : (suffixArray R k).val ≠ R.length := by
        intro heq
        exact h0 ((suffixArray R).injective (Fin.ext (by rw [heq, suffixArray_zero])))
      have := (suffixArray R k).isLt
      omega
    · have hj := sa_eq_sa_iterate_psiInv_add R k (suffixArray R k).val le_rfl
      have hrp : (psiInv R)^[(suffixArray R k).val] k = primary R := by
        apply (suffixArray R).injective
        apply Fin.ext
        simp only [suffixArray_primary]
        omega
      rw [Function.iterate_succ_apply', hrp, psiInv_primary]
      simp

/-! ### Backward Exact Match (Listing 1, `main.tex:86-102`) -/

/-- One backward search step extending interval `(k, l)` by prepending character `b`
(Listing 1, `main.tex:96-97`). -/
def backwardStep (R : List α) (b : α) (k l : ℕ) : ℕ × ℕ :=
  (countLess R b + occPrefix R b k + 1, countLess R b + occPrefix R b (l + 1))

theorem backwardStep_eq (R : List α) (b : α) (k l : ℕ) :
    backwardStep R b k l =
      (countLess R b + occPrefix R b k + 1, countLess R b + occPrefix R b (l + 1)) := by rfl

/-- Predicate asserting that closed interval `(k, l)` is the exact set of `BWM(R)` rows whose
suffix starts with `W` (`main.tex:85-102`). -/
def IsExactInterval (R : List α) (W : List α) (k l : ℕ) : Prop :=
  ∀ r : Fin (R.length + 1),
    (k ≤ r.val ∧ r.val ≤ l) ↔ W.map WithBot.some <+: suffix R (suffixArray R r)

theorem isExactInterval_iff (R : List α) (W : List α) (k l : ℕ) :
    IsExactInterval R W k l ↔
      ∀ r : Fin (R.length + 1),
        (k ≤ r.val ∧ r.val ≤ l) ↔ W.map WithBot.some <+: suffix R (suffixArray R r) := by
  rfl

theorem isExactInterval_nil (R : List α) : IsExactInterval R [] 0 R.length := by
  intro r
  simp [Nat.lt_succ_iff.1 r.isLt]

private theorem prefix_cons_suffix_iff (R : List α) (b : α) (W : List α)
    (r : Fin (R.length + 1)) :
    (b :: W).map WithBot.some <+: suffix R (suffixArray R r) ↔
      bwmFirstChar R r = WithBot.some b ∧
        W.map WithBot.some <+: suffix R (suffixArray R ((lfPerm R).symm r)) := by
  have hdrop_of_first : bwmFirstChar R r = WithBot.some b →
      suffix R (suffixArray R r) =
        WithBot.some b :: suffix R (suffixArray R ((lfPerm R).symm r)) := by
    intro hfirst
    have hlt : (suffixArray R r).val < R.length := by
      by_contra hge
      have heq : (suffixArray R r).val = R.length := by have := (suffixArray R r).isLt; omega
      rw [bwmFirstChar_eq] at hfirst
      simp only [heq, appendSentinel_getElem_last] at hfirst
      exact WithBot.bot_ne_coe hfirst
    have hsucc : (suffixArray R ((lfPerm R).symm r)).val = (suffixArray R r).val + 1 := by
      have h1 : suffixArray R ((lfPerm R).symm r) = succPos (suffixArray R r) := by
        simp [lfPerm, predPosEquiv]
      rw [h1]
      simp [succPos, hlt]
    unfold suffix
    rw [hsucc]
    rw [List.drop_eq_getElem_cons (by rw [appendSentinel_length]; omega)]
    congr 1
    rw [← bwmFirstChar_eq]
    exact hfirst
  constructor
  · intro hpref
    have hfirst : bwmFirstChar R r = WithBot.some b := by
      rcases hpref with ⟨t, ht⟩
      have hpos : 0 < R.length + 1 - (suffixArray R r).val := by
        have := (suffixArray R r).isLt; omega
      have h0 : (suffix R (suffixArray R r))[0]'(by rw [suffix_length]; exact hpos) =
          WithBot.some b := by
        simp [← ht]
      rw [suffix_getElem R (suffixArray R r) hpos] at h0
      rw [bwmFirstChar_eq]
      simpa using h0
    refine ⟨hfirst, ?_⟩
    rw [hdrop_of_first hfirst, List.map_cons, List.cons_prefix_cons] at hpref
    exact hpref.2
  · rintro ⟨hfirst, hpref⟩
    rw [hdrop_of_first hfirst, List.map_cons, List.cons_prefix_cons]
    exact ⟨rfl, hpref⟩

/-- Fundamental invariant of `backwardStep` (Listing 1, `main.tex:96-97`): if `(k, l)` is the exact
`BWM(R)` interval for `W`, then `backwardStep R b k l` is the exact `BWM(R)` interval for
`b :: W`. -/
theorem backwardStep_spec (R : List α) (b : α) (W : List α) {k l : ℕ}
    (hkl : IsExactInterval R W k l) :
    IsExactInterval R (b :: W) (backwardStep R b k l).1 (backwardStep R b k l).2 := by
  intro r
  unfold backwardStep
  dsimp only
  rw [prefix_cons_suffix_iff, ← hkl ((lfPerm R).symm r)]
  let j := (lfPerm R).symm r
  have hrj : r = lfPerm R j := ((lfPerm R).apply_symm_apply r).symm
  have hfirst_iff : bwmFirstChar R r = WithBot.some b ↔ bwt R j = WithBot.some b := by
    rw [hrj, bwmFirstChar_lfPerm]
  rw [hfirst_iff]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hrbwt : bwt R j = WithBot.some b := by
      have hfirst : bwmFirstChar R r = WithBot.some b := by
        rcases lt_trichotomy (bwmFirstChar R r) (WithBot.some b) with hlt | heq | hgt
        · exfalso
          have hsub : Finset.univ.filter (fun x : Fin (R.length + 1) ↦ x ≤ r) ⊆
              Finset.univ.filter
                (fun x : Fin (R.length + 1) ↦ bwmFirstChar R x < WithBot.some b) := by
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact lt_of_le_of_lt (bwmFirstChar_monotone R hx) hlt
          have hcard := Finset.card_le_card hsub
          rw [card_fin_le, card_firstChar_lt] at hcard
          omega
        · exact heq
        · exfalso
          have hsub : Finset.univ.filter
              (fun x : Fin (R.length + 1) ↦ bwmFirstChar R x ≤ WithBot.some b) ⊆
              Finset.univ.filter (fun x : Fin (R.length + 1) ↦ x < r) := by
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            by_contra hge
            exact not_lt_of_ge hx
              (lt_of_lt_of_le hgt (bwmFirstChar_monotone R (le_of_not_gt hge)))
          have hcard := Finset.card_le_card hsub
          rw [card_fin_lt, card_firstChar_le] at hcard
          have hocc_le : occPrefix R b (l + 1) ≤ occPrefix R b (R.length + 1) := by
            by_cases hl : l + 1 ≤ R.length + 1
            · exact occPrefix_monotone R b hl
            · rw [occPrefix_eq_of_ge R b (by omega)]
          omega
      exact hfirst_iff.1 hfirst
    have hrval : r.val = countLess R b + occPrefix R b j.val + 1 := by
      rw [hrj, lfPerm_val_eq_countLess_add_occ R hrbwt, occ_eq_occPrefix_add_one R b j hrbwt]
      omega
    refine ⟨hrbwt, ?_, ?_⟩
    · by_contra hlt
      have hjk : j.val + 1 ≤ k := by omega
      have hmono := occPrefix_monotone R b hjk
      rw [occPrefix_succ] at hmono
      simp only [hrbwt, ↓reduceIte] at hmono
      omega
    · by_contra hgt
      have hlj : l + 1 ≤ j.val := by omega
      have hmono := occPrefix_monotone R b hlj
      omega
  · rintro ⟨hrbwt, hkj, hjl⟩
    have hkj' : k ≤ j.val := hkj
    have hjl' : j.val ≤ l := hjl
    have hrval : r.val = countLess R b + occPrefix R b j.val + 1 := by
      rw [hrj, lfPerm_val_eq_countLess_add_occ R hrbwt, occ_eq_occPrefix_add_one R b j hrbwt]
      omega
    rw [hrval]
    constructor
    · have hmono := occPrefix_monotone R b hkj'
      omega
    · have hmono := occPrefix_monotone R b (show j.val + 1 ≤ l + 1 by omega)
      rw [occPrefix_succ] at hmono
      simp only [hrbwt, ↓reduceIte] at hmono
      omega

/-- Backward exact match recursion (`ExactRecur`, Listing 1, `main.tex:91-99`), processing pattern
`W` right-to-left from index `W.length - 1` down to `0`. -/
def exactRecur (R : List α) : List α → ℕ → ℕ → ℕ × ℕ
  | [], k, l => (k, l)
  | b :: W, k, l =>
    let p := exactRecur R W k l
    backwardStep R b p.1 p.2

/-- Exact specification of `ExactRecur` (Listing 1, `main.tex:91-99`): starting from
`(0, R.length)`, `exactRecur R W 0 R.length` produces the exact closed `BWM(R)` interval of all
suffixes beginning with `W`. -/
theorem exactRecur_spec (R : List α) (W : List α) :
    IsExactInterval R W (exactRecur R W 0 R.length).1 (exactRecur R W 0 R.length).2 := by
  induction W with
  | nil => exact isExactInterval_nil R
  | cons b W ih =>
    simpa [exactRecur] using backwardStep_spec R b W ih

/-- Mapping the final `ExactRecur` interval back through `SA(R)` recovers the exact set of
starting positions of `W` in `R` (`main.tex:102`). -/
theorem exactRecur_matches_positions (R : List α) (W : List α) (r : Fin (R.length + 1)) :
    ((exactRecur R W 0 R.length).1 ≤ r.val ∧ r.val ≤ (exactRecur R W 0 R.length).2) ↔
      W <+: R.drop (suffixArray R r).val := by
  rw [exactRecur_spec R W r, suffix_eq_map_drop_append_bot]
  let suf := R.drop (suffixArray R r).val
  change W.map WithBot.some <+: suf.map WithBot.some ++ [⊥] ↔ W <+: suf
  constructor
  · intro ⟨t, ht⟩
    have hlen : W.length ≤ suf.length := by
      by_contra hgt
      have hidx : suf.length < W.length := by omega
      have h1 := congrArg (fun l : List (WithBot α) ↦ l[suf.length]?) ht
      have hl : (W.map WithBot.some ++ t)[suf.length]? =
          some (WithBot.some (W[suf.length]'hidx)) := by
        rw [List.getElem?_append_left (by simp [hidx]), List.getElem?_map,
          List.getElem?_eq_getElem hidx, Option.map_some]
      have hr : (suf.map WithBot.some ++ [⊥])[suf.length]? = some (⊥ : WithBot α) := by
        rw [List.getElem?_append_right (by simp)]
        simp
      rw [hl, hr] at h1
      exact WithBot.coe_ne_bot (Option.some.inj h1)
    have htake := congrArg (List.take W.length) ht
    have htl : (W.map WithBot.some ++ t).take W.length = W.map WithBot.some := by
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    have htr : (suf.map WithBot.some ++ [⊥]).take W.length =
        (suf.take W.length).map WithBot.some := by
      rw [List.take_append_of_le_length (by simp [hlen]), List.map_take]
    rw [htl, htr] at htake
    have hpre : W = suf.take W.length :=
      List.map_injective_iff.2 WithBot.coe_injective htake
    exact ⟨suf.drop W.length, by
      have htd := List.take_append_drop W.length suf
      rwa [← hpre] at htd⟩
  · rintro ⟨t, ht⟩
    exact ⟨t.map WithBot.some ++ [⊥], by
      rw [← List.append_assoc, ← List.map_append, ht]⟩

/-- Repaired closed initial interval `[C[b] + 1, C[b] + count(b)]` for single character `b`
(cf. `eqInit`, `main.tex:86-88`, which writes `{C[b], C[b+1]}`). -/
def initialInterval (R : List α) (b : α) : ℕ × ℕ :=
  (countLess R b + 1, countLess R b + occ R b ⟨R.length, Nat.lt_succ_self _⟩)

theorem initialInterval_eq_exactRecur_singleton (R : List α) (b : α) :
    initialInterval R b = exactRecur R [b] 0 R.length := by
  simp [initialInterval, exactRecur, backwardStep, occ]

/-- The closed interval `initialInterval R b = (C[b] + 1, C[b] + count(b))` is the exact `BWM(R)`
interval of rows starting with `b`. -/
theorem initialInterval_spec (R : List α) (b : α) :
    IsExactInterval R [b] (initialInterval R b).1 (initialInterval R b).2 := by
  rw [initialInterval_eq_exactRecur_singleton]
  exact exactRecur_spec R [b]

/-- Empty intervals (`k > l`) are preserved by `backwardStep`. -/
theorem backwardStep_empty_of_gt (R : List α) (b : α) {k l : ℕ} (hgt : l < k) :
    (backwardStep R b k l).2 < (backwardStep R b k l).1 := by
  unfold backwardStep
  dsimp only
  have hmono : occPrefix R b (l + 1) ≤ occPrefix R b k := occPrefix_monotone R b hgt
  omega

end GeneralFMIndex

end Papers.arxiv_1811_06127

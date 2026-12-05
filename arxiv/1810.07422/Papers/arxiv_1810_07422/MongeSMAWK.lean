module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Gawrychowski, Florin Manea, Radosław
   Serafin, "Fast and Longest Rollercoasters", arXiv:1810.07422,
   https://arxiv.org/abs/1810.07422. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_07422.MongeDefs
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Oracle-Parameterized SMAWK, Lemma 4, and Corollary 1

This module formalizes Section 4's oracle-parameterized **SMAWK** algorithm and staircase maxima
results (`main.tex:537-549`) of Gawrychowski, Manea, and Serafin, "Fast and Longest Rollercoasters"
(`arXiv:1810.07422`):
1. Full oracle-parameterized **SMAWK** (`smawk`, `TimeM ℕ`) in $O((m + n)(c + 1))$ ticks for a
   $c$-cost entry oracle, plus the blank-ordering embedding turning any partial reverse falling
   staircase totally monotone matrix into a full totally monotone matrix.
2. **Lemma 4** (`\label{lem:ak}`, `main.tex:538-541`) and **Corollary 1** (`\label{cor:am}`,
   `main.tex:545-548`): all row maxima of a reverse falling staircase totally monotone matrix and
   all column maxima of a falling staircase anti-Monge matrix in $O((m + n)(c + 1))$ time.

## Main definitions

* `Papers.arxiv_1810_07422.IsRightmostArgmax`: unique rightmost argmax column of a row.
* `Papers.arxiv_1810_07422.smawkReduce`, `smawk`: oracle-parameterized SMAWK algorithm.
* `Papers.arxiv_1810_07422.revFallingStaircaseRowMaxima`,
  `fallingStaircaseColMaxima`: Lemma 4 and Corollary 1 algorithms.

## Main results

* `Papers.arxiv_1810_07422.smawk_spec`: correctness and $O((m + n)(c + 1))$ time bound for SMAWK.
* `Papers.arxiv_1810_07422.revFallingStaircase_rowMaxima_spec` (**Lemma 4**).
* `Papers.arxiv_1810_07422.fallingStaircase_colMaxima_spec` (**Corollary 1**).
-/

public section

namespace Papers.arxiv_1810_07422

open Cslib.Algorithms.Lean (TimeM)

section RevStaircaseEmbedding

variable {γ : Type*} [LinearOrder γ]

private inductive ExtEntry (γ : Type*) where
  | blank (col : ℕ)
  | val (x : γ)
  deriving DecidableEq

private def extEntryLE (a b : ExtEntry γ) : Prop :=
  match a, b with
  | .blank c₁, .blank c₂ => c₂ ≤ c₁
  | .blank _, .val _ => True
  | .val _, .blank _ => False
  | .val x, .val y => x ≤ y

private def extEntryLT (a b : ExtEntry γ) : Prop :=
  match a, b with
  | .blank c₁, .blank c₂ => c₂ < c₁
  | .blank _, .val _ => True
  | .val _, .blank _ => False
  | .val x, .val y => x < y

private instance instDecidableRelExtEntryLE : DecidableRel (extEntryLE (γ := γ)) := by
  intro a b; cases a <;> cases b <;> unfold extEntryLE <;> infer_instance

private instance instDecidableRelExtEntryLT : DecidableRel (extEntryLT (γ := γ)) := by
  intro a b; cases a <;> cases b <;> unfold extEntryLT <;> infer_instance

private instance instLinearOrderExtEntry : LinearOrder (ExtEntry γ) where
  le := extEntryLE
  lt := extEntryLT
  le_refl a := by cases a <;> simp [extEntryLE]
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp only [extEntryLE] at hab hbc ⊢
    · exact le_trans hbc hab
    · exact le_trans hab hbc
  lt_iff_le_not_ge a b := by
    cases a <;> cases b <;> simp only [extEntryLE, extEntryLT, not_true_eq_false,
      not_false_eq_true, and_true, and_false, lt_iff_le_not_ge]
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp only [extEntryLE] at hab hba
    · exact congrArg ExtEntry.blank (le_antisymm hba hab)
    · exact congrArg ExtEntry.val (le_antisymm hab hba)
  le_total a b := by
    cases a <;> cases b <;> simp only [extEntryLE]
    · exact le_total _ _
    · exact .inl trivial
    · exact .inr trivial
    · exact le_total _ _
  toDecidableLE := instDecidableRelExtEntryLE
  toDecidableLT := instDecidableRelExtEntryLT
  toDecidableEq := inferInstance

private def embedRevStaircase {m n : ℕ} (A : Fin m → Fin n → Option γ) (i : Fin m) (k : Fin n) :
    ExtEntry γ :=
  match A i k with
  | some x => ExtEntry.val x
  | none => ExtEntry.blank k.val

private theorem embedRevStaircase_isTotallyMonotone {m n : ℕ} {A : Fin m → Fin n → Option γ}
    (hA : IsRevFallingStaircaseTM A) :
    IsTotallyMonotone (embedRevStaircase A) := by
  rw [isTotallyMonotone_iff]
  intro i j hij k l hkl hle
  unfold embedRevStaircase at hle ⊢
  cases hik : A i k with
  | none =>
    have hil : A i l = none :=
      isRevFallingStaircase_iff.mp (isRevFallingStaircaseTM_iff.mp hA).1 i i le_rfl k l
        (le_of_lt hkl) hik
    rw [hik, hil] at hle
    change l.val ≤ k.val at hle
    have := Fin.lt_def.mp hkl
    omega
  | some a =>
    cases hil : A i l with
    | none =>
      rw [hik, hil] at hle
      exact False.elim hle
    | some b =>
      rw [hik, hil] at hle
      change a ≤ b at hle
      have hjk_ne : A j k ≠ none := fun hnone => by
        have := isRevFallingStaircase_iff.mp (isRevFallingStaircaseTM_iff.mp hA).1 j i
          (le_of_lt hij) k k le_rfl hnone
        rw [hik] at this; cases this
      have hjl_ne : A j l ≠ none := fun hnone => by
        have := isRevFallingStaircase_iff.mp (isRevFallingStaircaseTM_iff.mp hA).1 j i
          (le_of_lt hij) l l le_rfl hnone
        rw [hil] at this; cases this
      cases hjk : A j k with
      | none => exact absurd hjk hjk_ne
      | some c =>
        cases hjl : A j l with
        | none => exact absurd hjl hjl_ne
        | some d =>
          change c ≤ d
          exact (isRevFallingStaircaseTM_iff.mp hA).2 i j hij k l hkl a b c d hik hil hjk hjl hle

end RevStaircaseEmbedding

section SMAWK

variable {γ : Type*} [LinearOrder γ] {m n : ℕ}

/-- `cStar` is the unique rightmost maximum column of row `r` over candidate column list `cols`. -/
def IsRightmostArgmax (A : Fin m → Fin n → γ) (cols : List (Fin n)) (r : Fin m) (cStar : Fin n) :
    Prop :=
  cStar ∈ cols ∧ (∀ c ∈ cols, A r c ≤ A r cStar) ∧ (∀ c ∈ cols, cStar < c → A r c < A r cStar)

/-- Unfolding lemma for `IsRightmostArgmax`. -/
theorem isRightmostArgmax_iff {A : Fin m → Fin n → γ} {cols : List (Fin n)} {r : Fin m}
    {cStar : Fin n} :
    IsRightmostArgmax A cols r cStar ↔
      cStar ∈ cols ∧ (∀ c ∈ cols, A r c ≤ A r cStar) ∧
        (∀ c ∈ cols, cStar < c → A r c < A r cStar) :=
  Iff.rfl

/-- Uniqueness of the rightmost maximum column of a row over `cols`. -/
theorem isRightmostArgmax_unique {A : Fin m → Fin n → γ} {cols : List (Fin n)} {r : Fin m}
    {c₁ c₂ : Fin n} (h1 : IsRightmostArgmax A cols r c₁) (h2 : IsRightmostArgmax A cols r c₂) :
    c₁ = c₂ := by
  rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
  · exact absurd (h1.2.2 c₂ h2.1 hlt) (not_lt_of_ge (h2.2.1 c₁ h1.1))
  · rfl
  · exact absurd (h2.2.2 c₁ h1.1 hgt) (not_lt_of_ge (h1.2.1 c₂ h2.1))

/-- Every row over a non-empty list of candidate columns has a rightmost maximum column. -/
theorem exists_isRightmostArgmax (A : Fin m → Fin n → γ) {cols : List (Fin n)} (hne : cols ≠ [])
    (r : Fin m) : ∃ cStar, IsRightmostArgmax A cols r cStar := by
  induction cols with
  | nil => exact absurd rfl hne
  | cons c cs ih =>
    cases cs with
    | nil =>
      exact ⟨c, by simp, fun x hx => by simp only [List.mem_singleton] at hx; subst x; exact le_rfl,
        fun x hx hlt => by
          simp only [List.mem_singleton] at hx; subst x; exact (lt_irrefl _ hlt).elim⟩
    | cons c' cs' =>
      obtain ⟨cStar, hmem, hmax, hstrict⟩ := ih (by simp)
      by_cases hlt : A r cStar < A r c
      · refine ⟨c, by simp, fun x hx => ?_, fun x hx hcx => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact le_rfl
          · exact le_of_lt (lt_of_le_of_lt (hmax x hx') hlt)
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact (lt_irrefl _ hcx).elim
          · exact lt_of_le_of_lt (hmax x hx') hlt
      · by_cases heq : A r c = A r cStar
        · by_cases hcc : cStar < c
          · refine ⟨c, by simp, fun x hx => ?_, fun x hx hcx => ?_⟩
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact le_rfl
              · rw [heq]; exact hmax x hx'
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact (lt_irrefl _ hcx).elim
              · rw [heq]; exact hstrict x hx' (lt_trans hcc hcx)
          · refine ⟨cStar, List.mem_cons_of_mem c hmem, fun x hx => ?_, fun x hx hcx => ?_⟩
            · rcases List.mem_cons.mp hx with rfl | hx'
              · rw [heq]
              · exact hmax x hx'
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact absurd hcx hcc
              · exact hstrict x hx' hcx
        · have hlt' : A r c < A r cStar := lt_of_le_of_ne (not_lt.mp hlt) heq
          refine ⟨cStar, List.mem_cons_of_mem c hmem, fun x hx => ?_, fun x hx hcx => ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact le_of_lt hlt'
            · exact hmax x hx'
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact hlt'
            · exact hstrict x hx' hcx

/-- Monotonicity of rightmost row maxima in a totally monotone matrix. -/
theorem isRightmostArgmax_mono {A : Fin m → Fin n → γ} (hTM : IsTotallyMonotone A)
    {cols : List (Fin n)} {r₁ r₂ : Fin m} (hr : r₁ < r₂) {c₁ c₂ : Fin n}
    (h1 : IsRightmostArgmax A cols r₁ c₁) (h2 : IsRightmostArgmax A cols r₂ c₂) :
    c₁ ≤ c₂ := by
  by_contra hnot
  have hgt : c₂ < c₁ := lt_of_not_ge hnot
  have hle1 : A r₁ c₂ ≤ A r₁ c₁ := h1.2.1 c₂ h2.1
  have hle2 : A r₂ c₂ ≤ A r₂ c₁ := (isTotallyMonotone_iff.mp hTM) r₁ r₂ hr c₂ c₁ hgt hle1
  exact not_lt_of_ge hle2 (h2.2.2 c₁ h1.1 hgt)

private theorem isRightmostArgmax_of_subset {A : Fin m → Fin n → γ} {cols cols' : List (Fin n)}
    (hsub : ∀ c ∈ cols', c ∈ cols) {r : Fin m} {cStar : Fin n}
    (h : IsRightmostArgmax A cols r cStar) (hmem : cStar ∈ cols') :
    IsRightmostArgmax A cols' r cStar :=
  ⟨hmem, fun c hc => h.2.1 c (hsub c hc), fun c hc hlt => h.2.2 c (hsub c hc) hlt⟩

private def smawkReverse {β : Type*} : List β → List β → TimeM ℕ (List β)
  | [], acc => pure acc
  | x :: xs, acc => do
    TimeM.tick 1
    smawkReverse xs (x :: acc)

private theorem smawkReverse_spec {β : Type*} (xs acc : List β) :
    (smawkReverse xs acc).ret = xs.reverse ++ acc ∧ (smawkReverse xs acc).time = xs.length := by
  induction xs generalizing acc with
  | nil => simp [smawkReverse]
  | cons x xs ih =>
    have h := ih (x :: acc)
    simp [smawkReverse, h.1, h.2, Nat.add_comm]

private def smawkReduceLoop (oracle : Fin m → Fin n → TimeM ℕ γ) (rows : Array (Fin m))
    (stkRev : List (Fin n)) (stkLen : ℕ) (rem : List (Fin n)) : TimeM ℕ (List (Fin n)) :=
  match rem with
  | [] => smawkReverse stkRev []
  | c :: cs =>
    match stkRev with
    | [] => do
      TimeM.tick 1
      smawkReduceLoop oracle rows [c] 1 cs
    | top :: rest =>
      if h : stkLen - 1 < rows.size then do
        let r := rows[stkLen - 1]'h
        let oTop := oracle r top
        let oNew := oracle r c
        TimeM.tick (1 + oTop.time + oNew.time)
        if oTop.ret ≤ oNew.ret then
          smawkReduceLoop oracle rows rest (stkLen - 1) (c :: cs)
        else if stkLen < rows.size then
          smawkReduceLoop oracle rows (c :: top :: rest) (stkLen + 1) cs
        else
          smawkReduceLoop oracle rows (top :: rest) stkLen cs
      else
        smawkReverse stkRev []
termination_by 2 * rem.length + stkRev.length

/-- SMAWK `REDUCE`: trims `cols` to at most `rows.size` columns preserving all rightmost maxima. -/
def smawkReduce (oracle : Fin m → Fin n → TimeM ℕ γ) (rows : Array (Fin m))
    (cols : List (Fin n)) : TimeM ℕ (List (Fin n)) :=
  smawkReduceLoop oracle rows [] 0 cols

private theorem smawkReduceLoop_spec {A : Fin m → Fin n → γ} (hTM : IsTotallyMonotone A)
    (oracle : Fin m → Fin n → TimeM ℕ γ) (cCost : ℕ)
    (horacle : ∀ i j, (oracle i j).ret = A i j ∧ (oracle i j).time ≤ cCost)
    (rows : Array (Fin m)) (hrows_pos : 0 < rows.size)
    (hrows_pw : rows.toList.Pairwise (· < ·)) (allCols : List (Fin n)) :
    ∀ (measure : ℕ) (stkRev rem : List (Fin n)),
      2 * rem.length + stkRev.length = measure →
      ∀ (hstk_le : stkRev.length ≤ rows.size),
      (stkRev.reverse ++ rem).Pairwise (· < ·) →
      (∀ x ∈ stkRev, x ∈ allCols) →
      (∀ x ∈ rem, x ∈ allCols) →
      (∀ (t : ℕ) (ht : t < stkRev.length) (i : ℕ) (hi : i < t),
        ¬ IsRightmostArgmax A allCols (rows[i]'(by omega))
          (stkRev.reverse[t]'(by simp [ht]))) →
      (∀ (i : ℕ) (hi : i < rows.size) (cStar : Fin n),
        IsRightmostArgmax A allCols (rows[i]'hi) cStar → cStar ∈ stkRev ∨ cStar ∈ rem) →
      let out := smawkReduceLoop oracle rows stkRev stkRev.length rem
      out.ret.length ≤ rows.size ∧
        out.ret.Pairwise (· < ·) ∧
        (∀ x ∈ out.ret, x ∈ allCols) ∧
        (∀ (i : ℕ) (hi : i < rows.size) (cStar : Fin n),
          IsRightmostArgmax A allCols (rows[i]'hi) cStar → cStar ∈ out.ret) ∧
        out.time ≤ (2 * cCost + 2) * (2 * rem.length + stkRev.length) := by
  intro measure
  induction measure using Nat.strong_induction_on with
  | _ measure ih =>
    intro stkRev rem hmeas hstk_le hpw hstk_sub hrem_sub hstk_inv hpres
    cases rem with
    | nil =>
      have hrev := smawkReverse_spec stkRev []
      have hret : (smawkReduceLoop oracle rows stkRev stkRev.length []).ret = stkRev.reverse := by
        rw [smawkReduceLoop]; simp [hrev.1]
      have htime : (smawkReduceLoop oracle rows stkRev stkRev.length []).time = stkRev.length := by
        rw [smawkReduceLoop]; simp [hrev.2]
      dsimp only; rw [hret, htime]
      refine ⟨by simpa using hstk_le, by simpa using hpw,
        fun x hx => hstk_sub x (List.mem_reverse.mp hx), fun i hi cStar hcStar => ?_, by nlinarith⟩
      rcases hpres i hi cStar hcStar with hs | hr
      · exact List.mem_reverse.mpr hs
      · simp at hr
    | cons c cs =>
      cases stkRev with
      | nil =>
        have hrec := ih (2 * cs.length + 1) (by simp at hmeas; omega) [c] cs rfl (by simp; omega)
          (by simpa using hpw)
          (fun x hx => by simp only [List.mem_singleton] at hx; subst x; exact hrem_sub c (by simp))
          (fun x hx => hrem_sub x (List.mem_cons_of_mem c hx))
          (fun t ht i hi => by simp at ht; omega)
          (fun i hi cStar hcStar => by
            rcases hpres i hi cStar hcStar with hs | hr
            · simp at hs
            · rcases List.mem_cons.mp hr with rfl | hcs
              · exact .inl (by simp)
              · exact .inr hcs)
        have hret : (smawkReduceLoop oracle rows [] 0 (c :: cs)).ret =
            (smawkReduceLoop oracle rows [c] 1 cs).ret := by rw [smawkReduceLoop]; simp
        have htime : (smawkReduceLoop oracle rows [] 0 (c :: cs)).time =
            1 + (smawkReduceLoop oracle rows [c] 1 cs).time := by rw [smawkReduceLoop]; simp
        dsimp only; rw [List.length_nil]; rw [hret, htime]
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
        have ht := hrec.2.2.2.2
        simp only [List.length_cons, List.length_nil] at hmeas ht ⊢
        nlinarith
      | cons top rest =>
        have hlen_le : rest.length + 1 ≤ rows.size := by simpa using hstk_le
        have hidx_lt : (top :: rest).length - 1 < rows.size := by
          simp only [List.length_cons]; omega
        let r := rows[(top :: rest).length - 1]'hidx_lt
        have htop_lt_c : top < c := by
          rw [List.reverse_cons, List.append_assoc, List.pairwise_append] at hpw
          exact (List.pairwise_cons.mp hpw.2.1).1 c (by simp)
        have ho1 := horacle r top
        have ho2 := horacle r c
        have hret_step :
            (smawkReduceLoop oracle rows (top :: rest) (top :: rest).length (c :: cs)).ret =
            if A r top ≤ A r c then
              (smawkReduceLoop oracle rows rest rest.length (c :: cs)).ret
            else if (top :: rest).length < rows.size then
              (smawkReduceLoop oracle rows (c :: top :: rest) (c :: top :: rest).length cs).ret
            else
              (smawkReduceLoop oracle rows (top :: rest) (top :: rest).length cs).ret := by
          rw [smawkReduceLoop]
          simp only [hidx_lt, ↓reduceDIte, TimeM.ret_bind, r, ho1.1, ho2.1]
          split_ifs <;> simp [List.length_cons]
        have htime_step :
            (smawkReduceLoop oracle rows (top :: rest) (top :: rest).length (c :: cs)).time =
            1 + (oracle r top).time + (oracle r c).time +
              (if A r top ≤ A r c then
                (smawkReduceLoop oracle rows rest rest.length (c :: cs)).time
              else if (top :: rest).length < rows.size then
                (smawkReduceLoop oracle rows (c :: top :: rest) (c :: top :: rest).length cs).time
              else
                (smawkReduceLoop oracle rows (top :: rest) (top :: rest).length cs).time) := by
          rw [smawkReduceLoop]
          simp only [hidx_lt, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick, r, ho1.1, ho2.1]
          split_ifs <;> simp [List.length_cons, Nat.add_assoc]
        by_cases hle : A r top ≤ A r c
        · have htop_elim : ∀ (i : ℕ) (hi : i < rows.size),
              ¬ IsRightmostArgmax A allCols (rows[i]'hi) top := by
            intro i hi hrm
            by_cases hilt : i < rest.length
            · have hinv := hstk_inv rest.length (by simp) i hilt
              have hget_top : (top :: rest).reverse[rest.length]'(by simp) = top := by
                simp [List.reverse_cons]
              rw [hget_top] at hinv
              exact hinv hrm
            · have hri_ge : r ≤ rows[i]'hi := by
                by_cases heq : i = rest.length
                · subst heq; exact le_rfl
                · have h1 := (List.pairwise_iff_getElem.mp hrows_pw) rest.length i
                    (by simp; omega) (by simp [hi]) (by omega)
                  simp only [Array.getElem_toList] at h1
                  exact le_of_lt h1
              have hle_i : A (rows[i]'hi) top ≤ A (rows[i]'hi) c := by
                rcases eq_or_lt_of_le hri_ge with heq | hlt_r
                · rw [← heq]; exact hle
                · exact (isTotallyMonotone_iff.mp hTM) r (rows[i]'hi) hlt_r top c htop_lt_c hle
              exact not_lt_of_ge hle_i (hrm.2.2 c (hrem_sub c (by simp)) htop_lt_c)
          have hpw_pop : (rest.reverse ++ (c :: cs)).Pairwise (· < ·) := by
            rw [List.reverse_cons, List.append_assoc] at hpw
            have hp1 := List.pairwise_append.mp hpw
            have hp2 := List.pairwise_append.mp hp1.2.1
            exact List.pairwise_append.mpr ⟨hp1.1, hp2.2.1, fun x hx y hy =>
              hp1.2.2 x hx y (List.mem_append_right [top] hy)⟩
          have hrec := ih (2 * (c :: cs).length + rest.length) (by simp at hmeas ⊢; omega)
            rest (c :: cs) rfl (by omega) hpw_pop
            (fun x hx => hstk_sub x (List.mem_cons_of_mem top hx)) hrem_sub
            (fun t ht i hi => by
              have h1 := hstk_inv t (by simp; omega) i hi
              have hget : (top :: rest).reverse[t]'(by simp; omega) =
                  rest.reverse[t]'(by simp [ht]) := by
                simp only [List.reverse_cons]
                exact List.getElem_append_left (by simp [ht])
              rwa [hget] at h1)
            (fun i hi cStar hcStar => by
              rcases hpres i hi cStar hcStar with hs | hr
              · rcases List.mem_cons.mp hs with rfl | hrest
                · exact absurd hcStar (htop_elim i hi)
                · exact .inl hrest
              · exact .inr hr)
          dsimp only; rw [hret_step, htime_step]; simp only [hle, ↓reduceIte]
          refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
          have ht := hrec.2.2.2.2
          have ht1 := ho1.2; have ht2 := ho2.2
          simp only [List.length_cons] at hmeas ht ⊢
          nlinarith
        · have hlt_val : A r c < A r top := lt_of_not_ge hle
          have hc_elim : ∀ (i : ℕ) (hi : i < (top :: rest).length),
              ¬ IsRightmostArgmax A allCols (rows[i]'(by omega)) c := by
            intro i hi hrm
            have hi_lt : i < rest.length + 1 := by simpa using hi
            have hle_i : A (rows[i]'(by omega)) top ≤ A (rows[i]'(by omega)) c :=
              hrm.2.1 top (hstk_sub top (by simp))
            have hle_r : A r top ≤ A r c := by
              by_cases heq : i = rest.length
              · subst heq; exact hle_i
              · have hri_lt : rows[i]'(by omega) < r := by
                  have h1 := (List.pairwise_iff_getElem.mp hrows_pw) i rest.length
                    (by simp; omega) (by simp; omega) (by omega)
                  simpa [r] using h1
                exact (isTotallyMonotone_iff.mp hTM) (rows[i]'(by omega)) r hri_lt top c htop_lt_c
                  hle_i
            exact not_lt_of_ge hle_r hlt_val
          by_cases hpush : (top :: rest).length < rows.size
          · have hpw_push : ((c :: top :: rest).reverse ++ cs).Pairwise (· < ·) := by
              simpa [List.reverse_cons, List.append_assoc] using hpw
            have hrec := ih (2 * cs.length + (c :: top :: rest).length)
              (by simp at hmeas ⊢; omega) (c :: top :: rest) cs rfl (by simp at hpush ⊢; omega)
              hpw_push
              (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | h'
                · exact hrem_sub x (by simp)
                · exact hstk_sub x h')
              (fun x hx => hrem_sub x (List.mem_cons_of_mem c hx))
              (fun t ht i hi => by
                simp only [List.length_cons] at ht
                by_cases hteq : t = (top :: rest).length
                · subst hteq
                  have hget : (c :: top :: rest).reverse[(top :: rest).length]'(by simp) = c := by
                    simp [List.reverse_cons]
                  rw [hget]
                  exact hc_elim i hi
                · have hlt_stk : t < (top :: rest).length := by
                    simp only [List.length_cons] at ht hteq ⊢; omega
                  have h1 := hstk_inv t hlt_stk i hi
                  have hget : (c :: top :: rest).reverse[t]'(by simp; omega) =
                      (top :: rest).reverse[t]'(by rw [List.length_reverse]; exact hlt_stk) := by
                    simp only [List.reverse_cons]
                    exact List.getElem_append_left (by
                      simp only [List.length_append, List.length_reverse, List.length_singleton]
                      simp only [List.length_cons] at hlt_stk; omega)
                  rwa [← hget] at h1)
              (fun i hi cStar hcStar => by
                rcases hpres i hi cStar hcStar with hs | hr
                · exact .inl (List.mem_cons_of_mem c hs)
                · rcases List.mem_cons.mp hr with rfl | hcs
                  · exact .inl (by simp)
                  · exact .inr hcs)
            dsimp only; rw [hret_step, htime_step]; simp only [hle, hpush, ↓reduceIte]
            refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
            have ht := hrec.2.2.2.2
            have ht1 := ho1.2; have ht2 := ho2.2
            simp only [List.length_cons] at hmeas ht ⊢
            nlinarith
          · have hpw_disc : ((top :: rest).reverse ++ cs).Pairwise (· < ·) := by
              rw [List.pairwise_append] at hpw ⊢
              exact ⟨hpw.1, (List.pairwise_cons.mp hpw.2.1).2,
                fun x hx y hy => hpw.2.2 x hx y (List.mem_cons_of_mem c hy)⟩
            have hrec := ih (2 * cs.length + (top :: rest).length)
              (by simp at hmeas ⊢; omega) (top :: rest) cs rfl hstk_le hpw_disc
              hstk_sub (fun x hx => hrem_sub x (List.mem_cons_of_mem c hx)) hstk_inv
              (fun i hi cStar hcStar => by
                rcases hpres i hi cStar hcStar with hs | hr
                · exact .inl hs
                · rcases List.mem_cons.mp hr with rfl | hcs
                  · exact absurd hcStar (hc_elim i (by omega))
                  · exact .inr hcs)
            dsimp only; rw [hret_step, htime_step]; simp only [hle, hpush, ↓reduceIte]
            refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
            have ht := hrec.2.2.2.2
            have ht1 := ho1.2; have ht2 := ho2.2
            simp only [List.length_cons] at hmeas ht ⊢
            nlinarith

/-- Specification of `smawkReduce`: returns a sorted sublist of `cols` of length `≤ rows.size`
retaining every row's rightmost argmax, in at most `(4 * cCost + 4) * cols.length` ticks. -/
theorem smawkReduce_spec {A : Fin m → Fin n → γ} (hTM : IsTotallyMonotone A)
    (oracle : Fin m → Fin n → TimeM ℕ γ) (cCost : ℕ)
    (horacle : ∀ i j, (oracle i j).ret = A i j ∧ (oracle i j).time ≤ cCost)
    (rows : Array (Fin m)) (hrows_pos : 0 < rows.size)
    (hrows_pw : rows.toList.Pairwise (· < ·)) (cols : List (Fin n))
    (hcols_pw : cols.Pairwise (· < ·)) :
    let out := smawkReduce oracle rows cols
    out.ret.length ≤ rows.size ∧
      out.ret.Pairwise (· < ·) ∧
      (∀ x ∈ out.ret, x ∈ cols) ∧
      (∀ (i : ℕ) (hi : i < rows.size) (cStar : Fin n),
        IsRightmostArgmax A cols (rows[i]'hi) cStar → cStar ∈ out.ret) ∧
      out.time ≤ (4 * cCost + 4) * cols.length := by
  have h := smawkReduceLoop_spec hTM oracle cCost horacle rows hrows_pos hrows_pw cols
    (2 * cols.length) [] cols (by simp) (by simp) (by simpa using hcols_pw)
    (by simp) (fun _ h => h) (fun _ ht => by simp at ht) (fun _ _ _ hcStar => .inr hcStar.1)
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  have ht : (smawkReduce oracle rows cols).time ≤ (2 * cCost + 2) * (2 * cols.length + 0) :=
    h.2.2.2.2
  nlinarith

private def updateBestCol (best : Option (Fin n × γ)) (c : Fin n) (v : γ) : Option (Fin n × γ) :=
  match best with
  | none => some (c, v)
  | some (bc, bv) => if bv ≤ v then some (c, v) else some (bc, bv)

private def scanRangeLoop (oracle : Fin m → Fin n → TimeM ℕ γ) (r : Fin m)
    (cols : Array (Fin n)) (targetOpt : Option (Fin n)) (q : ℕ) (best : Option (Fin n × γ)) :
    TimeM ℕ (ℕ × Option (Fin n × γ)) :=
  if h : q < cols.size then do
    let c := cols[q]'h
    let o := oracle r c
    TimeM.tick (1 + o.time)
    let best' := updateBestCol best c o.ret
    match targetOpt with
    | some tgt =>
      if c = tgt then pure (q, best')
      else scanRangeLoop oracle r cols targetOpt (q + 1) best'
    | none =>
      scanRangeLoop oracle r cols targetOpt (q + 1) best'
  else
    pure (cols.size - 1, best)
termination_by cols.size - q

private theorem scanRangeLoop_spec {A : Fin m → Fin n → γ}
    (oracle : Fin m → Fin n → TimeM ℕ γ) (cCost : ℕ)
    (horacle : ∀ i j, (oracle i j).ret = A i j ∧ (oracle i j).time ≤ cCost)
    (r : Fin m) (cols : Array (Fin n)) (hcols_pw : cols.toList.Pairwise (· < ·))
    (targetOpt : Option (Fin n)) (hiIdx : ℕ) (hhi_lt : hiIdx < cols.size)
    (hhi_spec : match targetOpt with
      | some tgt => cols[hiIdx]'hhi_lt = tgt
      | none => hiIdx = cols.size - 1) :
    ∀ (d q : ℕ), hiIdx - q = d → q ≤ hiIdx → ∀ (best : Option (Fin n × γ)),
      (∀ bc bv, best = some (bc, bv) →
        bv = A r bc ∧ (∀ (u : ℕ) (hu : u < cols.size), q ≤ u → bc < cols[u]'hu)) →
      let out := scanRangeLoop oracle r cols targetOpt q best
      out.ret.1 = hiIdx ∧
        (∃ bc bv, out.ret.2 = some (bc, bv) ∧ bv = A r bc ∧
          (∀ bc0 bv0, best = some (bc0, bv0) →
            bv0 ≤ bv ∧ (bv0 = bv → bc0 ≤ bc)) ∧
          (∀ (u : ℕ) (hu : u < cols.size), q ≤ u → u ≤ hiIdx →
            A r (cols[u]'hu) ≤ bv ∧ (bc < cols[u]'hu → A r (cols[u]'hu) < bv)) ∧
          ((∃ bc0 bv0, best = some (bc0, bv0) ∧ bc = bc0) ∨
            ∃ (u : ℕ) (hu : u < cols.size), q ≤ u ∧ u ≤ hiIdx ∧ cols[u]'hu = bc)) ∧
        out.time ≤ (d + 1) * (cCost + 1) := by
  intro d
  induction d with
  | zero =>
    intro q hrem hq_le best hbest
    have hqeq : q = hiIdx := by omega
    subst q
    have hqlt : hiIdx < cols.size := hhi_lt
    let c := cols[hiIdx]'hqlt
    let v := A r c
    let best' := updateBestCol best c v
    have hret_end : (scanRangeLoop oracle r cols targetOpt hiIdx best).ret = (hiIdx, best') := by
      rw [scanRangeLoop]
      simp only [hqlt, ↓reduceDIte, TimeM.ret_bind, (horacle r c).1, c, v, best']
      cases hopt : targetOpt with
      | some tgt =>
        rw [hopt] at hhi_spec
        simp [hhi_spec]
      | none =>
        rw [hopt] at hhi_spec
        dsimp only
        rw [scanRangeLoop]
        have hnot : ¬ hiIdx + 1 < cols.size := by omega
        simp only [hnot, ↓reduceDIte, TimeM.ret_pure]
        exact congrArg (·, _) hhi_spec.symm
    have htime_end : (scanRangeLoop oracle r cols targetOpt hiIdx best).time =
        1 + (oracle r c).time := by
      rw [scanRangeLoop]
      simp only [hqlt, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick, (horacle r c).1, c]
      cases hopt : targetOpt with
      | some tgt =>
        rw [hopt] at hhi_spec
        simp [hhi_spec]
      | none =>
        rw [hopt] at hhi_spec
        dsimp only
        rw [scanRangeLoop]
        have hnot : ¬ hiIdx + 1 < cols.size := by omega
        simp only [hnot, ↓reduceDIte, TimeM.time_pure, Nat.add_zero]
    dsimp only; rw [hret_end, htime_end]
    refine ⟨rfl, ?_, by have := (horacle r c).2; omega⟩
    cases hbest_c : best with
    | none =>
      refine ⟨c, v, by simp [best', updateBestCol, hbest_c], rfl, (fun _ _ h => by cases h),
        fun u hu h1 h2 => ?_, .inr ⟨hiIdx, hqlt, le_rfl, le_rfl, rfl⟩⟩
      have hueq : u = hiIdx := by omega
      subst u; exact ⟨le_rfl, fun hlt => (lt_irrefl _ hlt).elim⟩
    | some p =>
      rcases p with ⟨bc0, bv0⟩
      obtain ⟨hbv0, hbc0_lt⟩ := hbest bc0 bv0 hbest_c
      by_cases hle : bv0 ≤ v
      · refine ⟨c, v, by simp [best', updateBestCol, hbest_c, hle], rfl,
          (fun bc1 bv1 h1 => by
            cases h1; exact ⟨hle, fun _ => le_of_lt (hbc0_lt hiIdx hqlt le_rfl)⟩),
          fun u hu h1 h2 => ?_, .inr ⟨hiIdx, hqlt, le_rfl, le_rfl, rfl⟩⟩
        have hueq : u = hiIdx := by omega
        subst u; exact ⟨le_rfl, fun hlt => (lt_irrefl _ hlt).elim⟩
      · refine ⟨bc0, bv0, by simp [best', updateBestCol, hbest_c, hle], hbv0,
          (fun bc1 bv1 h1 => by cases h1; exact ⟨le_rfl, fun _ => le_rfl⟩),
          fun u hu h1 h2 => ?_, .inl ⟨bc0, bv0, rfl, rfl⟩⟩
        have hueq : u = hiIdx := by omega
        subst u; exact ⟨le_of_lt (lt_of_not_ge hle), fun _ => lt_of_not_ge hle⟩
  | succ d ih =>
    intro q hrem hq_le best hbest
    have hqlt : q < cols.size := by omega
    let c := cols[q]'hqlt
    let v := A r c
    let best' := updateBestCol best c v
    have hc_ne_tgt : ∀ tgt, targetOpt = some tgt → c ≠ tgt := by
      intro tgt htgt
      rw [htgt] at hhi_spec
      rw [← hhi_spec]
      exact ne_of_lt ((List.pairwise_iff_getElem.mp hcols_pw) q hiIdx
        (by simp [hqlt]) (by simp [hhi_lt]) (by omega))
    have hbest'_inv : ∀ bc bv, best' = some (bc, bv) →
        bv = A r bc ∧ (∀ (u : ℕ) (hu : u < cols.size), q + 1 ≤ u → bc < cols[u]'hu) := by
      intro bc bv hbp
      cases hbc : best with
      | none =>
        simp only [best', updateBestCol, hbc, Option.some.injEq, Prod.mk.injEq] at hbp
        rcases hbp with ⟨rfl, rfl⟩
        exact ⟨rfl, fun u hu hqu =>
          (List.pairwise_iff_getElem.mp hcols_pw) q u (by simp [hqlt]) (by simp [hu]) (by omega)⟩
      | some p =>
        rcases p with ⟨bc0, bv0⟩
        obtain ⟨hbv0, hbc0_lt⟩ := hbest bc0 bv0 hbc
        simp only [best', updateBestCol, hbc] at hbp
        split_ifs at hbp with hle
        · cases hbp
          exact ⟨rfl, fun u hu hqu =>
            (List.pairwise_iff_getElem.mp hcols_pw) q u (by simp [hqlt]) (by simp [hu]) (by omega)⟩
        · cases hbp
          exact ⟨hbv0, fun u hu hqu => hbc0_lt u hu (by omega)⟩
    have hrec := ih (q + 1) (by omega) (by omega) best' hbest'_inv
    have hret_step : (scanRangeLoop oracle r cols targetOpt q best).ret =
        (scanRangeLoop oracle r cols targetOpt (q + 1) best').ret := by
      rw [scanRangeLoop]
      simp only [hqlt, ↓reduceDIte, TimeM.ret_bind, (horacle r c).1, c, v, best']
      cases hopt : targetOpt with
      | none => rfl
      | some tgt =>
        have hne := hc_ne_tgt tgt hopt
        simp [c, hne]
    have htime_step : (scanRangeLoop oracle r cols targetOpt q best).time =
        1 + (oracle r c).time + (scanRangeLoop oracle r cols targetOpt (q + 1) best').time := by
      rw [scanRangeLoop]
      simp only [hqlt, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick, (horacle r c).1, c, v, best']
      cases hopt : targetOpt with
      | none => simp [Nat.add_assoc]
      | some tgt =>
        have hne := hc_ne_tgt tgt hopt
        simp [c, hne, Nat.add_assoc]
    dsimp only; rw [hret_step, htime_step]
    obtain ⟨hidx_eq, ⟨bc, bv, hout_eq, hbv_eq, hfrom_bp, hrange_q1, hmem_bc⟩, ht_rec⟩ := hrec
    refine ⟨hidx_eq, ⟨bc, bv, hout_eq, hbv_eq, ?_, ?_, ?_⟩, ?_⟩
    · intro bc0 bv0 hb0
      obtain ⟨_, hbc0_lt⟩ := hbest bc0 bv0 hb0
      by_cases hle : bv0 ≤ v
      · have hbp_eq : best' = some (c, v) := by simp [best', updateBestCol, hb0, hle]
        obtain ⟨h1, h2⟩ := hfrom_bp c v hbp_eq
        refine ⟨le_trans hle h1, fun heq => ?_⟩
        have hvc : v = bv := le_antisymm h1 (heq ▸ hle)
        exact le_trans (le_of_lt (hbc0_lt q hqlt le_rfl)) (h2 hvc)
      · have hbp_eq : best' = some (bc0, bv0) := by simp [best', updateBestCol, hb0, hle]
        exact hfrom_bp bc0 bv0 hbp_eq
    · intro u hu hqu ule
      by_cases hueq : u = q
      · subst u
        cases hb0 : best with
        | none =>
          have hbp_eq : best' = some (c, v) := by simp [best', updateBestCol, hb0]
          obtain ⟨h1, h2⟩ := hfrom_bp c v hbp_eq
          exact ⟨h1, fun hlt => lt_of_le_of_ne h1 (fun heq => not_lt_of_ge (h2 heq) hlt)⟩
        | some p =>
          rcases p with ⟨bc0, bv0⟩
          by_cases hle : bv0 ≤ v
          · have hbp_eq : best' = some (c, v) := by simp [best', updateBestCol, hb0, hle]
            obtain ⟨h1, h2⟩ := hfrom_bp c v hbp_eq
            exact ⟨h1, fun hlt => lt_of_le_of_ne h1 (fun heq => not_lt_of_ge (h2 heq) hlt)⟩
          · have hbp_eq : best' = some (bc0, bv0) := by simp [best', updateBestCol, hb0, hle]
            obtain ⟨h1, _⟩ := hfrom_bp bc0 bv0 hbp_eq
            have hlt_v : v < bv0 := lt_of_not_ge hle
            exact ⟨le_of_lt (lt_of_lt_of_le hlt_v h1), fun _ => lt_of_lt_of_le hlt_v h1⟩
      · exact hrange_q1 u hu (by omega) ule
    · rcases hmem_bc with ⟨bc1, bv1, hbp_eq, rfl⟩ | ⟨u, hu, h1, h2, h3⟩
      · cases hb0 : best with
        | none =>
          simp only [best', updateBestCol, hb0, Option.some.injEq, Prod.mk.injEq] at hbp_eq
          exact .inr ⟨q, hqlt, le_rfl, hq_le, hbp_eq.1⟩
        | some p =>
          rcases p with ⟨bc0, bv0⟩
          simp only [best', updateBestCol, hb0] at hbp_eq
          split_ifs at hbp_eq
          · cases hbp_eq; exact .inr ⟨q, hqlt, le_rfl, hq_le, rfl⟩
          · simp only [Option.some.injEq, Prod.mk.injEq] at hbp_eq
            exact .inl ⟨bc0, bv0, rfl, hbp_eq.1.symm⟩
      · exact .inr ⟨u, hu, by omega, h2, h3⟩
    · have ho := (horacle r c).2
      nlinarith

private def extractOddRowsLoop (rows : Array (Fin m)) (t : ℕ) (acc : Array (Fin m)) :
    TimeM ℕ (Array (Fin m)) :=
  if h : 2 * t + 1 < rows.size then do
    TimeM.tick 1
    extractOddRowsLoop rows (t + 1) (acc.push (rows[2 * t + 1]'h))
  else
    pure acc
termination_by rows.size - (2 * t + 1)

private theorem extractOddRowsLoop_size (rows : Array (Fin m)) :
    ∀ (t : ℕ) (acc : Array (Fin m)),
      (extractOddRowsLoop rows t acc).ret.size = acc.size + (rows.size / 2 - t) := by
  intro t
  induction hrem : rows.size / 2 - t generalizing t with
  | zero =>
    intro acc
    have hnot : ¬ 2 * t + 1 < rows.size := by omega
    rw [extractOddRowsLoop]; simp [hnot]
  | succ d ih =>
    intro acc
    have hlt : 2 * t + 1 < rows.size := by omega
    rw [extractOddRowsLoop]
    simp only [hlt, ↓reduceDIte, TimeM.ret_bind]
    rw [ih (t + 1) (by omega) _]; simp; omega

private theorem extractOddRowsLoop_spec (rows : Array (Fin m)) :
    ∀ (d t : ℕ), rows.size / 2 - t = d → ∀ (ht_le : t ≤ rows.size / 2)
      (acc : Array (Fin m)) (hacc : acc.size = t),
      (∀ (j : ℕ) (hj : j < t), acc[j]'(by omega) = rows[2 * j + 1]'(by omega)) →
      let out := extractOddRowsLoop rows t acc
      out.ret.size = rows.size / 2 ∧
        (∀ (j : ℕ) (hj : j < rows.size / 2),
          out.ret[j]'(by rw [extractOddRowsLoop_size]; omega) = rows[2 * j + 1]'(by omega)) ∧
        out.time = d := by
  intro d
  induction d with
  | zero =>
    intro t hrem ht_le acc hacc hprev
    have hnot : ¬ 2 * t + 1 < rows.size := by omega
    have hret : (extractOddRowsLoop rows t acc).ret = acc := by
      rw [extractOddRowsLoop]; simp [hnot]
    have htime : (extractOddRowsLoop rows t acc).time = 0 := by
      rw [extractOddRowsLoop]; simp [hnot]
    dsimp only; simp only [hret, htime]
    exact ⟨by omega, fun j hj => hprev j (by omega), trivial⟩
  | succ d ih =>
    intro t hrem ht_le acc hacc hprev
    have hlt : 2 * t + 1 < rows.size := by omega
    have hrec := ih (t + 1) (by omega) (by omega) (acc.push (rows[2 * t + 1]'hlt)) (by simp [hacc])
      (fun j hj => by
        by_cases hlt' : j < t
        · rw [Array.getElem_push_lt (by omega)]; exact hprev j hlt'
        · have heq : j = t := by omega
          subst heq; simp only [← hacc, Array.getElem_push_eq])
    have hret : (extractOddRowsLoop rows t acc).ret =
        (extractOddRowsLoop rows (t + 1) (acc.push (rows[2 * t + 1]'hlt))).ret := by
      rw [extractOddRowsLoop]; simp only [hlt, ↓reduceDIte, TimeM.ret_bind]
    have htime : (extractOddRowsLoop rows t acc).time =
        1 + (extractOddRowsLoop rows (t + 1) (acc.push (rows[2 * t + 1]'hlt))).time := by
      rw [extractOddRowsLoop]; simp only [hlt, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick]
    dsimp only; simp only [hret, htime]
    exact ⟨hrec.1, hrec.2.1, by omega⟩

private def smawkInterpLoopAux (oracle : Fin m → Fin n → TimeM ℕ γ)
    (rows : Array (Fin m)) (cols : Array (Fin n)) (fallback : Fin n) (oddAns : Array (Fin n))
    (t p : ℕ) (acc : Array (Fin n)) : TimeM ℕ (Array (Fin n)) :=
  if h2t : 2 * t < rows.size then
    if ht : t < oddAns.size then do
      let tgt := oddAns[t]'ht
      let scanOut := scanRangeLoop oracle (rows[2 * t]'h2t) cols (some tgt) p none
      TimeM.tick (2 + scanOut.time)
      let pNext := scanOut.ret.1
      let bestC := match scanOut.ret.2 with | some (bc, _) => bc | none => tgt
      smawkInterpLoopAux oracle rows cols fallback oddAns (t + 1) pNext ((acc.push bestC).push tgt)
    else do
      let scanOut := scanRangeLoop oracle (rows[2 * t]'h2t) cols none p none
      TimeM.tick (1 + scanOut.time)
      let bestC := match scanOut.ret.2 with | some (bc, _) => bc | none => fallback
      pure (acc.push bestC)
  else
    pure acc
termination_by rows.size - 2 * t

private theorem smawkInterpLoopAux_size (oracle : Fin m → Fin n → TimeM ℕ γ)
    (rows : Array (Fin m)) (cols : Array (Fin n)) (fallback : Fin n) (oddAns : Array (Fin n))
    (hodd_sz : oddAns.size = rows.size / 2) :
    ∀ (t p : ℕ) (acc : Array (Fin n)),
      (smawkInterpLoopAux oracle rows cols fallback oddAns t p acc).ret.size =
        acc.size + (rows.size - 2 * t) := by
  intro t
  induction hrem : rows.size - 2 * t using Nat.strong_induction_on generalizing t with
  | _ d ih =>
    intro p acc
    rw [smawkInterpLoopAux]
    by_cases h2t : 2 * t < rows.size
    · simp only [h2t, ↓reduceDIte]
      by_cases ht : t < oddAns.size
      · simp only [ht, ↓reduceDIte, TimeM.ret_bind]
        rw [ih (rows.size - 2 * (t + 1)) (by omega) (t + 1) rfl _ _]; simp; omega
      · simp only [ht, ↓reduceDIte, TimeM.ret_bind, TimeM.ret_pure, Array.size_push]; omega
    · simp only [h2t, ↓reduceDIte, TimeM.ret_pure]; omega

private theorem scan_best_eq_rightmost {A : Fin m → Fin n → γ} {r : Fin m}
    {cols : Array (Fin n)} (hcols_pw : cols.toList.Pairwise (· < ·))
    {p hiIdx : ℕ} (hp : p < cols.size) (hhi_lt : hiIdx < cols.size)
    {cStar bc : Fin n} (hcStar : IsRightmostArgmax A cols.toList r cStar)
    (hcStar_ge_p : cols[p]'hp ≤ cStar) (hcStar_le_hi : cStar ≤ cols[hiIdx]'hhi_lt)
    (hrange : ∀ (u : ℕ) (hu : u < cols.size), p ≤ u → u ≤ hiIdx →
      A r (cols[u]'hu) ≤ A r bc ∧ (bc < cols[u]'hu → A r (cols[u]'hu) < A r bc))
    (hbc_in : bc ∈ cols.toList) : bc = cStar := by
  have hcStar_mem := hcStar.1
  rw [List.mem_iff_getElem] at hcStar_mem
  obtain ⟨uc, huc_l, huc_eq⟩ := hcStar_mem
  have huc_lt : uc < cols.size := by simpa using huc_l
  have huc_eq' : cols[uc]'huc_lt = cStar := by simpa using huc_eq
  have hp_le_uc : p ≤ uc := by
    by_contra hnot
    have h1 := (List.pairwise_iff_getElem.mp hcols_pw) uc p (by simp [huc_lt]) (by simp [hp])
      (by omega)
    simp only [Array.getElem_toList] at h1
    rw [huc_eq'] at h1
    exact not_lt_of_ge hcStar_ge_p h1
  have huc_le_hi : uc ≤ hiIdx := by
    by_contra hnot
    have h1 := (List.pairwise_iff_getElem.mp hcols_pw) hiIdx uc (by simp [hhi_lt])
      (by simp [huc_lt]) (by omega)
    simp only [Array.getElem_toList] at h1
    rw [huc_eq'] at h1
    exact not_lt_of_ge hcStar_le_hi h1
  have hle1 := (hrange uc huc_lt hp_le_uc huc_le_hi).1
  rw [huc_eq'] at hle1
  rcases lt_trichotomy bc cStar with hlt | heq | hgt
  · have hstrict := (hrange uc huc_lt hp_le_uc huc_le_hi).2 (by rwa [huc_eq'])
    rw [huc_eq'] at hstrict
    exact absurd hstrict (not_lt_of_ge (hcStar.2.1 bc hbc_in))
  · exact heq
  · exact absurd (hcStar.2.2 bc hbc_in hgt) (not_lt_of_ge hle1)

private theorem sub_one_sub_add_one {C q : ℕ} (h : q < C) : C - 1 - q + 1 = C - q := by omega

private theorem eq_one_of_sub_eq {R q e : ℕ} (h1 : R - 2 * q = e) (h2 : 2 * q + 1 = R) : e = 1 := by
  omega

private theorem smawkInterpLoopAux_spec {A : Fin m → Fin n → γ} (hTM : IsTotallyMonotone A)
    (oracle : Fin m → Fin n → TimeM ℕ γ) (cCost : ℕ)
    (horacle : ∀ i j, (oracle i j).ret = A i j ∧ (oracle i j).time ≤ cCost)
    (rows : Array (Fin m)) (hrows_pw : rows.toList.Pairwise (· < ·))
    (cols : Array (Fin n)) (hcols_pos : 0 < cols.size) (hcols_pw : cols.toList.Pairwise (· < ·))
    (fallback : Fin n) (oddAns : Array (Fin n)) (hodd_sz : oddAns.size = rows.size / 2)
    (hodd_rm : ∀ (j : ℕ) (hj : j < oddAns.size),
      IsRightmostArgmax A cols.toList (rows[2 * j + 1]'(by omega)) (oddAns[j]'hj)) :
    ∀ (d t : ℕ), rows.size - 2 * t = d → ∀ (ht_le : 2 * t ≤ rows.size)
      (p : ℕ) (hp : p < cols.size) (acc : Array (Fin n)) (hacc_sz : acc.size = 2 * t),
      (∀ (j : ℕ) (hj : j < 2 * t),
        IsRightmostArgmax A cols.toList (rows[j]'(by omega)) (acc[j]'(by omega))) →
      (t = 0 → p = 0) →
      (∀ (ht0 : 0 < t), cols[p]'hp = oddAns[t - 1]'(by omega)) →
      let out := smawkInterpLoopAux oracle rows cols fallback oddAns t p acc
      out.ret.size = rows.size ∧
        (∀ (j : ℕ) (hj : j < rows.size),
          IsRightmostArgmax A cols.toList (rows[j]'hj)
            (out.ret[j]'(by
              rw [smawkInterpLoopAux_size oracle rows cols fallback oddAns hodd_sz]; omega))) ∧
        out.time ≤ (cols.size - p + d) * (cCost + 1) + 2 * d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro t hrem ht_le p hp acc hacc_sz hprev hp0 hp_odd
    by_cases h2t : 2 * t < rows.size
    · have hcols_ne : cols.toList ≠ [] := by
        intro h; have := congrArg List.length h
        simp only [Array.length_toList, List.length_nil] at this; omega
      obtain ⟨cStar, hcStar⟩ := exists_isRightmostArgmax A hcols_ne (rows[2 * t]'h2t)
      have hcStar_ge_p : cols[p]'hp ≤ cStar := by
        by_cases ht0 : t = 0
        · have hp_eq := hp0 ht0
          simp only [hp_eq]
          have hmem := hcStar.1
          rw [List.mem_iff_getElem] at hmem
          obtain ⟨u, hu, rfl⟩ := hmem
          by_cases hu0 : u = 0
          · subst hu0; simp
          · exact le_of_lt ((List.pairwise_iff_getElem.mp hcols_pw) 0 u
              (by simp [hcols_pos]) hu (by omega))
        · have ht_pos : 0 < t := by omega
          rw [hp_odd ht_pos]
          have hrm_prev := hodd_rm (t - 1) (by omega)
          have hr_lt : rows[2 * (t - 1) + 1]'(by omega) < rows[2 * t]'h2t :=
            (List.pairwise_iff_getElem.mp hrows_pw) (2 * (t - 1) + 1) (2 * t)
              (by simp; omega) (by simp [h2t]) (by omega)
          exact isRightmostArgmax_mono hTM hr_lt hrm_prev hcStar
      by_cases ht : t < oddAns.size
      · let tgt := oddAns[t]'ht
        have htgt_rm := hodd_rm t ht
        have hr_lt_next : rows[2 * t]'h2t < rows[2 * t + 1]'(by omega) :=
          (List.pairwise_iff_getElem.mp hrows_pw) (2 * t) (2 * t + 1)
            (by simp [h2t]) (by simp; omega) (by omega)
        have hcStar_le_tgt : cStar ≤ tgt := isRightmostArgmax_mono hTM hr_lt_next hcStar htgt_rm
        have htgt_mem := htgt_rm.1
        rw [List.mem_iff_getElem] at htgt_mem
        obtain ⟨hiIdx, hhi_l, hhi_eq⟩ := htgt_mem
        have hhi_lt : hiIdx < cols.size := by simpa using hhi_l
        have hhi_eq' : cols[hiIdx]'hhi_lt = tgt := by simpa using hhi_eq
        have hp_le_hi : p ≤ hiIdx := by
          by_contra hnot
          have hgt : cols[hiIdx]'hhi_lt < cols[p]'hp :=
            (List.pairwise_iff_getElem.mp hcols_pw) hiIdx p (by simp [hhi_lt]) (by simp [hp])
              (by omega)
          rw [hhi_eq'] at hgt
          exact not_lt_of_ge (le_trans hcStar_ge_p hcStar_le_tgt) hgt
        have hscan := scanRangeLoop_spec oracle cCost horacle (rows[2 * t]'h2t) cols hcols_pw
          (some tgt) hiIdx hhi_lt hhi_eq' (hiIdx - p) p rfl hp_le_hi none (fun _ _ h => by cases h)
        set scanOut := scanRangeLoop oracle (rows[2 * t]'h2t) cols (some tgt) p none
        obtain ⟨hpnext_eq, ⟨bc, bv, hopt_eq, hbv_eq, _, hrange_bc, hmem_bc⟩, hscan_t⟩ := hscan
        have hbc_in : bc ∈ cols.toList := by
          rcases hmem_bc with ⟨_, _, h, _⟩ | ⟨u, hu, _, _, rfl⟩
          · cases h
          · rw [← Array.getElem_toList]; exact List.getElem_mem _
        have hbc_eq : bc = cStar :=
          scan_best_eq_rightmost hcols_pw hp hhi_lt hcStar hcStar_ge_p
            (hhi_eq'.symm ▸ hcStar_le_tgt) (by simpa [hbv_eq] using hrange_bc) hbc_in
        have hbc_rm : IsRightmostArgmax A cols.toList (rows[2 * t]'h2t) bc := hbc_eq ▸ hcStar
        let acc1 := (acc.push bc).push tgt
        have hacc1_sz : acc1.size = 2 * (t + 1) := by simp [acc1, hacc_sz]; omega
        have hprev1 : ∀ (j : ℕ) (hj : j < 2 * (t + 1)),
            IsRightmostArgmax A cols.toList (rows[j]'(by omega)) (acc1[j]'(by omega)) := by
          intro j hj
          by_cases hj1 : j < 2 * t
          · rw [Array.getElem_push_lt (by simp [hacc_sz]; omega),
              Array.getElem_push_lt (by omega)]
            exact hprev j hj1
          · by_cases hj2 : j = 2 * t
            · subst j
              rw [Array.getElem_push_lt (by simp [hacc_sz]),
                show (acc.push bc)[2 * t]'(by simp [hacc_sz]) = bc by simp [← hacc_sz]]
              exact hbc_rm
            · have hj3 : j = 2 * t + 1 := by omega
              subst j
              have hszp : (acc.push bc).size = 2 * t + 1 := by simp [hacc_sz]
              have hget : acc1[2 * t + 1]'(by omega) = tgt := by
                simp only [acc1, ← hszp, Array.getElem_push_eq]
              rw [hget]; exact htgt_rm
        have hrec := ih (rows.size - 2 * (t + 1)) (by omega) (t + 1) rfl (by omega)
          hiIdx hhi_lt acc1 hacc1_sz hprev1 (fun h => by omega)
          (fun _ => by simpa using hhi_eq')
        set recOut := smawkInterpLoopAux oracle rows cols fallback oddAns (t + 1) hiIdx acc1
        have hret_step : (smawkInterpLoopAux oracle rows cols fallback oddAns t p acc).ret =
            recOut.ret := by
          rw [smawkInterpLoopAux]
          simp only [h2t, ht, ↓reduceDIte, TimeM.ret_bind, tgt, scanOut, hpnext_eq, hopt_eq, acc1,
            recOut]
        have htime_step : (smawkInterpLoopAux oracle rows cols fallback oddAns t p acc).time =
            2 + scanOut.time + recOut.time := by
          rw [smawkInterpLoopAux]
          simp only [h2t, ht, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick, tgt, scanOut,
            hpnext_eq, hopt_eq, acc1, recOut, Nat.add_assoc]
        dsimp only; simp only [hret_step, htime_step]
        refine ⟨hrec.1, hrec.2.1, ?_⟩
        have ht_r := hrec.2.2
        have hsub1 : cols.size - p = (hiIdx - p) + (cols.size - hiIdx) := by
          clear hbc_in hmem_bc hrange_bc; omega
        have hsub2 : d = (rows.size - 2 * (t + 1)) + 2 := by
          clear hbc_in hmem_bc hrange_bc; omega
        nlinarith
      · have hlast_eq : 2 * t + 1 = rows.size := by omega
        have hscan := scanRangeLoop_spec oracle cCost horacle (rows[2 * t]'h2t) cols hcols_pw
          none (cols.size - 1) (by omega) rfl (cols.size - 1 - p) p rfl (by omega) none
          (fun _ _ h => by cases h)
        set scanOut := scanRangeLoop oracle (rows[2 * t]'h2t) cols none p none
        obtain ⟨_, ⟨bc, bv, hopt_eq, hbv_eq, _, hrange_bc, hmem_bc⟩, hscan_t⟩ := hscan
        have hbc_in : bc ∈ cols.toList := by
          rcases hmem_bc with ⟨_, _, h, _⟩ | ⟨u, hu, _, _, rfl⟩
          · cases h
          · rw [← Array.getElem_toList]; exact List.getElem_mem _
        have hcStar_le_last : cStar ≤ cols[cols.size - 1]'(by omega) := by
          have hmem := hcStar.1
          rw [List.mem_iff_getElem] at hmem
          obtain ⟨u, hu, rfl⟩ := hmem
          by_cases heq : u = cols.size - 1
          · subst heq; simp
          · exact le_of_lt ((List.pairwise_iff_getElem.mp hcols_pw) u (cols.size - 1)
              hu (by simp; omega) (by simp at hu; omega))
        have hbc_eq : bc = cStar :=
          scan_best_eq_rightmost hcols_pw hp (by omega) hcStar hcStar_ge_p hcStar_le_last
            (by simpa [hbv_eq] using hrange_bc) hbc_in
        have hbc_rm : IsRightmostArgmax A cols.toList (rows[2 * t]'h2t) bc := hbc_eq ▸ hcStar
        have hret_step : (smawkInterpLoopAux oracle rows cols fallback oddAns t p acc).ret =
            acc.push bc := by
          rw [smawkInterpLoopAux]
          simp only [h2t, ht, ↓reduceDIte, TimeM.ret_bind, TimeM.ret_pure, scanOut, hopt_eq]
        have htime_step : (smawkInterpLoopAux oracle rows cols fallback oddAns t p acc).time =
            1 + scanOut.time := by
          rw [smawkInterpLoopAux]
          simp only [h2t, ht, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
            scanOut, hopt_eq, Nat.add_zero]
        dsimp only; simp only [hret_step, htime_step]
        refine ⟨by simp [hacc_sz, hlast_eq], fun j hj => ?_, ?_⟩
        · by_cases hlt' : j < 2 * t
          · rw [Array.getElem_push_lt (by omega)]; exact hprev j hlt'
          · have hjeq : j = 2 * t := by omega
            subst j
            rw [show (acc.push bc)[2 * t]'(by simp [hacc_sz]) = bc by simp [← hacc_sz]]
            exact hbc_rm
        · have hsub1 : cols.size - 1 - p + 1 = cols.size - p := sub_one_sub_add_one hp
          have hsub2 : d = 1 := eq_one_of_sub_eq hrem hlast_eq
          nlinarith
    · have hret_step : (smawkInterpLoopAux oracle rows cols fallback oddAns t p acc).ret = acc := by
        rw [smawkInterpLoopAux]; simp [h2t]
      have htime_step : (smawkInterpLoopAux oracle rows cols fallback oddAns t p acc).time = 0 := by
        rw [smawkInterpLoopAux]; simp [h2t]
      dsimp only; simp only [hret_step, htime_step]
      exact ⟨by omega, fun j hj => hprev j (by omega), Nat.zero_le _⟩

private def listToArrayTimeM {β : Type*} (xs : List β) : TimeM ℕ (Array β) := do
  TimeM.tick xs.length
  return xs.toArray

/-- Oracle-parameterized **SMAWK** algorithm (`\label{lem:ak}`, `main.tex:537-541`): given an
entry oracle for a totally monotone matrix `A`, strictly increasing `rows` and non-empty strictly
increasing `cols`, computes the unique rightmost argmax column for every row in `rows`. -/
def smawk (oracle : Fin m → Fin n → TimeM ℕ γ) (rows : Array (Fin m)) (cols : List (Fin n)) :
    TimeM ℕ (Array (Fin n)) :=
  if _h : rows.size = 0 then
    pure #[]
  else
    match cols with
    | [] => pure #[]
    | c0 :: _ => do
      let cols' ← smawkReduce oracle rows cols
      let colsArr ← listToArrayTimeM cols'
      let oddOut := extractOddRowsLoop rows 0 #[]
      TimeM.tick oddOut.time
      let oddAns ← smawk oracle oddOut.ret cols'
      smawkInterpLoopAux oracle rows colsArr c0 oddAns 0 0 #[]
termination_by rows.size
decreasing_by
  have hsz := extractOddRowsLoop_size rows 0 #[]
  simp only [Array.size_empty, Nat.zero_add, Nat.sub_zero] at hsz
  rw [hsz]
  omega

/-- Specification of `smawk`: returns an array of size `rows.size` where entry `i` is the unique
rightmost argmax of row `rows[i]` over `cols`, in at most
`(4 * cCost + 4) * cols.length + (12 * cCost + 26) * rows.size` ticks. -/
theorem smawk_spec {A : Fin m → Fin n → γ} (hTM : IsTotallyMonotone A)
    (oracle : Fin m → Fin n → TimeM ℕ γ) (cCost : ℕ)
    (horacle : ∀ i j, (oracle i j).ret = A i j ∧ (oracle i j).time ≤ cCost) :
    ∀ (rSz : ℕ) (rows : Array (Fin m)), rows.size = rSz →
      rows.toList.Pairwise (· < ·) →
      ∀ (cols : List (Fin n)), cols ≠ [] → cols.Pairwise (· < ·) →
      let out := smawk oracle rows cols
      ∃ (hout_sz : out.ret.size = rows.size),
        (∀ (i : ℕ) (hi : i < rows.size),
          IsRightmostArgmax A cols (rows[i]'hi) (out.ret[i]'(hout_sz.symm ▸ hi))) ∧
        out.time ≤ (4 * cCost + 4) * cols.length + (12 * cCost + 26) * rows.size := by
  intro rSz
  induction rSz using Nat.strong_induction_on with
  | _ rSz ih =>
    intro rows hsz hrows_pw cols hne hcols_pw
    by_cases h0 : rows.size = 0
    · have hret : (smawk oracle rows cols).ret = #[] := by rw [smawk.eq_def]; simp [h0]
      have htime : (smawk oracle rows cols).time = 0 := by rw [smawk.eq_def]; simp [h0]
      dsimp only; rw [hret, htime]
      exact ⟨by simp [h0], fun i hi => by omega, Nat.zero_le _⟩
    · cases cols with
      | nil => exact absurd rfl hne
      | cons c0 cs =>
        have hrows_pos : 0 < rows.size := by omega
        have hred := smawkReduce_spec hTM oracle cCost horacle rows hrows_pos hrows_pw (c0 :: cs)
          hcols_pw
        set redOut := smawkReduce oracle rows (c0 :: cs)
        set cols' := redOut.ret
        have hcols'_ne : cols' ≠ [] := by
          obtain ⟨c1, hc1⟩ := exists_isRightmostArgmax A hne (rows[0]'hrows_pos)
          have hmem : c1 ∈ cols' := hred.2.2.2.1 0 hrows_pos c1 hc1
          intro hnil; rw [hnil] at hmem; simp at hmem
        set arrOut := listToArrayTimeM cols'
        set colsArr := arrOut.ret
        have hcolsArr_eq : colsArr = cols'.toArray := by simp [colsArr, arrOut, listToArrayTimeM]
        have hcolsArr_pos : 0 < colsArr.size := by
          rw [hcolsArr_eq, List.size_toArray]
          exact List.length_pos_of_ne_nil hcols'_ne
        have hcolsArr_toList : colsArr.toList = cols' := by rw [hcolsArr_eq]
        have hodd := extractOddRowsLoop_spec rows (rows.size / 2) 0 (by omega) (Nat.zero_le _)
          #[] rfl (fun _ h => by omega)
        set oddOut := extractOddRowsLoop rows 0 #[]
        set oddRows := oddOut.ret
        have hodd_pw : oddRows.toList.Pairwise (· < ·) := by
          rw [List.pairwise_iff_getElem]
          intro a b ha hb hab
          simp only [Array.length_toList] at ha hb
          have ha' : a < rows.size / 2 := by rw [← hodd.1]; exact ha
          have hb' : b < rows.size / 2 := by rw [← hodd.1]; exact hb
          simp only [Array.getElem_toList]
          rw [hodd.2.1 a ha', hodd.2.1 b hb']
          exact (List.pairwise_iff_getElem.mp hrows_pw) (2 * a + 1) (2 * b + 1)
            (by simp; omega) (by simp; omega) (by omega)
        have hrec := ih oddRows.size (by rw [hodd.1]; omega) oddRows rfl hodd_pw cols'
          hcols'_ne hred.2.1
        set recOut := smawk oracle oddRows cols'
        obtain ⟨hrec_sz, hrec_rm, hrec_t⟩ := hrec
        have hodd_ans_sz : recOut.ret.size = rows.size / 2 := hrec_sz.trans hodd.1
        have hodd_ans_rm : ∀ (j : ℕ) (hj : j < recOut.ret.size),
            IsRightmostArgmax A colsArr.toList (rows[2 * j + 1]'(by omega)) (recOut.ret[j]'hj) := by
          intro j hj
          have hj' : j < oddRows.size := by omega
          have h1 := hrec_rm j hj'
          rw [hodd.2.1 j (by omega)] at h1
          simpa [hcolsArr_toList] using h1
        have hinterp := smawkInterpLoopAux_spec hTM oracle cCost horacle rows hrows_pw colsArr
          hcolsArr_pos (hcolsArr_toList.symm ▸ hred.2.1) c0 recOut.ret hodd_ans_sz hodd_ans_rm
          rows.size 0 (by omega) (Nat.zero_le _) 0 hcolsArr_pos #[] rfl (fun _ h => by omega)
          (fun _ => rfl) (fun h => by omega)
        set interpOut := smawkInterpLoopAux oracle rows colsArr c0 recOut.ret 0 0 #[]
        have hret : (smawk oracle rows (c0 :: cs)).ret = interpOut.ret := by
          rw [smawk.eq_def]
          simp only [h0, ↓reduceDIte, TimeM.ret_bind, redOut, cols', arrOut, colsArr, oddOut,
            oddRows, recOut, interpOut]
        have htime : (smawk oracle rows (c0 :: cs)).time =
            redOut.time + (arrOut.time + (oddOut.time + (recOut.time + interpOut.time))) := by
          rw [smawk.eq_def]
          simp only [h0, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick, redOut, cols', arrOut,
            colsArr, oddOut, oddRows, recOut, interpOut]
        dsimp only; rw [hret, htime]
        refine ⟨hinterp.1, fun i hi => ?_, ?_⟩
        · obtain ⟨cStar, hcStar⟩ := exists_isRightmostArgmax A hne (rows[i]'hi)
          have hcStar_in : cStar ∈ cols' := hred.2.2.2.1 i hi cStar hcStar
          have hcStar_sub : IsRightmostArgmax A cols' (rows[i]'hi) cStar :=
            isRightmostArgmax_of_subset hred.2.2.1 hcStar hcStar_in
          have hgot := hinterp.2.1 i hi
          rw [hcolsArr_toList] at hgot
          have heq : interpOut.ret[i]'(hinterp.1.symm ▸ hi) = cStar :=
            isRightmostArgmax_unique hgot hcStar_sub
          rw [heq]; exact hcStar
        · have ht_red : redOut.time ≤ (4 * cCost + 4) * (c0 :: cs).length := hred.2.2.2.2
          have ht_arr : arrOut.time = cols'.length := by simp [arrOut, listToArrayTimeM]
          have ht_odd : oddOut.time = rows.size / 2 := hodd.2.2
          have ht_rec : recOut.time ≤ (4 * cCost + 4) * cols'.length +
              (12 * cCost + 26) * (rows.size / 2) := by rwa [hodd.1] at hrec_t
          have ht_int : interpOut.time ≤ (cols'.length + rows.size) * (cCost + 1) +
              2 * rows.size := by
            have h1 := hinterp.2.2
            have hszc : colsArr.size = cols'.length := by rw [hcolsArr_eq]; simp
            simpa [hszc] using h1
          have hcl_le : cols'.length ≤ rows.size := hred.1
          have hdiv : 2 * (rows.size / 2) ≤ rows.size := Nat.mul_div_le rows.size 2
          nlinarith

end SMAWK

section Lemma4AndCorollary1

variable {β γ : Type*} {m n : ℕ}

private def buildFinRangeTimeM (k : ℕ) : TimeM ℕ (List (Fin k)) := do
  TimeM.tick k
  return List.finRange k

private def buildFinArrayTimeM (k : ℕ) : TimeM ℕ (Array (Fin k)) := do
  TimeM.tick k
  return Array.ofFn id

private def resolveRowMaximaLoop (oracle : Fin m → Fin n → TimeM ℕ (Option γ))
    (cols : Array (Fin n)) (cur : ℕ) (acc : Array (Option (Fin n × γ))) :
    TimeM ℕ (Array (Option (Fin n × γ))) :=
  if h : cur < m then do
    if hc : cur < cols.size then do
      let j := cols[cur]'hc
      let o := oracle ⟨cur, h⟩ j
      TimeM.tick (1 + o.time)
      resolveRowMaximaLoop oracle cols (cur + 1) (acc.push (o.ret.map fun v => (j, v)))
    else do
      TimeM.tick 1
      resolveRowMaximaLoop oracle cols (cur + 1) (acc.push none)
  else
    pure acc
termination_by m - cur

private theorem resolveRowMaximaLoop_size (oracle : Fin m → Fin n → TimeM ℕ (Option γ))
    (cols : Array (Fin n)) :
    ∀ (cur : ℕ) (acc : Array (Option (Fin n × γ))),
      (resolveRowMaximaLoop oracle cols cur acc).ret.size = acc.size + (m - cur) := by
  intro cur
  induction hrem : m - cur generalizing cur with
  | zero =>
    intro acc
    have hnot : ¬ cur < m := by omega
    rw [resolveRowMaximaLoop]; simp [hnot]
  | succ d ih =>
    intro acc
    have hlt : cur < m := by omega
    rw [resolveRowMaximaLoop]
    simp only [hlt, ↓reduceDIte]
    split_ifs <;> (simp only [TimeM.ret_bind]; rw [ih (cur + 1) (by omega) _]; simp; omega)

private theorem resolveRowMaximaLoop_spec {A : Fin m → Fin n → Option γ}
    (oracle : Fin m → Fin n → TimeM ℕ (Option γ)) (cCost : ℕ)
    (horacle : ∀ i j, (oracle i j).ret = A i j ∧ (oracle i j).time ≤ cCost)
    (cols : Array (Fin n)) (hcols_sz : cols.size = m) :
    ∀ (d cur : ℕ), m - cur = d → ∀ (hcur : cur ≤ m)
      (acc : Array (Option (Fin n × γ))) (hacc : acc.size = cur),
      (∀ (i : Fin m) (hi : i.val < cur),
        acc[i.val]'(by omega) = (A i (cols[i.val]'(by omega))).map fun v =>
          (cols[i.val]'(by omega), v)) →
      let out := resolveRowMaximaLoop oracle cols cur acc
      out.ret.size = m ∧
        (∀ (i : Fin m),
          out.ret[i.val]'(by rw [resolveRowMaximaLoop_size]; omega) =
            (A i (cols[i.val]'(by omega))).map fun v => (cols[i.val]'(by omega), v)) ∧
        out.time ≤ d * (cCost + 1) := by
  intro d
  induction d with
  | zero =>
    intro cur hrem hcur acc hacc hprev
    have hnot : ¬ cur < m := by omega
    have hret : (resolveRowMaximaLoop oracle cols cur acc).ret = acc := by
      rw [resolveRowMaximaLoop]; simp [hnot]
    have htime : (resolveRowMaximaLoop oracle cols cur acc).time = 0 := by
      rw [resolveRowMaximaLoop]; simp [hnot]
    dsimp only; simp only [hret, htime]
    exact ⟨by omega, fun i => hprev i (by omega), Nat.zero_le _⟩
  | succ d ih =>
    intro cur hrem hcur acc hacc hprev
    have hlt : cur < m := by omega
    have hclt : cur < cols.size := by omega
    let j := cols[cur]'hclt
    let entry := (A ⟨cur, hlt⟩ j).map fun v => (j, v)
    have hrec := ih (cur + 1) (by omega) (by omega) (acc.push entry) (by simp [hacc])
      (fun i hi => by
        by_cases hlt' : i.val < cur
        · rw [Array.getElem_push_lt (by omega)]; exact hprev i hlt'
        · have heq : i.val = cur := by omega
          have hi_eq : i = ⟨cur, hlt⟩ := Fin.ext heq
          subst hi_eq; simp only [← hacc, Array.getElem_push_eq, entry, j])
    have hret : (resolveRowMaximaLoop oracle cols cur acc).ret =
        (resolveRowMaximaLoop oracle cols (cur + 1) (acc.push entry)).ret := by
      rw [resolveRowMaximaLoop]
      simp only [hlt, hclt, ↓reduceDIte, TimeM.ret_bind, (horacle ⟨cur, hlt⟩ j).1, j, entry]
    have htime : (resolveRowMaximaLoop oracle cols cur acc).time =
        1 + (oracle ⟨cur, hlt⟩ j).time +
          (resolveRowMaximaLoop oracle cols (cur + 1) (acc.push entry)).time := by
      rw [resolveRowMaximaLoop]
      simp only [hlt, hclt, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick, (horacle ⟨cur, hlt⟩ j).1,
        j, entry, Nat.add_assoc]
    dsimp only; simp only [hret, htime]
    refine ⟨hrec.1, hrec.2.1, ?_⟩
    have ht1 := (horacle ⟨cur, hlt⟩ j).2
    have htr := hrec.2.2
    nlinarith

/-- **Lemma 4 Algorithm** (`\label{lem:ak}`, `main.tex:538-541`): finds all row maxima of a
partial reverse falling staircase totally monotone matrix using oracle-parameterized SMAWK. -/
def revFallingStaircaseRowMaxima [LinearOrder γ]
    (oracle : Fin m → Fin n → TimeM ℕ (Option γ)) : TimeM ℕ (Array (Option (Fin n × γ))) :=
  if _hn : n = 0 then do
    TimeM.tick m
    return Array.replicate m none
  else do
    let rowsOut := buildFinArrayTimeM m
    let colsOut := buildFinRangeTimeM n
    let extOracle : Fin m → Fin n → TimeM ℕ (ExtEntry γ) := fun i j => do
      let vOpt ← oracle i j
      return match vOpt with | some v => ExtEntry.val v | none => ExtEntry.blank j.val
    let smOut := smawk extOracle rowsOut.ret colsOut.ret
    let resOut := resolveRowMaximaLoop oracle smOut.ret 0 #[]
    TimeM.tick (rowsOut.time + colsOut.time + smOut.time + resOut.time)
    return resOut.ret

/-- **Lemma 4** (`\label{lem:ak}`, `main.tex:538-541`): all row maxima of an `m × n` reverse
falling staircase totally monotone matrix `A` (accessed via an oracle taking at most `cCost` ticks
per entry) can be found in at most `(13 * cCost + 28) * m + (4 * cCost + 5) * n` ticks
($O((m + n)(c + 1))$, hence $O(n)$ for an $O(1)$-time oracle on an $n \times n$ matrix). -/
theorem revFallingStaircase_rowMaxima_spec [LinearOrder γ]
    {A : Fin m → Fin n → Option γ} (hA : IsRevFallingStaircaseTM A)
    (oracle : Fin m → Fin n → TimeM ℕ (Option γ)) (cCost : ℕ)
    (horacle : ∀ i j, (oracle i j).ret = A i j ∧ (oracle i j).time ≤ cCost) :
    let out := revFallingStaircaseRowMaxima oracle
    ∃ (hsz : out.ret.size = m),
      (∀ i : Fin m,
        match out.ret[i.val]'(hsz.symm ▸ i.isLt) with
        | none => ∀ j : Fin n, A i j = none
        | some (jStar, vStar) =>
          A i jStar = some vStar ∧ ∀ (j : Fin n) (v : γ), A i j = some v → v ≤ vStar) ∧
      out.time ≤ (13 * cCost + 28) * m + (4 * cCost + 5) * n := by
  by_cases hn0 : n = 0
  · subst hn0
    have hret : (revFallingStaircaseRowMaxima oracle).ret = Array.replicate m none := by
      simp [revFallingStaircaseRowMaxima]
    have htime : (revFallingStaircaseRowMaxima oracle).time = m := by
      simp [revFallingStaircaseRowMaxima]
    dsimp only; rw [hret, htime]
    refine ⟨by simp, fun i => ?_, by nlinarith⟩
    simp only [Array.getElem_replicate]
    intro j; exact Fin.elim0 j
  · let extOracle : Fin m → Fin n → TimeM ℕ (ExtEntry γ) := fun i j => do
      let vOpt ← oracle i j
      return match vOpt with | some v => ExtEntry.val v | none => ExtEntry.blank j.val
    have hext_spec : ∀ i j, (extOracle i j).ret = embedRevStaircase A i j ∧
        (extOracle i j).time ≤ cCost := by
      intro i j
      simp [extOracle, embedRevStaircase, (horacle i j).1, (horacle i j).2]
    have hTM : IsTotallyMonotone (embedRevStaircase A) :=
      embedRevStaircase_isTotallyMonotone hA
    have hrows_pw : (Array.ofFn (id : Fin m → Fin m)).toList.Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [Array.length_toList, Array.size_ofFn] at ha hb
      simp [hab]
    have hcols_ne : List.finRange n ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hcols_pw : (List.finRange n).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [List.length_finRange] at ha hb
      simp [Fin.lt_def, hab]
    have hsmawk := smawk_spec hTM extOracle cCost hext_spec m (Array.ofFn id) (by simp)
      hrows_pw (List.finRange n) hcols_ne hcols_pw
    set smOut := smawk extOracle (Array.ofFn id) (List.finRange n)
    obtain ⟨hsm_sz, hsm_rm, hsm_t⟩ := hsmawk
    have hsm_sz' : smOut.ret.size = m := by simpa using hsm_sz
    have hres := resolveRowMaximaLoop_spec oracle cCost horacle smOut.ret hsm_sz'
      m 0 (by omega) (Nat.zero_le m) #[] rfl (fun _ h => by omega)
    set resOut := resolveRowMaximaLoop oracle smOut.ret 0 #[]
    have hret : (revFallingStaircaseRowMaxima oracle).ret = resOut.ret := by
      simp [revFallingStaircaseRowMaxima, hn0, buildFinArrayTimeM, buildFinRangeTimeM, extOracle,
        smOut, resOut]
    have htime : (revFallingStaircaseRowMaxima oracle).time =
        m + n + smOut.time + resOut.time := by
      simp [revFallingStaircaseRowMaxima, hn0, buildFinArrayTimeM, buildFinRangeTimeM, extOracle,
        smOut, resOut]
    dsimp only; rw [hret, htime]
    refine ⟨hres.1, fun i => ?_, ?_⟩
    · have hget := hres.2.1 i
      rw [hget]
      let jStar := smOut.ret[i.val]'(by omega)
      have hrm : IsRightmostArgmax (embedRevStaircase A) (List.finRange n) i jStar := by
        have h1 := hsm_rm i.val (by simp)
        simpa [jStar] using h1
      cases hval : A i jStar with
      | none =>
        simp only [Option.map_none]
        intro j
        cases hjv : A i j with
        | none => rfl
        | some v =>
          have hle := hrm.2.1 j (List.mem_finRange j)
          unfold embedRevStaircase at hle
          rw [hjv, hval] at hle
          exact False.elim hle
      | some vStar =>
        simp only [Option.map_some]
        refine ⟨hval, fun j v hjv => ?_⟩
        have hle := hrm.2.1 j (List.mem_finRange j)
        unfold embedRevStaircase at hle
        rw [hjv, hval] at hle
        exact hle
    · have ht1 : smOut.time ≤ (4 * cCost + 4) * n + (12 * cCost + 26) * m := by
        simpa using hsm_t
      have ht2 : resOut.time ≤ m * (cCost + 1) := hres.2.2
      nlinarith

/-- **Corollary 1 Algorithm** (`\label{cor:am}`, `main.tex:545-548`): finds all column maxima of a
falling staircase anti-Monge matrix by transposing and invoking `revFallingStaircaseRowMaxima`. -/
def fallingStaircaseColMaxima [LinearOrder β]
    (oracle : Fin m → Fin n → TimeM ℕ (Option β)) : TimeM ℕ (Array (Option (Fin m × β))) :=
  revFallingStaircaseRowMaxima (fun (j : Fin n) (i : Fin m) => oracle i j)

/-- **Corollary 1** (`\label{cor:am}`, `main.tex:545-548`): all column maxima of an `m × n`
falling staircase anti-Monge matrix `A` (accessed via an oracle taking at most `cCost` ticks per
entry) can be found in at most `(13 * cCost + 28) * n + (4 * cCost + 5) * m` ticks
($O((m + n)(c + 1))$, hence $O(n)$ for an $O(1)$-time oracle on an $n \times n$ matrix, and
$O((m + n) \log N)$ for an $O(\log N)$-time oracle as in Lemma 8). -/
theorem fallingStaircase_colMaxima_spec [AddCommMonoid β] [LinearOrder β]
    [IsOrderedCancelAddMonoid β]
    {A : Fin m → Fin n → Option β} (hA : IsFallingStaircaseAntiMonge A)
    (oracle : Fin m → Fin n → TimeM ℕ (Option β)) (cCost : ℕ)
    (horacle : ∀ i j, (oracle i j).ret = A i j ∧ (oracle i j).time ≤ cCost) :
    let out := fallingStaircaseColMaxima oracle
    ∃ (hsz : out.ret.size = n),
      (∀ j : Fin n,
        match out.ret[j.val]'(hsz.symm ▸ j.isLt) with
        | none => ∀ i : Fin m, A i j = none
        | some (iStar, vStar) =>
          A iStar j = some vStar ∧ ∀ (i : Fin m) (v : β), A i j = some v → v ≤ vStar) ∧
      out.time ≤ (13 * cCost + 28) * n + (4 * cCost + 5) * m :=
  revFallingStaircase_rowMaxima_spec
    (transpose_isRevFallingStaircaseTM_of_fallingStaircaseAntiMonge hA)
    (fun j i => oracle i j) cCost (fun j i => horacle i j)

end Lemma4AndCorollary1

end Papers.arxiv_1810_07422

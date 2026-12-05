module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Chyzak, Karen Yeats, "Bijections
   Between Łukasiewicz Walks and Generalized Tandem Walks", arXiv:1810.04117,
   https://arxiv.org/abs/1810.04117. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_04117.SixStep
public import Papers.arxiv_1810_04117.RaisingGeneral

/-!
# Raising Algorithms for the 3-Step Model and Eu–Fu–Hou–Hsu Comparison
(`arXiv:1810.04117`, Sections 6.1–6.2)

Formalizes Sections 6.1–6.2 of Frédéric Chyzak and Karen Yeats,
*Bijections Between Łukasiewicz Walks and Generalized Tandem Walks* (`arXiv:1810.04117`):

1. **Raising in the 3-step model (Section 6.1, lines 2600–2670)**:
   the 5-letter augmented alphabet `Raise3Letter`, forward raising procedure `raise3Step` /
   `raise3Run` / `raise3` (Figure 15), the alternative in-place raisability characterization
   (lines 2637–2642), noncrossing of pairings within each raising class, and worked example
   `figRaisingEg` (Figure 16; exact agreement `raise3_eq_psi1` with $\psi$ is established in
   `Papers.arxiv_1810_04117.RaisingSym`).
2. **Eu–Fu–Hou–Hsu 3-pass algorithm (Section 6.2, lines 2672–2734)**:
   `EfhLetter`, passes `efhPass1`, `efhPass2`, `efhPass3`, full map `efh` (Figure 17), exact
   agreement `efh_eq_psi1` with $\psi$, comparison of pairings on `figRaisingEg` (Figure 18,
   showing crossing in `efh` vs noncrossing in `raise3`), and witness to the Pass 2 display
   discrepancy at line 2711.

## Source correspondence

- `sixsteps.tex`:
  - Section 6.1 (lines 2600–2670): `Raise3Letter`, `raise3`, `raise3_inplace_characterization`,
    `raise3_pairings_noncrossing`, `figRaisingEg_raise3_eq`.
  - Section 6.2 (lines 2672–2734): `EfhLetter`, `efhPass1`, `efhPass2`, `efhPass3`, `efh`,
    `efh_eq_psi1`, `figRaisingEg_pairings_differ`, `figRaisingEg_efh_pass2_witness`.

## Formalization notes

In Section 6.2 (`sixsteps.tex`, line 2711), the Pass 2 output on the worked example `figRaisingEg`
(Figure 16) is printed as `0, 1, -1, 0, 0, -1, W, W, -1`, whereas Pass 2 produces
`0, 1, -1, 1, 1, -1, W, W, -1` (exact pairings `[(1, 2), (3, 5), (4, 8)]`, which Pass 3 in
line 2715 acts upon to yield `0, 1, 0, 1, 1, 0, -1, -1, -1`), witnessed by
`figRaisingEg_efh_pass2_witness`.
-/

@[expose] public section

namespace Papers.arxiv_1810_04117

/-! ### Part 1: Raising in the 3-step model (Section 6.1) -/

/-- Five-letter augmented Motzkin alphabet `{1, 2, 3, 2^*, 3^*}` used during `raise3`
(`sixsteps.tex`, line 2602). -/
inductive Raise3Letter : Type
  | up : Raise3Letter
  | levelUnrais : Raise3Letter
  | levelRais : Raise3Letter
  | downUnrais : Raise3Letter
  | downRais : Raise3Letter
  deriving DecidableEq, Repr

namespace Raise3Letter

/-- Finite enumeration of `Raise3Letter` (`5` letters). -/
instance instFintype : Fintype Raise3Letter where
  elems := ⟨([.up, .levelUnrais, .levelRais, .downUnrais, .downRais] : List Raise3Letter),
    by decide⟩
  complete x := by cases x <;> simp

@[simp] theorem card_eq_five : Fintype.card Raise3Letter = 5 := by
  have h : (Finset.univ : Finset Raise3Letter) =
      {.up, .levelUnrais, .levelRais, .downUnrais, .downRais} := rfl
  simp [Fintype.card, h]

/-- Forget the raisability decoration, projecting onto `MotzkinStep`. -/
def toMotzkin : Raise3Letter → MotzkinStep
  | .up => .up
  | .levelUnrais => .level
  | .levelRais => .level
  | .downUnrais => .down
  | .downRais => .down

@[simp, grind =] theorem toMotzkin_up : toMotzkin .up = .up := rfl
@[simp, grind =] theorem toMotzkin_levelUnrais : toMotzkin .levelUnrais = .level := rfl
@[simp, grind =] theorem toMotzkin_levelRais : toMotzkin .levelRais = .level := rfl
@[simp, grind =] theorem toMotzkin_downUnrais : toMotzkin .downUnrais = .down := rfl
@[simp, grind =] theorem toMotzkin_downRais : toMotzkin .downRais = .down := rfl

end Raise3Letter

/-- Execution trace of `raise3` (Figure 15), recording the current augmented
word together with the `(targetPos, raiserPos)` pairings created by `southEast` (`levelPairings`)
and `west` (`downPairings`). -/
@[ext]
structure Raise3Trace : Type where
  /-- Current augmented word in `Raise3Letter*`. -/
  word : List Raise3Letter
  /-- Pairings `(i, j)` where `southEast` at `j` raised a `levelRais` at `i`. -/
  levelPairings : List (ℕ × ℕ)
  /-- Pairings `(i, j)` where `west` at `j` raised a `downRais` at `i`. -/
  downPairings : List (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Empty initial trace of `raise3`. -/
def Raise3Trace.empty : Raise3Trace := ⟨[], [], []⟩

theorem Raise3Trace.empty_def : Raise3Trace.empty = ⟨[], [], []⟩ := rfl
@[simp] theorem Raise3Trace.empty_word : Raise3Trace.empty.word = [] := rfl
@[simp] theorem Raise3Trace.empty_levelPairings : Raise3Trace.empty.levelPairings = [] := rfl
@[simp] theorem Raise3Trace.empty_downPairings : Raise3Trace.empty.downPairings = [] := rfl

/-- One forward step of the 3-step raising algorithm (Figure 15). -/
def raise3Step (tr : Raise3Trace) : TandemStep → Option Raise3Trace
  | .north => some ⟨tr.word ++ [.levelRais], tr.levelPairings, tr.downPairings⟩
  | .southEast =>
    match findRightmostPred? (fun x => decide (x = .levelRais)) tr.word with
    | none => none
    | some idx =>
      some ⟨tr.word.set idx .up ++ [.downRais],
        tr.levelPairings ++ [(idx, tr.word.length)], tr.downPairings⟩
  | .west =>
    match findRightmostPred? (fun x => decide (x = .downRais)) tr.word with
    | none => none
    | some idx =>
      some ⟨tr.word.set idx .levelUnrais ++ [.downUnrais],
        tr.levelPairings, tr.downPairings ++ [(idx, tr.word.length)]⟩

theorem raise3Step_def (tr : Raise3Trace) (a : TandemStep) :
    raise3Step tr a = match a with
      | .north => some ⟨tr.word ++ [.levelRais], tr.levelPairings, tr.downPairings⟩
      | .southEast =>
        match findRightmostPred? (fun x => decide (x = .levelRais)) tr.word with
        | none => none
        | some idx =>
          some ⟨tr.word.set idx .up ++ [.downRais],
            tr.levelPairings ++ [(idx, tr.word.length)], tr.downPairings⟩
      | .west =>
        match findRightmostPred? (fun x => decide (x = .downRais)) tr.word with
        | none => none
        | some idx =>
          some ⟨tr.word.set idx .levelUnrais ++ [.downUnrais],
            tr.levelPairings, tr.downPairings ++ [(idx, tr.word.length)]⟩ := by
  cases a <;> rfl

@[simp] theorem raise3Step_north (tr : Raise3Trace) :
    raise3Step tr .north = some ⟨tr.word ++ [.levelRais], tr.levelPairings, tr.downPairings⟩ :=
  rfl

theorem raise3Step_southEast (tr : Raise3Trace) :
    raise3Step tr .southEast =
      match findRightmostPred? (fun x => decide (x = .levelRais)) tr.word with
      | none => none
      | some idx =>
        some ⟨tr.word.set idx .up ++ [.downRais],
          tr.levelPairings ++ [(idx, tr.word.length)], tr.downPairings⟩ := rfl

theorem raise3Step_west (tr : Raise3Trace) :
    raise3Step tr .west =
      match findRightmostPred? (fun x => decide (x = .downRais)) tr.word with
      | none => none
      | some idx =>
        some ⟨tr.word.set idx .levelUnrais ++ [.downUnrais],
          tr.levelPairings, tr.downPairings ++ [(idx, tr.word.length)]⟩ := rfl

/-- Run `raise3Step` left-to-right starting from `tr`. -/
def raise3RunFrom (tr : Raise3Trace) : List TandemStep → Option Raise3Trace
  | [] => some tr
  | a :: wBar => (raise3Step tr a).bind fun tr' => raise3RunFrom tr' wBar

/-- Run `raise3Step` left-to-right from `Raise3Trace.empty`. -/
def raise3Run (wBar : List TandemStep) : Option Raise3Trace :=
  raise3RunFrom Raise3Trace.empty wBar

/-- Output Motzkin walk produced by the 3-step raising algorithm (Figure 15). -/
def raise3 (wBar : List TandemStep) : Option (List MotzkinStep) :=
  (raise3Run wBar).map fun tr => tr.word.map Raise3Letter.toMotzkin

@[simp] theorem raise3RunFrom_nil (tr : Raise3Trace) : raise3RunFrom tr [] = some tr := rfl
@[simp] theorem raise3RunFrom_cons (tr : Raise3Trace) (a : TandemStep) (wBar : List TandemStep) :
    raise3RunFrom tr (a :: wBar) = (raise3Step tr a).bind fun tr' => raise3RunFrom tr' wBar := rfl
theorem raise3Run_def (wBar : List TandemStep) :
    raise3Run wBar = raise3RunFrom Raise3Trace.empty wBar := rfl
@[simp] theorem raise3Run_nil : raise3Run [] = some Raise3Trace.empty := rfl
theorem raise3_def (wBar : List TandemStep) :
    raise3 wBar = (raise3Run wBar).map fun tr => tr.word.map Raise3Letter.toMotzkin := rfl

theorem raise3RunFrom_append (tr : Raise3Trace) (w₁ w₂ : List TandemStep) :
    raise3RunFrom tr (w₁ ++ w₂) =
      (raise3RunFrom tr w₁).bind fun tr₁ => raise3RunFrom tr₁ w₂ := by
  induction w₁ generalizing tr with
  | nil => simp
  | cons a _ ih =>
    simp only [List.cons_append, raise3RunFrom_cons]
    cases raise3Step tr a with
    | none => simp
    | some tr' => simp [ih tr']

theorem raise3Run_append (w₁ w₂ : List TandemStep) :
    raise3Run (w₁ ++ w₂) = (raise3Run w₁).bind fun tr₁ => raise3RunFrom tr₁ w₂ :=
  raise3RunFrom_append Raise3Trace.empty w₁ w₂

theorem raise3Run_step (wBar : List TandemStep) (a : TandemStep) :
    raise3Run (wBar ++ [a]) = (raise3Run wBar).bind fun tr => raise3Step tr a := by
  rw [raise3Run_append]
  cases raise3Run wBar with
  | none => rfl
  | some tr => simp

theorem raise3Step_length {tr tr' : Raise3Trace} {a : TandemStep}
    (h : raise3Step tr a = some tr') : tr'.word.length = tr.word.length + 1 := by
  cases a with
  | north => simp only [raise3Step, Option.some.injEq] at h; subst h; simp
  | southEast =>
    simp only [raise3Step] at h
    split at h <;> cases h; simp
  | west =>
    simp only [raise3Step] at h
    split at h <;> cases h; simp

theorem raise3RunFrom_length {tr tr' : Raise3Trace} {wBar : List TandemStep}
    (h : raise3RunFrom tr wBar = some tr') : tr'.word.length = tr.word.length + wBar.length := by
  induction wBar generalizing tr with
  | nil => simp only [raise3RunFrom_nil, Option.some.injEq] at h; subst h; simp
  | cons a wBar ih =>
    simp only [raise3RunFrom_cons] at h
    cases hs : raise3Step tr a with
    | none => rw [hs] at h; simp at h
    | some tr₁ =>
      rw [hs] at h; simp only [Option.bind_some] at h
      have := raise3Step_length hs; have := ih h; simp only [List.length_cons]; omega

theorem raise3Run_length {tr : Raise3Trace} {wBar : List TandemStep}
    (h : raise3Run wBar = some tr) : tr.word.length = wBar.length := by
  simpa [Raise3Trace.empty] using raise3RunFrom_length h

/-- Noncrossing predicate on a list of chord pairs `(i, j)` (`i < j`): no two pairs satisfy
`e₁.1 < e₂.1 < e₁.2 < e₂.2`. -/
def PairingsNoncrossing (ps : List (ℕ × ℕ)) : Prop :=
  ∀ e₁ ∈ ps, ∀ e₂ ∈ ps, e₁.1 < e₂.1 → e₂.1 < e₁.2 → e₂.2 < e₁.2

private lemma raise3Run_invariants :
    ∀ (wBar : List TandemStep) {tr : Raise3Trace} (h : raise3Run wBar = some tr),
      tr.word.length = wBar.length ∧
      (∀ e ∈ tr.levelPairings, e.1 < e.2 ∧ e.2 < tr.word.length) ∧
      (∀ e ∈ tr.downPairings, e.1 < e.2 ∧ e.2 < tr.word.length) ∧
      PairingsNoncrossing tr.levelPairings ∧
      PairingsNoncrossing tr.downPairings ∧
      (∀ j (hj : j < wBar.length),
        (tr.word[j]'(by rw [raise3Run_length h]; exact hj) = .levelRais ↔
          (tr.word[j]'(by rw [raise3Run_length h]; exact hj)).toMotzkin = .level ∧
            wBar[j] = .north) ∧
        (tr.word[j]'(by rw [raise3Run_length h]; exact hj) = .levelUnrais ↔
          (tr.word[j]'(by rw [raise3Run_length h]; exact hj)).toMotzkin = .level ∧
            wBar[j] = .southEast) ∧
        (tr.word[j]'(by rw [raise3Run_length h]; exact hj) = .downRais ↔
          (tr.word[j]'(by rw [raise3Run_length h]; exact hj)).toMotzkin = .down ∧
            wBar[j] = .southEast) ∧
        (tr.word[j]'(by rw [raise3Run_length h]; exact hj) = .downUnrais ↔
          (tr.word[j]'(by rw [raise3Run_length h]; exact hj)).toMotzkin = .down ∧
            wBar[j] = .west) ∧
        (tr.word[j]'(by rw [raise3Run_length h]; exact hj) = .up → wBar[j] = .north)) ∧
      (∀ (i : ℕ) (hi : i < tr.word.length),
        tr.word[i] = .levelRais → ∀ e ∈ tr.levelPairings, e.2 < i ∨ i < e.1) ∧
      (∀ (i : ℕ) (hi : i < tr.word.length),
        tr.word[i] = .downRais → ∀ e ∈ tr.downPairings, e.2 < i ∨ i < e.1) := by
  intro wBar
  induction wBar using List.reverseRecOn with
  | nil =>
    intro tr h
    simp only [raise3Run_nil, Option.some.injEq] at h
    subst h
    refine ⟨rfl, by simp [Raise3Trace.empty], by simp [Raise3Trace.empty],
      by simp [PairingsNoncrossing, Raise3Trace.empty],
      by simp [PairingsNoncrossing, Raise3Trace.empty],
      fun j hj => by simp at hj,
      fun i hi => by simp [Raise3Trace.empty] at hi,
      fun i hi => by simp [Raise3Trace.empty] at hi⟩
  | append_singleton wBar a ih =>
    intro tr h
    rw [raise3Run_step] at h
    cases hr0 : raise3Run wBar with
    | none => rw [hr0] at h; simp at h
    | some tr0 =>
      rw [hr0] at h
      simp only [Option.bind_some] at h
      obtain ⟨ih_len, ih_lmem, ih_dmem, ih_lnc, ih_dnc, ih_inp, ih_lsep, ih_dsep⟩ := ih hr0
      cases a with
      | north =>
        simp only [raise3Step, Option.some.injEq] at h
        subst h
        refine ⟨by simp [ih_len],
          fun e he => by obtain ⟨h1, h2⟩ := ih_lmem e he; exact ⟨h1, by simp; omega⟩,
          fun e he => by obtain ⟨h1, h2⟩ := ih_dmem e he; exact ⟨h1, by simp; omega⟩,
          ih_lnc, ih_dnc, ?_, ?_, ?_⟩
        · intro j hj
          simp only [List.length_append, List.length_singleton] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · have hlt0 : j < tr0.word.length := by omega
            have hw1 : (tr0.word ++ [.levelRais])[j]'(by simp; omega) = tr0.word[j]'hlt0 :=
              List.getElem_append_left hlt0
            have hw2 : (wBar ++ [.north])[j]'(by simp; omega) = wBar[j]'hlt :=
              List.getElem_append_left hlt
            simpa [hw1, hw2] using ih_inp j hlt
          · have hw1 : (tr0.word ++ [.levelRais])[wBar.length]'(by simp [ih_len]) =
                .levelRais := by simp [ih_len]
            have hw2 : (wBar ++ [.north])[wBar.length]'(by simp) = .north := by simp
            simp [hw1, hw2]
        · intro i hi hlr e he
          simp only [List.length_append, List.length_singleton] at hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · have hlt0 : i < tr0.word.length := by omega
            rw [List.getElem_append_left hlt0] at hlr
            exact ih_lsep i hlt0 hlr e he
          · obtain ⟨_, he2⟩ := ih_lmem e he
            exact Or.inl (by omega)
        · intro i hi hdr e he
          simp only [List.length_append, List.length_singleton] at hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · have hlt0 : i < tr0.word.length := by omega
            rw [List.getElem_append_left hlt0] at hdr
            exact ih_dsep i hlt0 hdr e he
          · have hw1 : (tr0.word ++ [.levelRais])[tr0.word.length]'(by simp) = .levelRais := by
              simp
            rw [hw1] at hdr; cases hdr
      | southEast =>
        simp only [raise3Step] at h
        cases hf : findRightmostPred? (fun x => decide (x = .levelRais)) tr0.word with
        | none => rw [hf] at h; simp at h
        | some idx =>
          rw [hf] at h
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨hidx_lt, hidx_P, hidx_max⟩ := (findRightmostPred?_eq_some_iff _ _ idx).mp hf
          have hidx_eq : tr0.word[idx] = .levelRais := by simpa using hidx_P
          have hidx_in_w : idx < wBar.length := by omega
          have hidx_north : wBar[idx] = .north := ((ih_inp idx hidx_in_w).1.mp hidx_eq).2
          have hsep_idx := ih_lsep idx hidx_lt hidx_eq
          refine ⟨by simp [ih_len], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro e he
            rcases List.mem_append.mp he with he | he
            · obtain ⟨h1, h2⟩ := ih_lmem e he
              exact ⟨h1, by simp; omega⟩
            · rcases List.mem_singleton.mp he with rfl
              exact ⟨hidx_lt, by simp⟩
          · intro e he
            obtain ⟨h1, h2⟩ := ih_dmem e he
            exact ⟨h1, by simp; omega⟩
          · intro e₁ he₁ e₂ he₂ h12 h21
            rcases List.mem_append.mp he₁ with he₁ | he₁ <;>
            rcases List.mem_append.mp he₂ with he₂ | he₂
            · exact ih_lnc e₁ he₁ e₂ he₂ h12 h21
            · rcases List.mem_singleton.mp he₂ with rfl
              rcases hsep_idx e₁ he₁ with hlt | hgt <;> omega
            · rcases List.mem_singleton.mp he₁ with rfl
              obtain ⟨_, he2_lt⟩ := ih_lmem e₂ he₂
              rcases hsep_idx e₂ he₂ with hlt | hgt <;> omega
            · rcases List.mem_singleton.mp he₁ with rfl
              rcases List.mem_singleton.mp he₂ with rfl
              omega
          · exact ih_dnc
          · intro j hj
            simp only [List.length_append, List.length_singleton] at hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · have hlt0 : j < (tr0.word.set idx .up).length := by simp; omega
              have hw1 : ((tr0.word.set idx .up) ++ [.downRais])[j]'(by simp; omega) =
                  (tr0.word.set idx .up)[j]'hlt0 := List.getElem_append_left hlt0
              have hw2 : (wBar ++ [.southEast])[j]'(by simp; omega) = wBar[j]'hlt :=
                List.getElem_append_left hlt
              rw [hw1, hw2]
              by_cases hj_idx : j = idx
              · subst hj_idx
                simp [List.getElem_set_self, hidx_north]
              · rw [List.getElem_set_ne (Ne.symm hj_idx)]
                exact ih_inp j hlt
            · have hw1 : ((tr0.word.set idx .up) ++ [.downRais])[wBar.length]'(by
                  simp [ih_len]) = .downRais := by simp [ih_len]
              have hw2 : (wBar ++ [.southEast])[wBar.length]'(by simp) = .southEast := by simp
              simp [hw1, hw2]
          · intro i hi hlr e he
            simp only [List.length_append, List.length_singleton, List.length_set] at hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · have hlt0 : i < (tr0.word.set idx .up).length := by simp; omega
              rw [List.getElem_append_left hlt0] at hlr
              have hne : i ≠ idx := by
                rintro rfl
                rw [List.getElem_set_self] at hlr
                cases hlr
              rw [List.getElem_set_ne (Ne.symm hne)] at hlr
              rcases List.mem_append.mp he with he | he
              · exact ih_lsep i hlt hlr e he
              · rcases List.mem_singleton.mp he with rfl
                have hnot : decide (tr0.word[i] = Raise3Letter.levelRais) = true := by
                  simp [hlr]
                have hle : i ≤ idx := by
                  by_contra hgt; push Not at hgt
                  have hfalse := hidx_max i hlt hgt
                  simp [hnot] at hfalse
                exact Or.inr (lt_of_le_of_ne hle hne)
            · have hset_len : (tr0.word.set idx .up).length = tr0.word.length := List.length_set
              have hlast : ((tr0.word.set idx .up) ++ [.downRais])[tr0.word.length]'(by
                  simp [hset_len]) = .downRais := by simp [hset_len]
              rw [hlast] at hlr; cases hlr
          · intro i hi hdr e he
            simp only [List.length_append, List.length_singleton, List.length_set] at hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · have hlt0 : i < (tr0.word.set idx .up).length := by simp; omega
              rw [List.getElem_append_left hlt0] at hdr
              have hne : i ≠ idx := by
                rintro rfl
                rw [List.getElem_set_self] at hdr
                cases hdr
              rw [List.getElem_set_ne (Ne.symm hne)] at hdr
              exact ih_dsep i hlt hdr e he
            · obtain ⟨_, he2⟩ := ih_dmem e he
              exact Or.inl (by omega)
      | west =>
        simp only [raise3Step] at h
        cases hf : findRightmostPred? (fun x => decide (x = .downRais)) tr0.word with
        | none => rw [hf] at h; simp at h
        | some idx =>
          rw [hf] at h
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨hidx_lt, hidx_P, hidx_max⟩ := (findRightmostPred?_eq_some_iff _ _ idx).mp hf
          have hidx_eq : tr0.word[idx] = .downRais := by simpa using hidx_P
          have hidx_in_w : idx < wBar.length := by omega
          have hidx_se : wBar[idx] = .southEast := ((ih_inp idx hidx_in_w).2.2.1.mp hidx_eq).2
          have hsep_idx := ih_dsep idx hidx_lt hidx_eq
          refine ⟨by simp [ih_len], ?_, ?_, ih_lnc, ?_, ?_, ?_, ?_⟩
          · intro e he
            obtain ⟨h1, h2⟩ := ih_lmem e he
            exact ⟨h1, by simp; omega⟩
          · intro e he
            rcases List.mem_append.mp he with he | he
            · obtain ⟨h1, h2⟩ := ih_dmem e he
              exact ⟨h1, by simp; omega⟩
            · rcases List.mem_singleton.mp he with rfl
              exact ⟨hidx_lt, by simp⟩
          · intro e₁ he₁ e₂ he₂ h12 h21
            rcases List.mem_append.mp he₁ with he₁ | he₁ <;>
            rcases List.mem_append.mp he₂ with he₂ | he₂
            · exact ih_dnc e₁ he₁ e₂ he₂ h12 h21
            · rcases List.mem_singleton.mp he₂ with rfl
              rcases hsep_idx e₁ he₁ with hlt | hgt <;> omega
            · rcases List.mem_singleton.mp he₁ with rfl
              obtain ⟨_, he2_lt⟩ := ih_dmem e₂ he₂
              rcases hsep_idx e₂ he₂ with hlt | hgt <;> omega
            · rcases List.mem_singleton.mp he₁ with rfl
              rcases List.mem_singleton.mp he₂ with rfl
              omega
          · intro j hj
            simp only [List.length_append, List.length_singleton] at hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · have hlt0 : j < (tr0.word.set idx .levelUnrais).length := by simp; omega
              have hw1 : ((tr0.word.set idx .levelUnrais) ++ [.downUnrais])[j]'(by simp; omega) =
                  (tr0.word.set idx .levelUnrais)[j]'hlt0 := List.getElem_append_left hlt0
              have hw2 : (wBar ++ [.west])[j]'(by simp; omega) = wBar[j]'hlt :=
                List.getElem_append_left hlt
              rw [hw1, hw2]
              by_cases hj_idx : j = idx
              · subst hj_idx
                simp [List.getElem_set_self, hidx_se]
              · rw [List.getElem_set_ne (Ne.symm hj_idx)]
                exact ih_inp j hlt
            · have hw1 : ((tr0.word.set idx .levelUnrais) ++ [.downUnrais])[wBar.length]'(by
                  simp [ih_len]) = .downUnrais := by simp [ih_len]
              have hw2 : (wBar ++ [.west])[wBar.length]'(by simp) = .west := by simp
              simp [hw1, hw2]
          · intro i hi hlr e he
            simp only [List.length_append, List.length_singleton, List.length_set] at hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · have hlt0 : i < (tr0.word.set idx .levelUnrais).length := by simp; omega
              rw [List.getElem_append_left hlt0] at hlr
              have hne : i ≠ idx := by
                rintro rfl
                rw [List.getElem_set_self] at hlr
                cases hlr
              rw [List.getElem_set_ne (Ne.symm hne)] at hlr
              exact ih_lsep i hlt hlr e he
            · have hset_len : (tr0.word.set idx .levelUnrais).length = tr0.word.length :=
                List.length_set
              have hlast : ((tr0.word.set idx .levelUnrais) ++ [.downUnrais])[tr0.word.length]'(by
                  simp [hset_len]) = .downUnrais := by simp [hset_len]
              rw [hlast] at hlr; cases hlr
          · intro i hi hdr e he
            simp only [List.length_append, List.length_singleton, List.length_set] at hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · have hlt0 : i < (tr0.word.set idx .levelUnrais).length := by simp; omega
              rw [List.getElem_append_left hlt0] at hdr
              have hne : i ≠ idx := by
                rintro rfl
                rw [List.getElem_set_self] at hdr
                cases hdr
              rw [List.getElem_set_ne (Ne.symm hne)] at hdr
              rcases List.mem_append.mp he with he | he
              · exact ih_dsep i hlt hdr e he
              · rcases List.mem_singleton.mp he with rfl
                have hnot : decide (tr0.word[i] = Raise3Letter.downRais) = true := by
                  simp [hdr]
                have hle : i ≤ idx := by
                  by_contra hgt; push Not at hgt
                  have hfalse := hidx_max i hlt hgt
                  simp [hnot] at hfalse
                exact Or.inr (lt_of_le_of_ne hle hne)
            · have hset_len : (tr0.word.set idx .levelUnrais).length = tr0.word.length :=
                List.length_set
              have hlast : ((tr0.word.set idx .levelUnrais) ++ [.downUnrais])[tr0.word.length]'(by
                  simp [hset_len]) = .downUnrais := by simp [hset_len]
              rw [hlast] at hdr; cases hdr

/-- Alternative in-place characterization (`sixsteps.tex`, lines 2637–2642): at any stage of
`raise3Run`, the raisability of position `j` is uniquely determined by its current `MotzkinStep`
and the input letter `wBar[j]`. -/
theorem raise3_inplace_characterization {wBar : List TandemStep} {tr : Raise3Trace}
    (h : raise3Run wBar = some tr) {j : ℕ} (hj : j < wBar.length) :
    let letter := tr.word[j]'(by rw [raise3Run_length h]; exact hj)
    (letter = .levelRais ↔ letter.toMotzkin = .level ∧ wBar[j] = .north) ∧
    (letter = .levelUnrais ↔ letter.toMotzkin = .level ∧ wBar[j] = .southEast) ∧
    (letter = .downRais ↔ letter.toMotzkin = .down ∧ wBar[j] = .southEast) ∧
    (letter = .downUnrais ↔ letter.toMotzkin = .down ∧ wBar[j] = .west) ∧
    (letter = .up → wBar[j] = .north) :=
  (raise3Run_invariants wBar h).2.2.2.2.2.1 j hj

/-- Both pairing families generated by `raise3Run` (`levelPairings` from step `(b)` and
`downPairings` from step `(c)`) are noncrossing (`sixsteps.tex`, line 2733). -/
theorem raise3_pairings_noncrossing {wBar : List TandemStep} {tr : Raise3Trace}
    (h : raise3Run wBar = some tr) :
    PairingsNoncrossing tr.levelPairings ∧ PairingsNoncrossing tr.downPairings :=
  ⟨(raise3Run_invariants wBar h).2.2.2.1, (raise3Run_invariants wBar h).2.2.2.2.1⟩

/-- Quarter-plane walk from Figure 16 (`sixsteps.tex`, line 2651):
`0bb 0bb 3bb 0bb 0bb 3bb 6bb 6bb 3bb` (`N, N, SE, N, N, SE, W, W, SE`). -/
def figRaisingEg : List TandemStep :=
  [.north, .north, .southEast, .north, .north, .southEast, .west, .west, .southEast]

theorem figRaisingEg_isTandemWord : IsTandemWord figRaisingEg := by decide

theorem figRaisingEg_raise3_eq :
    raise3 figRaisingEg = some
      [.level, .up, .level, .up, .up, .level, .down, .down, .down] := by
  rfl

/-! ### Part 2: Eu–Fu–Hou–Hsu three-pass algorithm (Section 6.2) -/

/-- Mixed in-place letter during Eu–Fu–Hou–Hsu's three-pass algorithm (`sixsteps.tex`, line 2678):
either an already-converted Motzkin step in `{-1, 0, +1}` or a remaining `southEast` / `west` step.
-/
inductive EfhLetter : Type
  | motzkin (m : MotzkinStep) : EfhLetter
  | southEast : EfhLetter
  | west : EfhLetter
  deriving DecidableEq, Repr

/-- Pass 1 of Eu–Fu–Hou–Hsu's algorithm (Figure 17): replace every `.north` (`0bb`) by
`0` (`EfhLetter.motzkin .level`). -/
def efhPass1 : List TandemStep → List EfhLetter :=
  List.map fun
    | .north => .motzkin .level
    | .southEast => .southEast
    | .west => .west

/-- Pass 2 of Eu–Fu–Hou–Hsu's algorithm (Figure 17): moving right to left, match each
`.southEast` with the closest preceding `0` (`EfhLetter.motzkin .level`), converting the pair to
`(1, -1)` and recording the pairing `(idx, j)`. -/
def efhPass2Aux (xs : List EfhLetter) : Option (List EfhLetter × List (ℕ × ℕ)) :=
  if h : xs = [] then
    some ([], [])
  else
    let init := xs.dropLast
    have hlen : init.length < xs.length := by
      simp only [init, List.length_dropLast]
      exact Nat.sub_lt (List.length_pos_of_ne_nil h) zero_lt_one
    match xs.getLast h with
    | .southEast =>
      match findRightmostPred? (fun c => decide (c = .motzkin .level)) init with
      | none => none
      | some idx =>
        (efhPass2Aux (init.set idx (.motzkin .up))).map fun r =>
          (r.1 ++ [.motzkin .down], r.2 ++ [(idx, init.length)])
    | x =>
      (efhPass2Aux init).map fun r => (r.1 ++ [x], r.2)
termination_by xs.length
decreasing_by
  · simp [List.length_pos_of_ne_nil h]
  · simp [List.length_pos_of_ne_nil h]

/-- Pass 2 output word of Eu–Fu–Hou–Hsu's algorithm. -/
def efhPass2 (xs : List EfhLetter) : Option (List EfhLetter) :=
  (efhPass2Aux xs).map Prod.fst

/-- Pass 3 of Eu–Fu–Hou–Hsu's algorithm (Figure 17): moving right to left, match each
`.west` with the closest preceding `-1` (`EfhLetter.motzkin .down`), converting the pair to
`(0, -1)` and recording the pairing `(idx, j)`. -/
def efhPass3Aux (xs : List EfhLetter) : Option (List EfhLetter × List (ℕ × ℕ)) :=
  if h : xs = [] then
    some ([], [])
  else
    let init := xs.dropLast
    have hlen : init.length < xs.length := by
      simp only [init, List.length_dropLast]
      exact Nat.sub_lt (List.length_pos_of_ne_nil h) zero_lt_one
    match xs.getLast h with
    | .west =>
      match findRightmostPred? (fun c => decide (c = .motzkin .down)) init with
      | none => none
      | some idx =>
        (efhPass3Aux (init.set idx (.motzkin .level))).map fun r =>
          (r.1 ++ [.motzkin .down], r.2 ++ [(idx, init.length)])
    | x =>
      (efhPass3Aux init).map fun r => (r.1 ++ [x], r.2)
termination_by xs.length
decreasing_by
  · simp [List.length_pos_of_ne_nil h]
  · simp [List.length_pos_of_ne_nil h]

/-- Project a list of `EfhLetter`s to `MotzkinStep`s if no `.southEast`/`.west` remain. -/
def EfhLetter.toMotzkin? : EfhLetter → Option MotzkinStep
  | .motzkin m => some m
  | .southEast => none
  | .west => none

/-- Pass 3 output Motzkin walk of Eu–Fu–Hou–Hsu's algorithm. -/
def efhPass3 (xs : List EfhLetter) : Option (List MotzkinStep) :=
  (efhPass3Aux xs).bind fun r => r.1.mapM EfhLetter.toMotzkin?

/-- Full three-pass Eu–Fu–Hou–Hsu algorithm (Figure 17). -/
def efh (wBar : List TandemStep) : Option (List MotzkinStep) :=
  (efhPass2 (efhPass1 wBar)).bind efhPass3

@[simp] theorem efhPass2Aux_nil : efhPass2Aux [] = some ([], []) := by simp [efhPass2Aux]
@[simp] theorem efhPass3Aux_nil : efhPass3Aux [] = some ([], []) := by simp [efhPass3Aux]

private theorem efhPass2Aux_append_southEast (init : List EfhLetter) :
    efhPass2Aux (init ++ [.southEast]) =
      match findRightmostPred? (fun c => decide (c = .motzkin .level)) init with
      | none => none
      | some idx =>
        (efhPass2Aux (init.set idx (.motzkin .up))).map fun r =>
          (r.1 ++ [.motzkin .down], r.2 ++ [(idx, init.length)]) := by
  conv_lhs => rw [efhPass2Aux]
  have hne : init ++ [.southEast] ≠ [] := by simp
  simp [hne]

private theorem efhPass2Aux_append_ne (init : List EfhLetter) {x : EfhLetter}
    (hx : x ≠ .southEast) :
    efhPass2Aux (init ++ [x]) = (efhPass2Aux init).map fun r => (r.1 ++ [x], r.2) := by
  cases x with
  | motzkin m =>
    conv_lhs => rw [efhPass2Aux]
    have hne : init ++ [.motzkin m] ≠ [] := by simp
    simp [hne]
  | southEast => exact absurd rfl hx
  | west =>
    conv_lhs => rw [efhPass2Aux]
    have hne : init ++ [.west] ≠ [] := by simp
    simp [hne]

private theorem efhPass3Aux_append_west (init : List EfhLetter) :
    efhPass3Aux (init ++ [.west]) =
      match findRightmostPred? (fun c => decide (c = .motzkin .down)) init with
      | none => none
      | some idx =>
        (efhPass3Aux (init.set idx (.motzkin .level))).map fun r =>
          (r.1 ++ [.motzkin .down], r.2 ++ [(idx, init.length)]) := by
  conv_lhs => rw [efhPass3Aux]
  have hne : init ++ [.west] ≠ [] := by simp
  simp [hne]

private theorem efhPass3Aux_append_ne (init : List EfhLetter) {x : EfhLetter} (hx : x ≠ .west) :
    efhPass3Aux (init ++ [x]) = (efhPass3Aux init).map fun r => (r.1 ++ [x], r.2) := by
  cases x with
  | motzkin m =>
    conv_lhs => rw [efhPass3Aux]
    have hne : init ++ [.motzkin m] ≠ [] := by simp
    simp [hne]
  | southEast =>
    conv_lhs => rw [efhPass3Aux]
    have hne : init ++ [.southEast] ≠ [] := by simp
    simp [hne]
  | west => exact absurd rfl hx

private lemma set_eq_take_append_drop {α : Type*} (xs : List α) {idx : ℕ} (hlt : idx < xs.length)
    (a : α) :
    xs.set idx a = xs.take idx ++ [a] ++ xs.drop (idx + 1) := by
  induction xs generalizing idx with
  | nil => simp at hlt
  | cons x xs ih =>
    cases idx with
    | zero => simp
    | succ idx =>
      simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      exact congrArg (x :: ·) (ih (by simp at hlt; omega))

private def rlVStep : EfhLetter → ℕ → EfhLetter × ℕ
  | .motzkin .level, 0 => (.motzkin .level, 0)
  | .motzkin .level, v + 1 => (.motzkin .up, v)
  | .southEast, v => (.motzkin .down, v + 1)
  | x, v => (x, v)

private def rlVRunTo : List EfhLetter → ℕ → List EfhLetter × ℕ
  | [], v => ([], v)
  | x :: xs, v =>
    let r := rlVRunTo xs v
    let st := rlVStep x r.2
    (st.1 :: r.1, st.2)

@[simp] private theorem rlVRunTo_nil (v : ℕ) : rlVRunTo [] v = ([], v) := rfl
@[simp] private theorem rlVRunTo_cons (x : EfhLetter) (xs : List EfhLetter) (v : ℕ) :
    rlVRunTo (x :: xs) v =
      let r := rlVRunTo xs v
      let st := rlVStep x r.2
      (st.1 :: r.1, st.2) := rfl

private theorem rlVRunTo_append (xs ys : List EfhLetter) (v : ℕ) :
    rlVRunTo (xs ++ ys) v =
      let r2 := rlVRunTo ys v
      let r1 := rlVRunTo xs r2.2
      (r1.1 ++ r2.1, r1.2) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem rlVRunTo_no_level {xs : List EfhLetter}
    (h : ∀ y ∈ xs, y ≠ .motzkin .level) (v : ℕ) :
    rlVRunTo xs (v + 1) = ((rlVRunTo xs v).1, (rlVRunTo xs v).2 + 1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hxs := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    have hx : x ≠ .motzkin .level := h x List.mem_cons_self
    simp only [rlVRunTo_cons, hxs]
    cases x with
    | southEast => rfl
    | west => rfl
    | motzkin m =>
      cases m with
      | level => exact absurd rfl hx
      | up => rfl
      | down => rfl

private theorem rlVRunTo_set_level_eq_succ {xs : List EfhLetter} {idx : ℕ}
    (hf : findRightmostPred? (fun c => decide (c = .motzkin .level)) xs = some idx) (v : ℕ) :
    rlVRunTo (xs.set idx (.motzkin .up)) v = rlVRunTo xs (v + 1) := by
  obtain ⟨hlt, hsplit, hP, hdrop⟩ := findRightmostPred?_split hf
  have hxs_eq : xs[idx] = .motzkin .level := of_decide_eq_true hP
  have hdrop_ne : ∀ y ∈ xs.drop (idx + 1), y ≠ .motzkin .level := by
    intro y hy heq
    have hf_y := hdrop y hy
    simp [heq] at hf_y
  have hxs_split : xs = xs.take idx ++ [.motzkin .level] ++ xs.drop (idx + 1) := by
    simpa [hxs_eq] using hsplit
  have hset_split : xs.set idx (.motzkin .up) =
      xs.take idx ++ [.motzkin .up] ++ xs.drop (idx + 1) :=
    set_eq_take_append_drop xs hlt (.motzkin .up)
  conv_lhs => rw [hset_split, List.append_assoc, rlVRunTo_append, rlVRunTo_append]
  conv_rhs => rw [hxs_split, List.append_assoc, rlVRunTo_append, rlVRunTo_append]
  dsimp only
  rw [rlVRunTo_no_level hdrop_ne v]
  rfl

private def rlHStep : EfhLetter → ℕ → EfhLetter × ℕ
  | .motzkin .down, 0 => (.motzkin .down, 0)
  | .motzkin .down, h + 1 => (.motzkin .level, h)
  | .west, h => (.motzkin .down, h + 1)
  | x, h => (x, h)

private def rlHRunTo : List EfhLetter → ℕ → List EfhLetter × ℕ
  | [], h => ([], h)
  | x :: xs, h =>
    let r := rlHRunTo xs h
    let st := rlHStep x r.2
    (st.1 :: r.1, st.2)

@[simp] private theorem rlHRunTo_nil (h : ℕ) : rlHRunTo [] h = ([], h) := rfl
@[simp] private theorem rlHRunTo_cons (x : EfhLetter) (xs : List EfhLetter) (h : ℕ) :
    rlHRunTo (x :: xs) h =
      let r := rlHRunTo xs h
      let st := rlHStep x r.2
      (st.1 :: r.1, st.2) := rfl

private theorem rlHRunTo_append (xs ys : List EfhLetter) (h : ℕ) :
    rlHRunTo (xs ++ ys) h =
      let r2 := rlHRunTo ys h
      let r1 := rlHRunTo xs r2.2
      (r1.1 ++ r2.1, r1.2) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem rlHRunTo_no_down {xs : List EfhLetter}
    (h : ∀ y ∈ xs, y ≠ .motzkin .down) (h0 : ℕ) :
    rlHRunTo xs (h0 + 1) = ((rlHRunTo xs h0).1, (rlHRunTo xs h0).2 + 1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hxs := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    have hx : x ≠ .motzkin .down := h x List.mem_cons_self
    simp only [rlHRunTo_cons, hxs]
    cases x with
    | southEast => rfl
    | west => rfl
    | motzkin m =>
      cases m with
      | down => exact absurd rfl hx
      | up => rfl
      | level => rfl

private theorem rlHRunTo_set_down_eq_succ {xs : List EfhLetter} {idx : ℕ}
    (hf : findRightmostPred? (fun c => decide (c = .motzkin .down)) xs = some idx) (h0 : ℕ) :
    rlHRunTo (xs.set idx (.motzkin .level)) h0 = rlHRunTo xs (h0 + 1) := by
  obtain ⟨hlt, hsplit, hP, hdrop⟩ := findRightmostPred?_split hf
  have hxs_eq : xs[idx] = .motzkin .down := of_decide_eq_true hP
  have hdrop_ne : ∀ y ∈ xs.drop (idx + 1), y ≠ .motzkin .down := by
    intro y hy heq
    have hf_y := hdrop y hy
    simp [heq] at hf_y
  have hxs_split : xs = xs.take idx ++ [.motzkin .down] ++ xs.drop (idx + 1) := by
    simpa [hxs_eq] using hsplit
  have hset_split : xs.set idx (.motzkin .level) =
      xs.take idx ++ [.motzkin .level] ++ xs.drop (idx + 1) :=
    set_eq_take_append_drop xs hlt (.motzkin .level)
  conv_lhs => rw [hset_split, List.append_assoc, rlHRunTo_append, rlHRunTo_append]
  conv_rhs => rw [hxs_split, List.append_assoc, rlHRunTo_append, rlHRunTo_append]
  dsimp only
  rw [rlHRunTo_no_down hdrop_ne h0]
  rfl

private lemma count_append_singleton {α : Type*} [DecidableEq α] (xs : List α) (x a : α) :
    (xs ++ [x]).count a = xs.count a + if x = a then 1 else 0 := by
  rw [List.count_append, List.count_cons, List.count_nil]
  by_cases h : x = a <;> simp [h, beq_false_of_ne]

private lemma set_take_of_le {α : Type*} (xs : List α) (i k : ℕ) (a : α) (hk : k ≤ i) :
    (xs.set i a).take k = xs.take k := by
  induction xs generalizing i k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      cases i with
      | zero => omega
      | succ i =>
        simp only [List.set_cons_succ, List.take_succ_cons]
        exact congrArg (x :: ·) (ih i k (by omega))

private lemma set_prefix_count_le_of_findRightmost {α : Type*} [DecidableEq α]
    (a b c : α) (hne_ab : a ≠ b) (hne_ac : a ≠ c) (hne_bc : b ≠ c)
    {init : List α} {idx : ℕ}
    (hf : findRightmostPred? (fun z => decide (z = b)) init = some idx)
    (hbal_init : ∀ p, p <+: init → p.count a ≤ p.count b)
    (hstrict : init.count a + 1 ≤ init.count b) :
    ∀ p, p <+: init.set idx c → p.count a ≤ p.count b := by
  obtain ⟨hlt, _, hP, hdrop⟩ := findRightmostPred?_split hf
  have hidx_eq : init[idx] = b := of_decide_eq_true hP
  intro p hp
  rw [List.prefix_iff_eq_take.mp hp]
  rcases le_or_gt p.length idx with hle | hgt
  · rw [set_take_of_le _ _ _ _ hle]
    exact hbal_init _ (List.take_prefix _ _)
  · have hp_len : p.length ≤ init.length := by
      have := hp.length_le; rwa [List.length_set] at this
    have hdrop_zero : (init.drop p.length).count b = 0 := by
      refine List.count_eq_zero.mpr fun hy => ?_
      have hy' : b ∈ init.drop (idx + 1) := by
        have hsub : init.drop p.length <:+ init.drop (idx + 1) := by
          obtain ⟨m, hm⟩ : ∃ m, p.length = (idx + 1) + m := ⟨p.length - (idx + 1), by omega⟩
          rw [hm, ← List.drop_drop]
          exact List.drop_suffix m (init.drop (idx + 1))
        exact hsub.subset hy
      have hf_b := hdrop b hy'
      simp at hf_b
    have htake_cnt : (init.take p.length).count b = init.count b := by
      have hc := congrArg (List.count b) (List.take_append_drop p.length init)
      rw [List.count_append, hdrop_zero, add_zero] at hc
      exact hc
    have hset_take : (init.set idx c).take p.length = (init.take p.length).set idx c := by
      rw [List.take_set]
    have htake_split : init.take p.length =
        (init.take p.length).take idx ++ [b] ++ (init.take p.length).drop (idx + 1) := by
      have hlen_t : idx < (init.take p.length).length := by
        rw [List.length_take_of_le hp_len]; omega
      have hs := List.take_append_drop idx (init.take p.length)
      have hd : (init.take p.length).drop idx =
          (init.take p.length)[idx]'hlen_t :: (init.take p.length).drop (idx + 1) :=
        List.drop_eq_getElem_cons hlen_t
      have hget : (init.take p.length)[idx]'hlen_t = b := by
        rw [List.getElem_take]; exact hidx_eq
      rw [hd, hget] at hs
      simpa [List.append_assoc] using hs.symm
    have htake_set_split : (init.take p.length).set idx c =
        (init.take p.length).take idx ++ [c] ++ (init.take p.length).drop (idx + 1) :=
      set_eq_take_append_drop (init.take p.length) (by rw [List.length_take_of_le hp_len]; omega) c
    have hcnt_b : ((init.set idx c).take p.length).count b = init.count b - 1 := by
      rw [hset_take, htake_set_split]
      have h1 := congrArg (List.count b) htake_split
      have hb_beq : (b == b) = true := beq_self_eq_true b
      have hcb_beq : (c == b) = false := beq_false_of_ne hne_bc.symm
      simp only [List.count_append, List.count_cons, List.count_nil, hb_beq, hcb_beq,
        Bool.false_eq_true, ↓reduceIte, zero_add, add_zero] at h1 ⊢
      rw [htake_cnt] at h1
      omega
    have hcnt_a : ((init.set idx c).take p.length).count a ≤ init.count a := by
      rw [hset_take, htake_set_split]
      have h1 := congrArg (List.count a) htake_split
      have hba_beq : (b == a) = false := beq_false_of_ne hne_ab.symm
      have hca_beq : (c == a) = false := beq_false_of_ne hne_ac.symm
      simp only [List.count_append, List.count_cons, List.count_nil, hba_beq, hca_beq,
        Bool.false_eq_true, ↓reduceIte, add_zero] at h1 ⊢
      have hle_init : (init.take p.length).count a ≤ init.count a := by
        have hc := congrArg (List.count a) (List.take_append_drop p.length init)
        rw [List.count_append] at hc; omega
      omega
    omega

private lemma findRightmost_ne_none_of_pos_count {α : Type*} [DecidableEq α] (b : α)
    {xs : List α} (hpos : 0 < xs.count b) :
    findRightmostPred? (fun z => decide (z = b)) xs ≠ none := by
  intro hnone
  have hall := (findRightmostPred?_eq_none_iff _ _).mp hnone
  have hz : xs.count b = 0 := List.count_eq_zero.mpr fun hy => by
    obtain ⟨j, hj, hjb⟩ := List.mem_iff_getElem.mp hy
    have hfalse := hall j hj
    simp [hjb] at hfalse
  omega

private lemma efhPass2Aux_rlVRunTo_of_bal :
    ∀ (n : ℕ) (xs : List EfhLetter), xs.length = n →
      (∀ p, p <+: xs → p.count .southEast ≤ p.count (EfhLetter.motzkin .level)) →
      ∃ r, efhPass2Aux xs = some r ∧ r.1 = (rlVRunTo xs 0).1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro xs hlen hbal
    cases xs using List.reverseRecOn with
    | nil => exact ⟨([], []), by simp⟩
    | append_singleton init x =>
      have hlen_init : init.length < n := by simp at hlen; omega
      have hbal_init : ∀ p, p <+: init → p.count .southEast ≤ p.count (EfhLetter.motzkin .level) :=
        fun p hp => hbal p (hp.trans (List.prefix_append init [x]))
      cases x with
      | southEast =>
        have hfull := hbal (init ++ [.southEast]) List.prefix_rfl
        have hpos : 0 < init.count (EfhLetter.motzkin .level) := by
          rw [count_append_singleton, count_append_singleton] at hfull
          simp at hfull; omega
        have hfne := findRightmost_ne_none_of_pos_count (EfhLetter.motzkin .level) hpos
        cases hf : findRightmostPred? (fun c => decide (c = .motzkin .level)) init with
        | none => exact absurd hf hfne
        | some idx =>
          have hstrict : init.count .southEast + 1 ≤ init.count (EfhLetter.motzkin .level) := by
            rw [count_append_singleton, count_append_singleton] at hfull
            simp at hfull; omega
          have hbal_set := set_prefix_count_le_of_findRightmost EfhLetter.southEast
            (EfhLetter.motzkin MotzkinStep.level) (EfhLetter.motzkin MotzkinStep.up)
            (by decide) (by decide) (by decide) hf hbal_init hstrict
          obtain ⟨r', hr', hr'_out⟩ :=
            ih init.length hlen_init (init.set idx (.motzkin .up)) (by simp) hbal_set
          refine ⟨(r'.1 ++ [.motzkin .down], r'.2 ++ [(idx, init.length)]), ?_, ?_⟩
          · rw [efhPass2Aux_append_southEast, hf]; simp [hr']
          · rw [hr'_out, rlVRunTo_set_level_eq_succ hf 0, rlVRunTo_append]; rfl
      | west =>
        obtain ⟨r', hr', hr'_out⟩ := ih init.length hlen_init init rfl hbal_init
        refine ⟨(r'.1 ++ [.west], r'.2), ?_, ?_⟩
        · rw [efhPass2Aux_append_ne init (by decide), hr']; rfl
        · rw [hr'_out, rlVRunTo_append]; rfl
      | motzkin m =>
        obtain ⟨r', hr', hr'_out⟩ := ih init.length hlen_init init rfl hbal_init
        refine ⟨(r'.1 ++ [.motzkin m], r'.2), ?_, ?_⟩
        · rw [efhPass2Aux_append_ne init (fun h => by cases h), hr']; rfl
        · rw [hr'_out, rlVRunTo_append]; cases m <;> rfl

private theorem efhPass3Aux_rlHRunTo_of_bal :
    ∀ (n : ℕ) (xs : List EfhLetter), xs.length = n →
      (∀ p, p <+: xs → p.count .west ≤ p.count (EfhLetter.motzkin .down)) →
      ∃ r, efhPass3Aux xs = some r ∧ r.1 = (rlHRunTo xs 0).1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro xs hlen hbal
    cases xs using List.reverseRecOn with
    | nil => exact ⟨([], []), by simp⟩
    | append_singleton init x =>
      have hlen_init : init.length < n := by simp at hlen; omega
      have hbal_init : ∀ p, p <+: init → p.count .west ≤ p.count (EfhLetter.motzkin .down) :=
        fun p hp => hbal p (hp.trans (List.prefix_append init [x]))
      cases x with
      | west =>
        have hfull := hbal (init ++ [.west]) List.prefix_rfl
        have hpos : 0 < init.count (EfhLetter.motzkin .down) := by
          rw [count_append_singleton, count_append_singleton] at hfull
          simp at hfull; omega
        have hfne := findRightmost_ne_none_of_pos_count (EfhLetter.motzkin .down) hpos
        cases hf : findRightmostPred? (fun c => decide (c = .motzkin .down)) init with
        | none => exact absurd hf hfne
        | some idx =>
          have hstrict : init.count .west + 1 ≤ init.count (EfhLetter.motzkin .down) := by
            rw [count_append_singleton, count_append_singleton] at hfull
            simp at hfull; omega
          have hbal_set := set_prefix_count_le_of_findRightmost EfhLetter.west
            (EfhLetter.motzkin MotzkinStep.down) (EfhLetter.motzkin MotzkinStep.level)
            (by decide) (by decide) (by decide) hf hbal_init hstrict
          obtain ⟨r', hr', hr'_out⟩ :=
            ih init.length hlen_init (init.set idx (.motzkin .level)) (by simp) hbal_set
          refine ⟨(r'.1 ++ [.motzkin .down], r'.2 ++ [(idx, init.length)]), ?_, ?_⟩
          · rw [efhPass3Aux_append_west, hf]; simp [hr']
          · rw [hr'_out, rlHRunTo_set_down_eq_succ hf 0, rlHRunTo_append]; rfl
      | southEast =>
        obtain ⟨r', hr', hr'_out⟩ := ih init.length hlen_init init rfl hbal_init
        refine ⟨(r'.1 ++ [.southEast], r'.2), ?_, ?_⟩
        · rw [efhPass3Aux_append_ne init (by decide), hr']; rfl
        · rw [hr'_out, rlHRunTo_append]; rfl
      | motzkin m =>
        obtain ⟨r', hr', hr'_out⟩ := ih init.length hlen_init init rfl hbal_init
        refine ⟨(r'.1 ++ [.motzkin m], r'.2), ?_, ?_⟩
        · rw [efhPass3Aux_append_ne init (fun h => by cases h), hr']; rfl
        · rw [hr'_out, rlHRunTo_append]; cases m <;> rfl

private def efhPass1Letter : TandemStep → EfhLetter
  | .north => .motzkin .level
  | .southEast => .southEast
  | .west => .west

private lemma efhPass1_cons (a : TandemStep) (wBar : List TandemStep) :
    efhPass1 (a :: wBar) = efhPass1Letter a :: efhPass1 wBar := rfl

private lemma rlHRunTo_rlVRunTo_eq_psi1RunTo (wBar : List TandemStep) (h v : ℕ) :
    let rv := rlVRunTo (efhPass1 wBar) v
    let rh := rlHRunTo rv.1 h
    let r1 := psi1RunTo wBar h v
    rh.1 = r1.1.map EfhLetter.motzkin ∧ rh.2 = r1.2.1 ∧ rv.2 = r1.2.2 := by
  induction wBar with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a wBar ih =>
    rcases ih with ⟨ih1, ih2, ih3⟩
    dsimp only at ih1 ih2 ih3 ⊢
    rw [efhPass1_cons]
    cases a with
    | north =>
      simp only [efhPass1Letter, rlVRunTo_cons, rlHRunTo_cons, psi1RunTo_cons]
      cases hv : (psi1RunTo wBar h v).2.2 with
      | zero =>
        have hrv2 : (rlVRunTo (efhPass1 wBar) v).2 = 0 := ih3.trans hv
        simp [rlVStep, rlHStep, hrv2, ih1, ih2]
      | succ v' =>
        have hrv2 : (rlVRunTo (efhPass1 wBar) v).2 = v' + 1 := ih3.trans hv
        simp [rlVStep, rlHStep, hrv2, ih1, ih2]
    | southEast =>
      simp only [efhPass1Letter, rlVRunTo_cons, rlHRunTo_cons, psi1RunTo_cons]
      cases hh : (psi1RunTo wBar h v).2.1 with
      | zero =>
        have hrh2 : (rlHRunTo (rlVRunTo (efhPass1 wBar) v).1 h).2 = 0 := ih2.trans hh
        simp [rlVStep, rlHStep, hrh2, ih1, ih3]
      | succ h' =>
        have hrh2 : (rlHRunTo (rlVRunTo (efhPass1 wBar) v).1 h).2 = h' + 1 := ih2.trans hh
        simp [rlVStep, rlHStep, hrh2, ih1, ih3]
    | west =>
      simp only [efhPass1Letter, rlVRunTo_cons, rlHRunTo_cons, psi1RunTo_cons]
      simp [rlVStep, rlHStep, ih1, ih2, ih3]

private lemma efhPass1_prefix_count (u : List TandemStep) :
    (efhPass1 u).count .southEast = letterCount u .southEast ∧
    (efhPass1 u).count (.motzkin .level) = letterCount u .north ∧
    (efhPass1 u).count .west = letterCount u .west := by
  induction u with
  | nil => simp [efhPass1]
  | cons a u ih =>
    rcases ih with ⟨ih1, ih2, ih3⟩
    cases a with
    | north =>
      refine ⟨?_, ?_, ?_⟩
      · simpa [efhPass1, letterCount_cons] using ih1
      · simpa [efhPass1, letterCount_cons, List.count_cons] using ih2
      · simpa [efhPass1, letterCount_cons] using ih3
    | southEast =>
      refine ⟨?_, ?_, ?_⟩
      · simpa [efhPass1, letterCount_cons, List.count_cons] using ih1
      · simpa [efhPass1, letterCount_cons] using ih2
      · simpa [efhPass1, letterCount_cons] using ih3
    | west =>
      refine ⟨?_, ?_, ?_⟩
      · simpa [efhPass1, letterCount_cons] using ih1
      · simpa [efhPass1, letterCount_cons] using ih2
      · simpa [efhPass1, letterCount_cons, List.count_cons] using ih3

private lemma rlVRunTo_prefix_count (xs : List EfhLetter) (v : ℕ) (p : List EfhLetter)
    (hp : p <+: (rlVRunTo xs v).1) :
    ∃ p₀ : List EfhLetter, p₀ <+: xs ∧ p₀.length = p.length ∧
      p.count .west = p₀.count .west ∧ p.count (.motzkin .down) ≥ p₀.count .southEast := by
  induction xs generalizing p with
  | nil =>
    simp only [rlVRunTo_nil] at hp
    obtain rfl := List.prefix_nil.mp hp
    exact ⟨[], List.nil_prefix, rfl, rfl, le_rfl⟩
  | cons x xs ih =>
    simp only [rlVRunTo_cons] at hp
    cases p with
    | nil => exact ⟨[], List.nil_prefix, rfl, rfl, Nat.zero_le _⟩
    | cons y p' =>
      obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.mp hp
      obtain ⟨p₀, hp₀, hlen, hw, hd⟩ := ih p' hp'
      refine ⟨x :: p₀, List.cons_prefix_cons.mpr ⟨rfl, hp₀⟩, by simp [hlen], ?_, ?_⟩
      · cases x with
        | west => simp [rlVStep, hw]
        | southEast => simp [rlVStep, hw]
        | motzkin m =>
          cases m <;> cases (rlVRunTo xs v).2 <;> simp [rlVStep, hw]
      · cases x with
        | southEast => simp [rlVStep]; omega
        | west => simp [rlVStep]; omega
        | motzkin m =>
          cases m <;> cases (rlVRunTo xs v).2 <;> simp [rlVStep] <;> omega

private lemma isPrefix_listMap_iff {α β : Type*} (f : α → β) (w : List α) (p : List β) :
    p <+: w.map f ↔ ∃ u : List α, u <+: w ∧ p = u.map f := by
  constructor
  · intro hp
    refine ⟨w.take p.length, List.take_prefix _ _, ?_⟩
    rw [List.map_take]
    exact List.prefix_iff_eq_take.mp hp
  · rintro ⟨u, hu, rfl⟩
    exact hu.map f

/-- **Agreement (`sixsteps.tex`, lines 2699–2700)**: Eu–Fu–Hou–Hsu's three-pass algorithm `efh`
computes the exact same Motzkin walk as `psi1` on every quarter-plane tandem walk. -/
theorem efh_eq_psi1 (wBar : List TandemStep) (hwBar : IsTandemWord wBar) :
    efh wBar = some (psi1 wBar) := by
  let enc : TandemStep → EfhLetter := fun
    | .north => .motzkin .level
    | .southEast => .southEast
    | .west => .west
  have hbal1 : ∀ p, p <+: efhPass1 wBar → p.count .southEast ≤ p.count (.motzkin .level) := by
    intro p hp
    obtain ⟨u, hu, rfl⟩ := (isPrefix_listMap_iff enc wBar p).mp hp
    have hc := efhPass1_prefix_count u
    have htd := ((isTandemWord_iff wBar).mp hwBar u hu).2
    change (efhPass1 u).count .southEast ≤ (efhPass1 u).count (.motzkin .level)
    rw [hc.1, hc.2.1]; exact htd
  obtain ⟨r2, hr2, hr2_out⟩ := efhPass2Aux_rlVRunTo_of_bal _ (efhPass1 wBar) rfl hbal1
  have hpass2 : efhPass2 (efhPass1 wBar) = some (rlVRunTo (efhPass1 wBar) 0).1 := by
    simp [efhPass2, hr2, hr2_out]
  have hbal2 : ∀ p, p <+: (rlVRunTo (efhPass1 wBar) 0).1 →
      p.count .west ≤ p.count (.motzkin .down) := by
    intro p hp
    obtain ⟨p₀, hp₀, _, hw, hd⟩ := rlVRunTo_prefix_count (efhPass1 wBar) 0 p hp
    obtain ⟨u, hu, rfl⟩ := (isPrefix_listMap_iff enc wBar p₀).mp hp₀
    have hc := efhPass1_prefix_count u
    have htd := ((isTandemWord_iff wBar).mp hwBar u hu).1
    change p.count .west ≤ p.count (.motzkin .down)
    change p.count .west = (efhPass1 u).count .west at hw
    change (efhPass1 u).count .southEast ≤ p.count (.motzkin .down) at hd
    omega
  obtain ⟨r3, hr3, hr3_out⟩ :=
    efhPass3Aux_rlHRunTo_of_bal _ (rlVRunTo (efhPass1 wBar) 0).1 rfl hbal2
  have hres := rlHRunTo_rlVRunTo_eq_psi1RunTo wBar 0 0
  dsimp only at hres
  have hmapM : ∀ (ms : List MotzkinStep),
      (ms.map EfhLetter.motzkin).mapM EfhLetter.toMotzkin? = some ms := by
    intro ms; induction ms with
    | nil => rfl
    | cons m ms ih => simp [EfhLetter.toMotzkin?, ih]
  rw [efh, hpass2, Option.bind_some, efhPass3, hr3, Option.bind_some, hr3_out, hres.1, hmapM]
  rfl

private def efhPass2AuxFuel : ℕ → List EfhLetter → Option (List EfhLetter × List (ℕ × ℕ))
  | 0, _ => none
  | fuel + 1, xs =>
    if h : xs = [] then
      some ([], [])
    else
      let init := xs.dropLast
      match xs.getLast h with
      | .southEast =>
        match findRightmostPred? (fun c => decide (c = .motzkin .level)) init with
        | none => none
        | some idx =>
          (efhPass2AuxFuel fuel (init.set idx (.motzkin .up))).map fun r =>
            (r.1 ++ [.motzkin .down], r.2 ++ [(idx, init.length)])
      | x =>
        (efhPass2AuxFuel fuel init).map fun r => (r.1 ++ [x], r.2)

private lemma efhPass2AuxFuel_eq :
    ∀ (fuel : ℕ) (xs : List EfhLetter), xs.length < fuel →
      efhPass2AuxFuel fuel xs = efhPass2Aux xs
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, xs, hlt => by
    conv_lhs => unfold efhPass2AuxFuel
    conv_rhs => rw [efhPass2Aux]
    by_cases h : xs = []
    · simp [h]
    · simp only [h, ↓reduceDIte]
      cases hlast : xs.getLast h with
      | southEast =>
        dsimp only
        cases hf : findRightmostPred? (fun c => decide (c = .motzkin .level)) xs.dropLast with
        | none => rfl
        | some idx =>
          dsimp only
          have hlen' : (xs.dropLast.set idx (.motzkin .up)).length < fuel := by
            simp [List.length_dropLast]
            have hpos := List.length_pos_of_ne_nil h
            omega
          rw [efhPass2AuxFuel_eq fuel _ hlen']
      | west =>
        dsimp only
        have hlen' : xs.dropLast.length < fuel := by
          simp [List.length_dropLast]
          have hpos := List.length_pos_of_ne_nil h
          omega
        rw [efhPass2AuxFuel_eq fuel _ hlen']
      | motzkin m =>
        dsimp only
        have hlen' : xs.dropLast.length < fuel := by
          simp [List.length_dropLast]
          have hpos := List.length_pos_of_ne_nil h
          omega
        rw [efhPass2AuxFuel_eq fuel _ hlen']

private def efhPass3AuxFuel : ℕ → List EfhLetter → Option (List EfhLetter × List (ℕ × ℕ))
  | 0, _ => none
  | fuel + 1, xs =>
    if h : xs = [] then
      some ([], [])
    else
      let init := xs.dropLast
      match xs.getLast h with
      | .west =>
        match findRightmostPred? (fun c => decide (c = .motzkin .down)) init with
        | none => none
        | some idx =>
          (efhPass3AuxFuel fuel (init.set idx (.motzkin .level))).map fun r =>
            (r.1 ++ [.motzkin .down], r.2 ++ [(idx, init.length)])
      | x =>
        (efhPass3AuxFuel fuel init).map fun r => (r.1 ++ [x], r.2)

private lemma efhPass3AuxFuel_eq :
    ∀ (fuel : ℕ) (xs : List EfhLetter), xs.length < fuel →
      efhPass3AuxFuel fuel xs = efhPass3Aux xs
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, xs, hlt => by
    conv_lhs => unfold efhPass3AuxFuel
    conv_rhs => rw [efhPass3Aux]
    by_cases h : xs = []
    · simp [h]
    · simp only [h, ↓reduceDIte]
      cases hlast : xs.getLast h with
      | west =>
        dsimp only
        cases hf : findRightmostPred? (fun c => decide (c = .motzkin .down)) xs.dropLast with
        | none => rfl
        | some idx =>
          dsimp only
          have hlen' : (xs.dropLast.set idx (.motzkin .level)).length < fuel := by
            simp [List.length_dropLast]
            have hpos := List.length_pos_of_ne_nil h
            omega
          rw [efhPass3AuxFuel_eq fuel _ hlen']
      | southEast =>
        dsimp only
        have hlen' : xs.dropLast.length < fuel := by
          simp [List.length_dropLast]
          have hpos := List.length_pos_of_ne_nil h
          omega
        rw [efhPass3AuxFuel_eq fuel _ hlen']
      | motzkin m =>
        dsimp only
        have hlen' : xs.dropLast.length < fuel := by
          simp [List.length_dropLast]
          have hpos := List.length_pos_of_ne_nil h
          omega
        rw [efhPass3AuxFuel_eq fuel _ hlen']

private theorem figRaisingEg_efhPass2Aux :
    efhPass2Aux (efhPass1 figRaisingEg) = some
      ([.motzkin .level, .motzkin .up, .motzkin .down, .motzkin .up, .motzkin .up,
        .motzkin .down, .west, .west, .motzkin .down], [(1, 2), (3, 5), (4, 8)]) := by
  rw [← efhPass2AuxFuel_eq 10 (efhPass1 figRaisingEg) (by decide)]
  decide

private theorem figRaisingEg_efhPass3Aux :
    efhPass3Aux
      [.motzkin .level, .motzkin .up, .motzkin .down, .motzkin .up, .motzkin .up,
       .motzkin .down, .west, .west, .motzkin .down] = some
      ([.motzkin .level, .motzkin .up, .motzkin .level, .motzkin .up, .motzkin .up,
        .motzkin .level, .motzkin .down, .motzkin .down, .motzkin .down], [(2, 6), (5, 7)]) := by
  rw [← efhPass3AuxFuel_eq 10 _ (by decide)]
  decide

/-- Worked comparison on `figRaisingEg` (Figure 18, lines 2701–2733):
`raise3` produces noncrossing pairings in each class whereas `efh` produces crossing pairings in
both Pass 2 (`(3, 5)` crosses `(4, 8)`) and Pass 3 (`(2, 6)` crosses `(5, 7)`), while returning the
exact same Motzkin walk. -/
theorem figRaisingEg_pairings_differ :
    ∃ tr3 p2 r2 r3,
      raise3Run figRaisingEg = some tr3 ∧
      efhPass2Aux (efhPass1 figRaisingEg) = some (p2, r2) ∧
      efhPass3Aux p2 = some r3 ∧
      tr3.levelPairings = [(1, 2), (4, 5), (3, 8)] ∧
      tr3.downPairings = [(5, 6), (2, 7)] ∧
      r2 = [(1, 2), (3, 5), (4, 8)] ∧
      r3.2 = [(2, 6), (5, 7)] ∧
      PairingsNoncrossing tr3.levelPairings ∧
      PairingsNoncrossing tr3.downPairings ∧
      ¬ PairingsNoncrossing r2 ∧
      ¬ PairingsNoncrossing r3.2 ∧
      efh figRaisingEg = raise3 figRaisingEg := by
  let tr3 : Raise3Trace :=
    ⟨[.levelRais, .up, .levelUnrais, .up, .up, .levelUnrais, .downUnrais, .downUnrais, .downRais],
      [(1, 2), (4, 5), (3, 8)], [(5, 6), (2, 7)]⟩
  let p2 : List EfhLetter :=
    [.motzkin .level, .motzkin .up, .motzkin .down, .motzkin .up, .motzkin .up,
      .motzkin .down, .west, .west, .motzkin .down]
  let r2 : List (ℕ × ℕ) := [(1, 2), (3, 5), (4, 8)]
  let r3 : List EfhLetter × List (ℕ × ℕ) :=
    ([.motzkin .level, .motzkin .up, .motzkin .level, .motzkin .up, .motzkin .up,
      .motzkin .level, .motzkin .down, .motzkin .down, .motzkin .down], [(2, 6), (5, 7)])
  refine ⟨tr3, p2, r2, r3, by decide, figRaisingEg_efhPass2Aux, figRaisingEg_efhPass3Aux,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro e1 he1 e2 he2 h1 h2
    simp only [tr3, List.mem_cons, List.not_mem_nil, or_false] at he1 he2
    rcases he1 with rfl | rfl | rfl <;> rcases he2 with rfl | rfl | rfl <;> omega
  · intro e1 he1 e2 he2 h1 h2
    simp only [tr3, List.mem_cons, List.not_mem_nil, or_false] at he1 he2
    rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;> omega
  · intro hnc
    have hcross := hnc (3, 5) (by simp [r2]) (4, 8) (by simp [r2]) (by omega) (by omega)
    omega
  · intro hnc
    have hcross := hnc (2, 6) (by simp [r3]) (5, 7) (by simp [r3]) (by omega) (by omega)
    omega
  · rw [efh_eq_psi1 figRaisingEg figRaisingEg_isTandemWord, figRaisingEg_raise3_eq]
    rfl

/-- Discrepancy witness (`sixsteps.tex`, line 2711): on `figRaisingEg`, Pass 2 of Eu–Fu–Hou–Hsu's
algorithm converts both index `3` and index `4` from `0` to `1`, producing
`0, 1, -1, 1, 1, -1, W, W, -1` rather than the printed `0, 1, -1, 0, 0, -1, W, W, -1`. -/
theorem figRaisingEg_efh_pass2_witness :
    let expected : List EfhLetter :=
      [.motzkin .level, .motzkin .up, .motzkin .down, .motzkin .up, .motzkin .up,
       .motzkin .down, .west, .west, .motzkin .down]
    let printed : List EfhLetter :=
      [.motzkin .level, .motzkin .up, .motzkin .down, .motzkin .level, .motzkin .level,
       .motzkin .down, .west, .west, .motzkin .down]
    efhPass2 (efhPass1 figRaisingEg) = some expected ∧
      expected ≠ printed ∧
      efhPass3 expected = some [.level, .up, .level, .up, .up, .level, .down, .down, .down] ∧
      efhPass3 printed =
        some [.level, .up, .level, .level, .level, .level, .down, .down, .down] ∧
      efhPass3 printed ≠ some (psi1 figRaisingEg) := by
  dsimp only
  have hp2 : efhPass2 (efhPass1 figRaisingEg) = some
      [.motzkin .level, .motzkin .up, .motzkin .down, .motzkin .up, .motzkin .up,
       .motzkin .down, .west, .west, .motzkin .down] := by
    simp [efhPass2, figRaisingEg_efhPass2Aux]
  have hp3 : efhPass3
      [.motzkin .level, .motzkin .up, .motzkin .down, .motzkin .up, .motzkin .up,
       .motzkin .down, .west, .west, .motzkin .down] =
      some [.level, .up, .level, .up, .up, .level, .down, .down, .down] := by
    simp only [efhPass3, figRaisingEg_efhPass3Aux, Option.bind_some]
    rfl
  have hpr : efhPass3
      [.motzkin .level, .motzkin .up, .motzkin .down, .motzkin .level, .motzkin .level,
       .motzkin .down, .west, .west, .motzkin .down] =
      some [.level, .up, .level, .level, .level, .level, .down, .down, .down] := by
    simp only [efhPass3]
    rw [← efhPass3AuxFuel_eq 10 _ (by decide)]
    decide
  refine ⟨hp2, by decide, hp3, hpr, ?_⟩
  rw [hpr]
  decide

end Papers.arxiv_1810_04117

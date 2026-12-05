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

public import Papers.arxiv_1810_04117.Defs

/-!
# The General-$p$ Transducers $\Phi_p$ and $\Psi_p$ and Local Reversibility
(`arXiv:1810.04117`, Sections 2–3.1)

Formalizes the forward (LR) and backward (RL) transition boxes `(T1)`–`(T8)` for general $p \ge 1$
and the $p = 1$ specializations $\phi$, $\psi$ (`(U1)`–`(DE)` and `(1L)`–`(3D)`), along with the
local partition bijection
$(\Sigma_p \times A_p^\ast \times \mathbb{N}) \setminus \{(-1, \epsilon, 0)\} \simeq
A_p^\ast \times \mathbb{N} \times S_p$
and the local-reversibility round-trip Proposition 2 (Section 3.1, line 1577).

## Main declarations

- `TransitionTag`: tags `t1`..`t8` for the eight transitions `(T1)`–`(T8)`.
- `lrStep`, `lrStepTag`: one step of the LR transducer (Figure 7),
  returning `none` precisely on `(T8)` (input `(-1, [], 0)`).
- `rlStep`, `rlStepTag`: one step of the RL transducer (Figure 8).
- `lrStepEquiv`: explicit local bijection between
  `{ x : LukasiewiczStep p × List (StackLetter p) × ℕ // x ≠ (LukasiewiczStep.down p, [], 0) }`
  and `List (StackLetter p) × ℕ × PTandemStep p`.
- `lrRunFrom`, `phiP`, `rlRunTo`, `psiP`: full LR partial map $\Phi_p$ and RL total map $\Psi_p$.
- `psiP_phiP_eq_of_end_eq`, `phiP_psiP_eq_of_end_eq`: Proposition 2 (lines 1577–1594).
- `phi1`, `psi1`, `phi1_eq_phiP`, `psi1_eq_psiP`, `ex1_phi1_eq`, `ex5_phiP_eq`: Section 2 ($p = 1$)
  3-step maps $\phi$, $\psi$, agreement with $\Phi_1, \Psi_1$, and worked example verifications.

## Source correspondence

- `sixsteps.tex`:
  - Section 2 (lines 857–1246): `phi1`, `psi1`, `ex1_phi1_eq`.
  - Section 3.1 (lines 1260–1595): `lrStep`, `rlStep`, `lrStepEquiv`, `phiP`, `psiP`,
    `psiP_phiP_eq_of_end_eq`, `phiP_psiP_eq_of_end_eq`.

## Formalization notes

None for the formal algorithms and Proposition 2 of Section 3.1. Harmless prose/label slips in
Sections 2–3.1—writing `(L3)` for `(L1)`, `(3E)` for `(3D)`, $\bar w_i \in \Sigma_p$ for $S_p$,
and `"abscissa"` for `"ordinate"` in Example 1 (line 1244)—are documented in `README.md`
(`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1810_04117

/-! ### Transition boxes T1..T8 and elementary LR/RL steps -/

/-- The eight transitions `(T1)`–`(T8)` of Figure 6. -/
inductive TransitionTag : Type
  | t1 | t2 | t3 | t4 | t5 | t6 | t7 | t8
  deriving DecidableEq, Repr

/-- Which transition tag `(T1)`–`(T8)` applies in the forward LR step at `(μ, H, v)`. -/
def lrStepTag {p : ℕ} (μ : LukasiewiczStep p) (H : List (StackLetter p)) (v : ℕ) :
    TransitionTag :=
  if μ.1 = (p : ℤ) then .t1
  else if 0 ≤ μ.1 then
    if v = 0 then .t2 else .t5
  else if v = 0 then
    match H with
    | [] => .t8
    | _ :: _ => .t3
  else
    match H with
    | [] => .t7
    | a :: _ => if a.l + a.m = p - 1 then .t4 else .t6

/-- One step of the LR process (Figure 7), returning
`some (H', v', aBar)` unless `(T8)` occurs (`(-1, [], 0)`), in which case it returns `none`. -/
def lrStep {p : ℕ} (μ : LukasiewiczStep p) (H : List (StackLetter p)) (v : ℕ) :
    Option (List (StackLetter p) × ℕ × PTandemStep p) :=
  if _ : μ.1 = (p : ℤ) then
    some (H, v + p, .up ⟨0, Nat.zero_lt_succ p⟩)
  else if _ : 0 ≤ μ.1 then
    have hlt : μ.1.toNat < p := by have := μ.2.2; omega
    if v = 0 then
      some (H, μ.1.toNat, .up ⟨0, Nat.zero_lt_succ p⟩)
    else
      some (⟨μ.1.toNat, 0, by omega⟩ :: H, v - 1, .southEast)
  else
    if v = 0 then
      match H with
      | [] => none
      | a :: H' => some (H', a.l, .up ⟨a.m + 1, by have := a.sum_lt; omega⟩)
    else
      match H with
      | [] => some ([], v - 1, .southEast)
      | a :: H' =>
        if _ : a.l + a.m = p - 1 then
          some (H', v + a.l, .up ⟨a.m + 1, by have := a.sum_lt; omega⟩)
        else
          some (⟨a.l, a.m + 1, by have := a.sum_lt; omega⟩ :: H', v - 1, .southEast)

/-- Which non-error transition tag `(T1)`–`(T7)` applies in the backward RL step at `(H, v, aBar)`.
-/
def rlStepTag {p : ℕ} (H : List (StackLetter p)) (v : ℕ) (a : PTandemStep p) :
    TransitionTag :=
  match a with
  | .up j =>
    if j.1 = 0 then
      if v ≤ p - 1 then .t2 else .t1
    else
      if v ≤ p - j.1 then .t3 else .t4
  | .southEast =>
    match H with
    | [] => .t7
    | b :: _ => if b.m = 0 then .t5 else .t6

/-- One step of the RL process (Figure 8) for `1 ≤ p`, returning
`(μ, H', v')` from `(H, v, aBar)`. -/
def rlStep {p : ℕ} (hp : 1 ≤ p) (H : List (StackLetter p)) (v : ℕ) (a : PTandemStep p) :
    LukasiewiczStep p × List (StackLetter p) × ℕ :=
  match a with
  | .up j =>
    if hj0 : j.1 = 0 then
      if _ : v ≤ p - 1 then
        (⟨(v : ℤ), by omega, by omega⟩, H, 0)
      else
        (⟨(p : ℤ), by omega, le_rfl⟩, H, v - p)
    else
      let m := j.1 - 1
      let bmu := p - j.1
      have hjm : m + 1 = j.1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)
      have _ := j.isLt
      if _ : v ≤ bmu then
        (⟨-1, le_rfl, by omega⟩, ⟨v, m, by omega⟩ :: H, 0)
      else
        (⟨-1, le_rfl, by omega⟩, ⟨bmu, m, by omega⟩ :: H, v - bmu)
  | .southEast =>
    match H with
    | [] => (⟨-1, le_rfl, by omega⟩, [], v + 1)
    | b :: H' =>
      if _ : b.m = 0 then
        (⟨(b.l : ℤ), by omega, by have := b.sum_lt; omega⟩, H', v + 1)
      else
        (⟨-1, le_rfl, by omega⟩, ⟨b.l, b.m - 1, by have := b.sum_lt; omega⟩ :: H', v + 1)

theorem lrStepTag_def {p : ℕ} (μ : LukasiewiczStep p) (H : List (StackLetter p)) (v : ℕ) :
    lrStepTag μ H v =
      if μ.1 = (p : ℤ) then .t1
      else if 0 ≤ μ.1 then if v = 0 then .t2 else .t5
      else if v = 0 then match H with | [] => .t8 | _ :: _ => .t3
      else match H with | [] => .t7 | a :: _ => if a.l + a.m = p - 1 then .t4 else .t6 := rfl

theorem lrStep_def {p : ℕ} (μ : LukasiewiczStep p) (H : List (StackLetter p)) (v : ℕ) :
    lrStep μ H v =
      if _ : μ.1 = (p : ℤ) then some (H, v + p, .up ⟨0, Nat.zero_lt_succ p⟩)
      else if _ : 0 ≤ μ.1 then
        have hlt : μ.1.toNat < p := by have := μ.2.2; omega
        if v = 0 then some (H, μ.1.toNat, .up ⟨0, Nat.zero_lt_succ p⟩)
        else some (⟨μ.1.toNat, 0, by omega⟩ :: H, v - 1, .southEast)
      else
        if v = 0 then
          match H with
          | [] => none
          | a :: H' => some (H', a.l, .up ⟨a.m + 1, by have := a.sum_lt; omega⟩)
        else
          match H with
          | [] => some ([], v - 1, .southEast)
          | a :: H' =>
            if _ : a.l + a.m = p - 1 then
              some (H', v + a.l, .up ⟨a.m + 1, by have := a.sum_lt; omega⟩)
            else
              some (⟨a.l, a.m + 1, by have := a.sum_lt; omega⟩ :: H', v - 1, .southEast) := rfl

theorem rlStepTag_def {p : ℕ} (H : List (StackLetter p)) (v : ℕ) (a : PTandemStep p) :
    rlStepTag H v a =
      match a with
      | .up j =>
        if j.1 = 0 then (if v ≤ p - 1 then .t2 else .t1) else (if v ≤ p - j.1 then .t3 else .t4)
      | .southEast => match H with | [] => .t7 | b :: _ => if b.m = 0 then .t5 else .t6 := rfl

theorem rlStep_def {p : ℕ} (hp : 1 ≤ p) (H : List (StackLetter p)) (v : ℕ) (a : PTandemStep p) :
    rlStep hp H v a =
      match a with
      | .up j =>
        if hj0 : j.1 = 0 then
          if _ : v ≤ p - 1 then (⟨(v : ℤ), by omega, by omega⟩, H, 0)
          else (⟨(p : ℤ), by omega, le_rfl⟩, H, v - p)
        else
          let m := j.1 - 1
          let bmu := p - j.1
          have hjm : m + 1 = j.1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)
          have _ := j.isLt
          if _ : v ≤ bmu then (⟨-1, le_rfl, by omega⟩, ⟨v, m, by omega⟩ :: H, 0)
          else (⟨-1, le_rfl, by omega⟩, ⟨bmu, m, by omega⟩ :: H, v - bmu)
      | .southEast =>
        match H with
        | [] => (⟨-1, le_rfl, by omega⟩, [], v + 1)
        | b :: H' =>
          if _ : b.m = 0 then (⟨(b.l : ℤ), by omega, by have := b.sum_lt; omega⟩, H', v + 1)
          else
            (⟨-1, le_rfl, by omega⟩, ⟨b.l, b.m - 1, by have := b.sum_lt; omega⟩ :: H', v + 1) :=
  rfl

/-- Exhaustive 7-branch characterization of `lrStep μ H v = some (H', v', a)`
across `(T1)`–`(T7)`. -/
theorem lrStep_eq_some_cases {p : ℕ} {μ : LukasiewiczStep p} {H : List (StackLetter p)} {v : ℕ}
    {H' : List (StackLetter p)} {v' : ℕ} {a : PTandemStep p}
    (h : lrStep μ H v = some (H', v', a)) :
    (lrStepTag μ H v = .t1 ∧ μ.1 = (p : ℤ) ∧ H' = H ∧ v' = v + p ∧
      a = .up ⟨0, Nat.zero_lt_succ p⟩) ∨
    (lrStepTag μ H v = .t2 ∧ μ.1 ≠ (p : ℤ) ∧ 0 ≤ μ.1 ∧ v = 0 ∧ H' = H ∧ v' = μ.1.toNat ∧
      a = .up ⟨0, Nat.zero_lt_succ p⟩) ∨
    (lrStepTag μ H v = .t3 ∧ μ.1 = -1 ∧ v = 0 ∧ ∃ b H₀, H = b :: H₀ ∧ H' = H₀ ∧ v' = b.l ∧
      a = .up ⟨b.m + 1, by have := b.sum_lt; omega⟩) ∨
    (lrStepTag μ H v = .t4 ∧ μ.1 = -1 ∧ 0 < v ∧
      ∃ b H₀, H = b :: H₀ ∧ b.l + b.m = p - 1 ∧ H' = H₀ ∧ v' = v + b.l ∧
        a = .up ⟨b.m + 1, by have := b.sum_lt; omega⟩) ∨
    (lrStepTag μ H v = .t5 ∧ μ.1 ≠ (p : ℤ) ∧ 0 ≤ μ.1 ∧ 0 < v ∧
      ∃ hlt : μ.1.toNat < p, H' = ⟨μ.1.toNat, 0, hlt⟩ :: H ∧ v' = v - 1 ∧ a = .southEast) ∨
    (lrStepTag μ H v = .t6 ∧ μ.1 = -1 ∧ 0 < v ∧
      ∃ b H₀, ∃ hlt : b.l + (b.m + 1) < p, H = b :: H₀ ∧ b.l + b.m ≠ p - 1 ∧
        H' = ⟨b.l, b.m + 1, hlt⟩ :: H₀ ∧ v' = v - 1 ∧ a = .southEast) ∨
    (lrStepTag μ H v = .t7 ∧ μ.1 = -1 ∧ 0 < v ∧ H = [] ∧ H' = [] ∧ v' = v - 1 ∧
      a = .southEast) := by
  unfold lrStep at h
  by_cases htop : μ.1 = (p : ℤ)
  · have htag : lrStepTag μ H v = .t1 := by simp [lrStepTag, htop]
    simp only [htop, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact Or.inl ⟨htag, htop, rfl, rfl, rfl⟩
  · by_cases hnonneg : 0 ≤ μ.1
    · have hlt : μ.1.toNat < p := by have := μ.2.2; omega
      simp only [htop, ↓reduceDIte, hnonneg] at h
      by_cases hv : v = 0
      · have htag : lrStepTag μ H v = .t2 := by simp [lrStepTag, htop, hnonneg, hv]
        simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact Or.inr (Or.inl ⟨htag, htop, hnonneg, hv, rfl, rfl, rfl⟩)
      · have htag : lrStepTag μ H v = .t5 := by simp [lrStepTag, htop, hnonneg, hv]
        simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨htag, htop, hnonneg, Nat.pos_of_ne_zero hv, hlt, rfl, rfl, rfl⟩))))
    · have hμ : μ.1 = -1 := by have := μ.2.1; omega
      simp only [htop, ↓reduceDIte, hnonneg] at h
      by_cases hv : v = 0
      · simp only [hv, ↓reduceIte] at h
        cases H with
        | nil => simp at h
        | cons b H₀ =>
          have htag : lrStepTag μ (b :: H₀) v = .t3 := by simp [lrStepTag, htop, hnonneg, hv]
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact Or.inr (Or.inr (Or.inl ⟨htag, hμ, hv, b, H₀, rfl, rfl, rfl, rfl⟩))
      · simp only [hv, ↓reduceIte] at h
        cases H with
        | nil =>
          have htag : lrStepTag μ [] v = .t7 := by simp [lrStepTag, htop, hnonneg, hv]
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨htag, hμ, Nat.pos_of_ne_zero hv, rfl, rfl, rfl, rfl⟩)))))
        | cons b H₀ =>
          by_cases hsum : b.l + b.m = p - 1
          · have htag : lrStepTag μ (b :: H₀) v = .t4 := by
              simp [lrStepTag, htop, hnonneg, hv, hsum]
            simp only [hsum, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            exact Or.inr (Or.inr (Or.inr (Or.inl
              ⟨htag, hμ, Nat.pos_of_ne_zero hv, b, H₀, rfl, hsum, rfl, rfl, rfl⟩)))
          · have htag : lrStepTag μ (b :: H₀) v = .t6 := by
              simp [lrStepTag, htop, hnonneg, hv, hsum]
            simp only [hsum, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            have hlt : b.l + (b.m + 1) < p := by have := b.sum_lt; omega
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨htag, hμ, Nat.pos_of_ne_zero hv, b, H₀, hlt, rfl, hsum, rfl, rfl, rfl⟩)))))

@[simp] theorem rlStep_up_zero_le {p : ℕ} (hp : 1 ≤ p) (H : List (StackLetter p)) {v : ℕ}
    (hv : v ≤ p - 1) :
    rlStep hp H v (.up 0) =
      (⟨(v : ℤ), by omega, by omega⟩, H, 0) := by
  simp [rlStep, hv]

@[simp] theorem rlStep_up_zero_gt {p : ℕ} (hp : 1 ≤ p) (H : List (StackLetter p)) {v : ℕ}
    (hv : ¬ v ≤ p - 1) :
    rlStep hp H v (.up 0) =
      (⟨(p : ℤ), by omega, le_rfl⟩, H, v - p) := by
  simp [rlStep, hv]

@[simp] theorem rlStep_up_pos_le {p : ℕ} (hp : 1 ≤ p) (H : List (StackLetter p)) (v : ℕ)
    {j : Fin (p + 1)} (hj : j.1 ≠ 0) (hv : v ≤ p - j.1) :
    rlStep hp H v (.up j) =
      (LukasiewiczStep.down p, ⟨v, j.1 - 1, by have := j.isLt; omega⟩ :: H, 0) := by
  simp only [rlStep, hj, ↓reduceDIte, hv]
  rfl

@[simp] theorem rlStep_up_pos_gt {p : ℕ} (hp : 1 ≤ p) (H : List (StackLetter p)) (v : ℕ)
    {j : Fin (p + 1)} (hj : j.1 ≠ 0) (hv : ¬ v ≤ p - j.1) :
    rlStep hp H v (.up j) =
      (LukasiewiczStep.down p, ⟨p - j.1, j.1 - 1, by have := j.isLt; omega⟩ :: H,
        v - (p - j.1)) := by
  simp only [rlStep, hj, ↓reduceDIte, hv]
  rfl

@[simp] theorem rlStep_southEast_nil {p : ℕ} (hp : 1 ≤ p) (v : ℕ) :
    rlStep hp [] v .southEast = (LukasiewiczStep.down p, [], v + 1) := rfl

@[simp] theorem rlStep_southEast_cons_zero {p : ℕ} (hp : 1 ≤ p) (b : StackLetter p)
    (H : List (StackLetter p)) (v : ℕ) (hb : b.m = 0) :
    rlStep hp (b :: H) v .southEast =
      (⟨(b.l : ℤ), by omega, by have := b.sum_lt; omega⟩, H, v + 1) := by
  simp [rlStep, hb]

@[simp] theorem rlStep_southEast_cons_pos {p : ℕ} (hp : 1 ≤ p) (b : StackLetter p)
    (H : List (StackLetter p)) (v : ℕ) (hb : b.m ≠ 0) :
    rlStep hp (b :: H) v .southEast =
      (LukasiewiczStep.down p, ⟨b.l, b.m - 1, by have := b.sum_lt; omega⟩ :: H, v + 1) := by
  simp only [rlStep, hb, ↓reduceDIte]
  rfl

theorem lrStep_eq_none_iff {p : ℕ} (μ : LukasiewiczStep p) (H : List (StackLetter p)) (v : ℕ) :
    lrStep μ H v = none ↔ μ = LukasiewiczStep.down p ∧ H = [] ∧ v = 0 := by
  unfold lrStep
  by_cases htop : μ.1 = (p : ℤ)
  · simp only [htop, ↓reduceDIte, reduceCtorEq, false_iff, not_and]
    intro hμ
    have h1 : μ.1 = -1 := congrArg Subtype.val hμ
    omega
  · by_cases hnonneg : 0 ≤ μ.1
    · simp only [htop, ↓reduceDIte, hnonneg]
      by_cases hv : v = 0
      · simp only [hv, ↓reduceIte, reduceCtorEq, false_iff, not_and]
        intro hμ
        have h1 : μ.1 = -1 := congrArg Subtype.val hμ
        omega
      · simp [hv]
    · by_cases hv : v = 0
      · cases H with
        | nil =>
          subst hv
          refine ⟨fun _ => ⟨?_, rfl, rfl⟩, fun h => ?_⟩
          · ext; have := μ.2.1; dsimp; omega
          · rcases h with ⟨hμ, _, _⟩
            rw [hμ]
            rfl
        | cons a H' =>
          simp [htop, hnonneg, hv]
      · cases H with
        | nil => simp [htop, hnonneg, hv]
        | cons a H' =>
          by_cases hsum : a.l + a.m = p - 1 <;> simp [htop, hnonneg, hv, hsum]

/-- Local reversibility: `rlStep` is the exact left inverse of `lrStep` whenever `lrStep ≠ none`. -/
theorem rlStep_lrStep {p : ℕ} (hp : 1 ≤ p) (μ : LukasiewiczStep p) (H : List (StackLetter p))
    (v : ℕ) {H' : List (StackLetter p)} {v' : ℕ} {a : PTandemStep p}
    (h : lrStep μ H v = some (H', v', a)) :
    rlStep hp H' v' a = (μ, H, v) := by
  unfold lrStep at h
  by_cases htop : μ.1 = (p : ℤ)
  · simp only [htop, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp only [rlStep, ↓reduceDIte, show ¬ v + p ≤ p - 1 by omega]
    ext <;> simp [htop]
  · by_cases hnonneg : 0 ≤ μ.1
    · simp only [htop, ↓reduceDIte, hnonneg] at h
      by_cases hv : v = 0
      · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        have hle : μ.1.toNat ≤ p - 1 := by have := μ.2.2; omega
        simp only [rlStep, ↓reduceDIte, hle]
        ext <;> simp <;> omega
      · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        simp only [rlStep, ↓reduceDIte]
        ext <;> simp <;> omega
    · simp only [htop, ↓reduceDIte, hnonneg] at h
      by_cases hv : v = 0
      · simp only [hv, ↓reduceIte] at h
        cases H with
        | nil => simp at h
        | cons b Hs =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          have hpos : b.m + 1 ≠ 0 := Nat.succ_ne_zero _
          have hle : b.l ≤ p - (b.m + 1) := by have := b.sum_lt; omega
          simp only [rlStep, hpos, ↓reduceDIte, hle, Nat.add_sub_cancel]
          have hfst : (⟨-1, le_rfl, by omega⟩ : LukasiewiczStep p) = μ := by
            ext; have := μ.2.1; dsimp; omega
          have hhead : (⟨b.l, b.m, by have := b.sum_lt; omega⟩ : StackLetter p) = b := rfl
          rw [hfst, hhead, hv]
      · simp only [hv, ↓reduceIte] at h
        cases H with
        | nil =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          simp only [rlStep]
          have hfst : (⟨-1, le_rfl, by omega⟩ : LukasiewiczStep p) = μ := by
            ext; have := μ.2.1; dsimp; omega
          have hnum : v - 1 + 1 = v := by omega
          rw [hfst, hnum]
        | cons b Hs =>
          by_cases hsum : b.l + b.m = p - 1
          · simp only [hsum, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            have hpos : b.m + 1 ≠ 0 := Nat.succ_ne_zero _
            have hgt : ¬ v + b.l ≤ p - (b.m + 1) := by omega
            simp only [rlStep, hpos, ↓reduceDIte, hgt, Nat.add_sub_cancel]
            have hfst : (⟨-1, le_rfl, by omega⟩ : LukasiewiczStep p) = μ := by
              ext; have := μ.2.1; dsimp; omega
            have hhead : (⟨p - (b.m + 1), b.m, by omega⟩ : StackLetter p) = b := by
              ext <;> [dsimp; rfl]
              omega
            have hnum : v + b.l - (p - (b.m + 1)) = v := by omega
            rw [hfst, hhead, hnum]
          · simp only [hsum, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            simp only [rlStep, show b.m + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel]
            have hfst : (⟨-1, le_rfl, by omega⟩ : LukasiewiczStep p) = μ := by
              ext; have := μ.2.1; dsimp; omega
            have hnum : v - 1 + 1 = v := by omega
            rw [hfst, hnum]

/-- Local reversibility: `lrStep` is the exact left inverse of `rlStep`. -/
theorem lrStep_rlStep {p : ℕ} (hp : 1 ≤ p) (H : List (StackLetter p)) (v : ℕ)
    (a : PTandemStep p) :
    lrStep (rlStep hp H v a).1 (rlStep hp H v a).2.1 (rlStep hp H v a).2.2 = some (H, v, a) := by
  cases a with
  | up j =>
    by_cases hj0 : j.1 = 0
    · by_cases hv : v ≤ p - 1
      · simp only [rlStep, hj0, ↓reduceDIte, hv, lrStep]
        have hnep : (v : ℤ) ≠ (p : ℤ) := by omega
        have hge : (0 : ℤ) ≤ (v : ℤ) := Int.natCast_nonneg v
        simp only [hnep, ↓reduceDIte, hge, ↓reduceIte, Int.toNat_natCast]
        have hj : (⟨0, Nat.zero_lt_succ p⟩ : Fin (p + 1)) = j := Fin.ext hj0.symm
        rw [hj]
      · simp only [rlStep, hj0, ↓reduceDIte, hv, lrStep, ↓reduceDIte]
        have hnum : v - p + p = v := by omega
        have hj : (⟨0, Nat.zero_lt_succ p⟩ : Fin (p + 1)) = j := Fin.ext hj0.symm
        rw [hnum, hj]
    · by_cases hv : v ≤ p - j.1
      · simp only [rlStep, hj0, ↓reduceDIte, hv, lrStep]
        have hnep : (-1 : ℤ) ≠ (p : ℤ) := by omega
        have hneg : ¬ (0 : ℤ) ≤ -1 := by omega
        simp only [hnep, ↓reduceDIte, hneg, ↓reduceIte]
        have hj : (⟨j.1 - 1 + 1, by omega⟩ : Fin (p + 1)) = j := Fin.ext (by dsimp; omega)
        rw [hj]
      · simp only [rlStep, hj0, ↓reduceDIte, hv, lrStep]
        have hnep : (-1 : ℤ) ≠ (p : ℤ) := by omega
        have hneg : ¬ (0 : ℤ) ≤ -1 := by omega
        have hnz : v - (p - j.1) ≠ 0 := by omega
        have hsum : p - j.1 + (j.1 - 1) = p - 1 := by have := j.isLt; omega
        simp only [hnep, ↓reduceDIte, hneg, hnz, ↓reduceIte, hsum]
        have hnum : v - (p - j.1) + (p - j.1) = v := by omega
        have hj : (⟨j.1 - 1 + 1, by omega⟩ : Fin (p + 1)) = j := Fin.ext (by dsimp; omega)
        rw [hnum, hj]
  | southEast =>
    cases H with
    | nil =>
      simp only [rlStep, lrStep]
      have hnep : (-1 : ℤ) ≠ (p : ℤ) := by omega
      simp [hnep]
    | cons b H' =>
      by_cases hm : b.m = 0
      · simp only [rlStep, hm, ↓reduceDIte, lrStep]
        have hnep : (b.l : ℤ) ≠ (p : ℤ) := by have := b.sum_lt; omega
        have hge : (0 : ℤ) ≤ (b.l : ℤ) := Int.natCast_nonneg b.l
        have hnz : v + 1 ≠ 0 := by omega
        simp only [hnep, ↓reduceDIte, hge, hnz, ↓reduceIte, Int.toNat_natCast, Nat.add_sub_cancel]
        have hhead : (⟨b.l, 0, by have := b.sum_lt; omega⟩ : StackLetter p) = b := by
          ext <;> [rfl; exact hm.symm]
        rw [hhead]
      · simp only [rlStep, hm, ↓reduceDIte, lrStep]
        have hnep : (-1 : ℤ) ≠ (p : ℤ) := by omega
        have hneg : ¬ (0 : ℤ) ≤ -1 := by omega
        have hnz : v + 1 ≠ 0 := by omega
        have hsum : b.l + (b.m - 1) ≠ p - 1 := by have := b.sum_lt; omega
        simp only [hnep, ↓reduceDIte, hneg, hnz, ↓reduceIte, hsum, Nat.add_sub_cancel]
        have hhead : (⟨b.l, b.m - 1 + 1, by have := b.sum_lt; omega⟩ : StackLetter p) = b := by
          ext <;> [rfl; (dsimp; omega)]
        rw [hhead]

/-- Local bijection between
$(\Sigma_p \times A_p^\ast \times \mathbb{N}) \setminus \{(-1, \epsilon, 0)\}$
and $A_p^\ast \times \mathbb{N} \times S_p$ induced by `(T1)`–`(T7)` (lines 1565–1568). -/
def lrStepEquiv {p : ℕ} (hp : 1 ≤ p) :
    { x : LukasiewiczStep p × List (StackLetter p) × ℕ //
      x ≠ (LukasiewiczStep.down p, [], 0) } ≃
      List (StackLetter p) × ℕ × PTandemStep p where
  toFun x :=
    match h : lrStep x.1.1 x.1.2.1 x.1.2.2 with
    | some y => y
    | none =>
      False.elim (x.2 (by
        have hnone := (lrStep_eq_none_iff x.1.1 x.1.2.1 x.1.2.2).mp h
        rcases x with ⟨⟨μ, H, v⟩, hx⟩
        obtain ⟨rfl, rfl, rfl⟩ := hnone
        rfl))
  invFun y :=
    let res := rlStep hp y.1 y.2.1 y.2.2
    ⟨(res.1, res.2.1, res.2.2), fun h => by
      have hlr := lrStep_rlStep hp y.1 y.2.1 y.2.2
      have h1 : res.1 = LukasiewiczStep.down p := congrArg Prod.fst h
      have h23 := congrArg Prod.snd h
      have h2 : res.2.1 = [] := congrArg Prod.fst h23
      have h3 : res.2.2 = 0 := congrArg Prod.snd h23
      have hnone : lrStep res.1 res.2.1 res.2.2 = none :=
        (lrStep_eq_none_iff res.1 res.2.1 res.2.2).mpr ⟨h1, h2, h3⟩
      change lrStep res.1 res.2.1 res.2.2 = some y at hlr
      rw [hnone] at hlr
      cases hlr⟩
  left_inv x := by
    ext1
    dsimp only
    split
    · next y hy => exact rlStep_lrStep hp x.1.1 x.1.2.1 x.1.2.2 hy
    · next hnone =>
      exact False.elim (x.2 (by
        have h' := (lrStep_eq_none_iff x.1.1 x.1.2.1 x.1.2.2).mp hnone
        rcases x with ⟨⟨μ, H, v⟩, hx⟩
        obtain ⟨rfl, rfl, rfl⟩ := h'
        rfl))
  right_inv y := by
    dsimp only
    split
    · next z hz =>
      rw [lrStep_rlStep hp y.1 y.2.1 y.2.2] at hz
      exact Option.some.inj hz.symm
    · next hnone =>
      rw [lrStep_rlStep hp y.1 y.2.1 y.2.2] at hnone
      cases hnone

/-! ### Global LR and RL processes: Φ_p and Ψ_p -/

/-- Run the LR process on `w : List (LukasiewiczStep p)` starting from state `(H, v)`,
returning `some (wBar, H', v')` on success or `none` if `(T8)` is encountered. -/
def lrRunFrom {p : ℕ} :
    List (LukasiewiczStep p) → List (StackLetter p) → ℕ →
      Option (List (PTandemStep p) × List (StackLetter p) × ℕ)
  | [], H, v => some ([], H, v)
  | μ :: w, H, v =>
    (lrStep μ H v).bind fun x =>
      (lrRunFrom w x.1 x.2.1).map fun r => (x.2.2 :: r.1, r.2.1, r.2.2)

@[simp, grind =] theorem lrRunFrom_nil {p : ℕ} (H : List (StackLetter p)) (v : ℕ) :
    lrRunFrom [] H v = some ([], H, v) := rfl

@[simp, grind =] theorem lrRunFrom_cons {p : ℕ} (μ : LukasiewiczStep p)
    (w : List (LukasiewiczStep p)) (H : List (StackLetter p)) (v : ℕ) :
    lrRunFrom (μ :: w) H v =
      (lrStep μ H v).bind fun x =>
        (lrRunFrom w x.1 x.2.1).map fun r => (x.2.2 :: r.1, r.2.1, r.2.2) := rfl

/-- Partial map $\Phi_p : \Sigma_p^\ast \rightharpoonup S_p^\ast$ starting from `(ε, 0)`. -/
def phiP {p : ℕ} (w : List (LukasiewiczStep p)) : Option (List (PTandemStep p)) :=
  (lrRunFrom w [] 0).map Prod.fst

theorem phiP_def {p : ℕ} (w : List (LukasiewiczStep p)) :
    phiP w = (lrRunFrom w [] 0).map Prod.fst := rfl

@[simp] theorem phiP_nil {p : ℕ} : phiP ([] : List (LukasiewiczStep p)) = some [] := rfl

theorem phiP_eq_some_of_lrRunFrom {p : ℕ} {w : List (LukasiewiczStep p)}
    {wBar : List (PTandemStep p)} {H : List (StackLetter p)} {v : ℕ}
    (h : lrRunFrom w [] 0 = some (wBar, H, v)) : phiP w = some wBar := by
  simp [phiP, h]

/-- Run the RL process on `wBar : List (PTandemStep p)` right-to-left ending in final state
`(H, v)`, returning `(w, H_0, v_0)` (initial counter after processing all letters backwards). -/
def rlRunTo {p : ℕ} (hp : 1 ≤ p) :
    List (PTandemStep p) → List (StackLetter p) → ℕ →
      List (LukasiewiczStep p) × List (StackLetter p) × ℕ
  | [], H, v => ([], H, v)
  | a :: wBar, H, v =>
    let r := rlRunTo hp wBar H v
    let step := rlStep hp r.2.1 r.2.2 a
    (step.1 :: r.1, step.2.1, step.2.2)

@[simp, grind =] theorem rlRunTo_nil {p : ℕ} (hp : 1 ≤ p) (H : List (StackLetter p)) (v : ℕ) :
    rlRunTo hp [] H v = ([], H, v) := rfl

@[simp, grind =] theorem rlRunTo_cons {p : ℕ} (hp : 1 ≤ p) (a : PTandemStep p)
    (wBar : List (PTandemStep p)) (H : List (StackLetter p)) (v : ℕ) :
    rlRunTo hp (a :: wBar) H v =
      let r := rlRunTo hp wBar H v
      let step := rlStep hp r.2.1 r.2.2 a
      (step.1 :: r.1, step.2.1, step.2.2) := rfl

@[simp] theorem rlRunTo_length {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p))
    (H : List (StackLetter p)) (v : ℕ) :
    (rlRunTo hp wBar H v).1.length = wBar.length := by
  induction wBar with
  | nil => rfl
  | cons a wBar ih =>
    simp only [rlRunTo_cons, List.length_cons, ih]

/-- Total map $\Psi_p : S_p^\ast \to \Sigma_p^\ast$ starting right-to-left from `(ε, 0)`. -/
def psiP {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p)) : List (LukasiewiczStep p) :=
  (rlRunTo hp wBar [] 0).1

theorem psiP_def {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p)) :
    psiP hp wBar = (rlRunTo hp wBar [] 0).1 := rfl

@[simp] theorem psiP_nil {p : ℕ} (hp : 1 ≤ p) : psiP hp [] = [] := rfl
@[simp] theorem psiP_length {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p)) :
    (psiP hp wBar).length = wBar.length := rlRunTo_length hp wBar [] 0

theorem lrRunFrom_length {p : ℕ} (w : List (LukasiewiczStep p))
    (H : List (StackLetter p)) (v : ℕ)
    {wBar : List (PTandemStep p)} {H' : List (StackLetter p)} {v' : ℕ}
    (h : lrRunFrom w H v = some (wBar, H', v')) : wBar.length = w.length := by
  induction w generalizing H v wBar with
  | nil =>
    simp only [lrRunFrom_nil, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _, _⟩
    rfl
  | cons μ w ih =>
    rw [lrRunFrom_cons] at h
    cases h1 : lrStep μ H v with
    | none => rw [h1] at h; simp at h
    | some s1 =>
      rcases s1 with ⟨H₁, v₁, a⟩
      rw [h1] at h
      simp only [Option.bind_some] at h
      cases h2 : lrRunFrom w H₁ v₁ with
      | none => rw [h2] at h; simp at h
      | some s2 =>
        rcases s2 with ⟨wBar', H₂, v₂⟩
        rw [h2] at h
        simp only [Option.map_some, Option.some.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        simp [ih H₁ v₁ h2]

theorem lrRunFrom_append {p : ℕ} (w₁ w₂ : List (LukasiewiczStep p))
    (H₀ : List (StackLetter p)) (v₀ : ℕ) :
    lrRunFrom (w₁ ++ w₂) H₀ v₀ =
      (lrRunFrom w₁ H₀ v₀).bind fun x =>
        (lrRunFrom w₂ x.2.1 x.2.2).map fun r => (x.1 ++ r.1, r.2.1, r.2.2) := by
  induction w₁ generalizing H₀ v₀ with
  | nil => simp [lrRunFrom]
  | cons μ w₁ ih =>
    simp only [List.cons_append, lrRunFrom_cons]
    cases h1 : lrStep μ H₀ v₀ with
    | none => simp
    | some s1 =>
      rcases s1 with ⟨H₁, v₁, a⟩
      simp only [Option.bind_some, ih]
      cases h2 : lrRunFrom w₁ H₁ v₁ with
      | none => simp
      | some s2 =>
        rcases s2 with ⟨wBar₁, H₂, v₂⟩
        simp only [Option.map_some, Option.bind_some]
        cases lrRunFrom w₂ H₂ v₂ <;> simp

theorem rlRunTo_append {p : ℕ} (hp : 1 ≤ p) (wBar₁ wBar₂ : List (PTandemStep p))
    (Hₙ : List (StackLetter p)) (vₙ : ℕ) :
    rlRunTo hp (wBar₁ ++ wBar₂) Hₙ vₙ =
      let r₂ := rlRunTo hp wBar₂ Hₙ vₙ
      let r₁ := rlRunTo hp wBar₁ r₂.2.1 r₂.2.2
      (r₁.1 ++ r₂.1, r₁.2.1, r₁.2.2) := by
  induction wBar₁ with
  | nil => simp [rlRunTo]
  | cons a wBar₁ ih =>
    simp only [List.cons_append, rlRunTo, ih]

/-- General state-preserving round-trip for `rlRunTo` after `lrRunFrom`. -/
theorem rlRunTo_lrRunFrom {p : ℕ} (hp : 1 ≤ p) (w : List (LukasiewiczStep p))
    {H₀ : List (StackLetter p)} {v₀ : ℕ}
    {wBar : List (PTandemStep p)} {Hₙ : List (StackLetter p)} {vₙ : ℕ}
    (h : lrRunFrom w H₀ v₀ = some (wBar, Hₙ, vₙ)) :
    rlRunTo hp wBar Hₙ vₙ = (w, H₀, v₀) := by
  induction w generalizing H₀ v₀ wBar with
  | nil =>
    simp only [lrRunFrom_nil, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  | cons μ w ih =>
    rw [lrRunFrom_cons] at h
    cases h1 : lrStep μ H₀ v₀ with
    | none => rw [h1] at h; simp at h
    | some s1 =>
      rcases s1 with ⟨H₁, v₁, a⟩
      rw [h1] at h
      simp only [Option.bind_some] at h
      cases h2 : lrRunFrom w H₁ v₁ with
      | none => rw [h2] at h; simp at h
      | some s2 =>
        rcases s2 with ⟨wBar', H₂, v₂⟩
        rw [h2] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        simp only [rlRunTo, ih h2, rlStep_lrStep hp μ H₀ v₀ h1]

/-- General state-preserving round-trip for `lrRunFrom` after `rlRunTo`. -/
theorem lrRunFrom_rlRunTo {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p))
    (Hₙ : List (StackLetter p)) (vₙ : ℕ) :
    let res := rlRunTo hp wBar Hₙ vₙ
    lrRunFrom res.1 res.2.1 res.2.2 = some (wBar, Hₙ, vₙ) := by
  induction wBar with
  | nil => rfl
  | cons a wBar ih =>
    dsimp only [rlRunTo] at ih ⊢
    rw [lrRunFrom_cons]
    have hstep := lrStep_rlStep hp (rlRunTo hp wBar Hₙ vₙ).2.1 (rlRunTo hp wBar Hₙ vₙ).2.2 a
    rw [hstep]
    simp only [Option.bind_some]
    rw [ih]
    rfl

/-- **Proposition (Section 3.1, first part, lines 1577–1585)**:
If `Φ_p(w) = some wBar` and the forward process terminates with `(H_n, v_n) = (ε, 0)`,
then `Ψ_p(wBar) = w`. -/
theorem psiP_phiP_eq_of_end_eq {p : ℕ} (hp : 1 ≤ p) (w : List (LukasiewiczStep p))
    {wBar : List (PTandemStep p)} (h : lrRunFrom w [] 0 = some (wBar, [], 0)) :
    psiP hp wBar = w := by
  unfold psiP
  rw [rlRunTo_lrRunFrom hp w h]

/-- **Proposition (Section 3.1, second part, lines 1587–1594)**:
If the backward process applied to `wBar` terminates with `(H_0, v_0) = (ε, 0)`,
then `Φ_p(Ψ_p(wBar)) = some wBar`. -/
theorem phiP_psiP_eq_of_end_eq {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p))
    (h : (rlRunTo hp wBar [] 0).2 = ([], 0)) :
    phiP (psiP hp wBar) = some wBar := by
  have hrun := lrRunFrom_rlRunTo hp wBar [] 0
  have h1 : (rlRunTo hp wBar [] 0).2.1 = [] := congrArg Prod.fst h
  have h2 : (rlRunTo hp wBar [] 0).2.2 = 0 := congrArg Prod.snd h
  change lrRunFrom (psiP hp wBar) (rlRunTo hp wBar [] 0).2.1 (rlRunTo hp wBar [] 0).2.2 =
    some (wBar, [], 0) at hrun
  rw [h1, h2] at hrun
  simp [phiP, hrun]

/-! ### Section 2 specialization: p = 1 three-step maps φ and ψ -/

/-- Forward step of the 3-step model (Figure 2, rules `(U1)`, `(L2)`, `(L1)`, `(D3)`, `(D2)`,
`(DE)`). -/
def phi1Step (m : MotzkinStep) (h v : ℕ) : Option (ℕ × ℕ × TandemStep) :=
  match m, h, v with
  | .up, h, v => some (h, v + 1, .north)
  | .level, h, 0 => some (h, 0, .north)
  | .level, h, v + 1 => some (h + 1, v, .southEast)
  | .down, 0, 0 => none
  | .down, 0, v + 1 => some (0, v, .southEast)
  | .down, h + 1, v => some (h, v, .west)

@[simp, grind =] theorem phi1Step_up (h v : ℕ) :
    phi1Step .up h v = some (h, v + 1, .north) := rfl
@[simp, grind =] theorem phi1Step_level_zero (h : ℕ) :
    phi1Step .level h 0 = some (h, 0, .north) := rfl
@[simp, grind =] theorem phi1Step_level_succ (h v : ℕ) :
    phi1Step .level h (v + 1) = some (h + 1, v, .southEast) := rfl
@[simp, grind =] theorem phi1Step_down_zero_zero :
    phi1Step .down 0 0 = none := rfl
@[simp, grind =] theorem phi1Step_down_zero_succ (v : ℕ) :
    phi1Step .down 0 (v + 1) = some (0, v, .southEast) := rfl
@[simp, grind =] theorem phi1Step_down_succ (h v : ℕ) :
    phi1Step .down (h + 1) v = some (h, v, .west) := rfl

/-- Backward step of the 3-step model (Figure 3, rules `(1L)`, `(1U)`, `(2D)`, `(2L)`, `(3D)`). -/
def psi1Step (a : TandemStep) (h v : ℕ) : MotzkinStep × ℕ × ℕ :=
  match a, h, v with
  | .north, h, 0 => (.level, h, 0)
  | .north, h, v + 1 => (.up, h, v)
  | .southEast, 0, v => (.down, 0, v + 1)
  | .southEast, h + 1, v => (.level, h, v + 1)
  | .west, h, v => (.down, h + 1, v)

@[simp, grind =] theorem psi1Step_north_zero (h : ℕ) :
    psi1Step .north h 0 = (.level, h, 0) := rfl
@[simp, grind =] theorem psi1Step_north_succ (h v : ℕ) :
    psi1Step .north h (v + 1) = (.up, h, v) := rfl
@[simp, grind =] theorem psi1Step_southEast_zero (v : ℕ) :
    psi1Step .southEast 0 v = (.down, 0, v + 1) := rfl
@[simp, grind =] theorem psi1Step_southEast_succ (h v : ℕ) :
    psi1Step .southEast (h + 1) v = (.level, h, v + 1) := rfl
@[simp, grind =] theorem psi1Step_west (h v : ℕ) :
    psi1Step .west h v = (.down, h + 1, v) := rfl

/-- Forward run of `phi1Step` from `(h, v)`. -/
def phi1RunFrom : List MotzkinStep → ℕ → ℕ → Option (List TandemStep × ℕ × ℕ)
  | [], h, v => some ([], h, v)
  | m :: w, h, v =>
    (phi1Step m h v).bind fun x =>
      (phi1RunFrom w x.1 x.2.1).map fun r => (x.2.2 :: r.1, r.2.1, r.2.2)

@[simp, grind =] theorem phi1RunFrom_nil (h v : ℕ) :
    phi1RunFrom [] h v = some ([], h, v) := rfl

@[simp, grind =] theorem phi1RunFrom_cons (m : MotzkinStep) (w : List MotzkinStep) (h v : ℕ) :
    phi1RunFrom (m :: w) h v =
      (phi1Step m h v).bind fun x =>
        (phi1RunFrom w x.1 x.2.1).map fun r => (x.2.2 :: r.1, r.2.1, r.2.2) := rfl

/-- Partial map $\phi : \Sigma_1^\ast \rightharpoonup S_1^\ast$ of Section 2. -/
def phi1 (w : List MotzkinStep) : Option (List TandemStep) :=
  (phi1RunFrom w 0 0).map Prod.fst

theorem phi1_def (w : List MotzkinStep) :
    phi1 w = (phi1RunFrom w 0 0).map Prod.fst := rfl

@[simp] theorem phi1_nil : phi1 [] = some [] := rfl

theorem phi1_eq_some_of_phi1RunFrom {w : List MotzkinStep} {wBar : List TandemStep}
    {h v : ℕ} (hr : phi1RunFrom w 0 0 = some (wBar, h, v)) : phi1 w = some wBar := by
  simp [phi1, hr]

/-- Backward run of `psi1Step` ending at `(h, v)`. -/
def psi1RunTo : List TandemStep → ℕ → ℕ → List MotzkinStep × ℕ × ℕ
  | [], h, v => ([], h, v)
  | a :: wBar, h, v =>
    let r := psi1RunTo wBar h v
    let step := psi1Step a r.2.1 r.2.2
    (step.1 :: r.1, step.2.1, step.2.2)

@[simp, grind =] theorem psi1RunTo_nil (h v : ℕ) : psi1RunTo [] h v = ([], h, v) := rfl

@[simp, grind =] theorem psi1RunTo_cons (a : TandemStep) (wBar : List TandemStep) (h v : ℕ) :
    psi1RunTo (a :: wBar) h v =
      let r := psi1RunTo wBar h v
      let step := psi1Step a r.2.1 r.2.2
      (step.1 :: r.1, step.2.1, step.2.2) := rfl

/-- Total map $\psi : S_1^\ast \to \Sigma_1^\ast$ of Section 2. -/
def psi1 (wBar : List TandemStep) : List MotzkinStep :=
  (psi1RunTo wBar 0 0).1

theorem psi1_def (wBar : List TandemStep) : psi1 wBar = (psi1RunTo wBar 0 0).1 := rfl

@[simp] theorem psi1_nil : psi1 [] = [] := rfl

@[simp] theorem psi1RunTo_length (wBar : List TandemStep) (h v : ℕ) :
    (psi1RunTo wBar h v).1.length = wBar.length := by
  induction wBar with
  | nil => rfl
  | cons a wBar ih => simp [ih]

@[simp] theorem psi1_length (wBar : List TandemStep) : (psi1 wBar).length = wBar.length :=
  psi1RunTo_length wBar 0 0

/-- Equivalence between `phi1Step` and `lrStep` for `p = 1` (interpreting `h : ℕ` as stack
length `List.replicate h default : List (StackLetter 1)`). -/
theorem phi1Step_eq_lrStep (m : MotzkinStep) (h v : ℕ) :
    (lrStep (LukasiewiczStep.equivMotzkinStep.symm m)
      (List.replicate h (default : StackLetter 1)) v).map
        (fun x => (x.1.length, x.2.1, PTandemStep.equivTandemStep x.2.2)) =
      phi1Step m h v := by
  cases m with
  | up =>
    simp [lrStep, phi1Step]
  | level =>
    cases v with
    | zero =>
      simp [lrStep, phi1Step]
    | succ v =>
      simp [lrStep, phi1Step]
  | down =>
    cases h with
    | zero =>
      cases v with
      | zero => rfl
      | succ v => rfl
    | succ h =>
      have hl : (default : StackLetter 1).l = 0 := rfl
      have hm : (default : StackLetter 1).m = 0 := rfl
      cases v with
      | zero =>
        simp [lrStep, List.replicate_succ, hl, hm, phi1Step]
      | succ v =>
        simp [lrStep, List.replicate_succ, hl, hm, phi1Step]

theorem phi1RunFrom_eq_lrRunFrom (w : List MotzkinStep) (h v : ℕ) :
    (lrRunFrom (w.map LukasiewiczStep.equivMotzkinStep.symm)
      (List.replicate h (default : StackLetter 1)) v).map
        (fun x => (x.1.map PTandemStep.equivTandemStep, x.2.1.length, x.2.2)) =
      phi1RunFrom w h v := by
  induction w generalizing h v with
  | nil => simp [phi1RunFrom]
  | cons m w ih =>
    simp only [List.map_cons, lrRunFrom_cons, phi1RunFrom]
    have hs := phi1Step_eq_lrStep m h v
    cases h1 : lrStep (LukasiewiczStep.equivMotzkinStep.symm m)
        (List.replicate h (default : StackLetter 1)) v with
    | none =>
      rw [h1] at hs
      simp only [Option.map_none] at hs
      rw [← hs]
      rfl
    | some s1 =>
      rcases s1 with ⟨H₁, v₁, a⟩
      have hrep : H₁ = List.replicate H₁.length (default : StackLetter 1) :=
        List.eq_replicate_iff.mpr ⟨rfl, fun x _ => Subsingleton.elim x default⟩
      rw [h1] at hs
      simp only [Option.map_some] at hs
      rw [← hs]
      simp only [Option.bind_some]
      have ih' := ih H₁.length v₁
      rw [← hrep] at ih'
      cases h2 : lrRunFrom (w.map LukasiewiczStep.equivMotzkinStep.symm) H₁ v₁ with
      | none =>
        rw [h2] at ih'
        simp only [Option.map_none] at ih'
        rw [← ih']
        rfl
      | some s2 =>
        rcases s2 with ⟨wBar', H₂, v₂⟩
        rw [h2] at ih'
        simp only [Option.map_some] at ih'
        rw [← ih']
        rfl

/-- Agreement $\phi(w) = \Phi_1(w)$ under the canonical alphabet identifications. -/
theorem phi1_eq_phiP (w : List MotzkinStep) :
    (phiP (w.map LukasiewiczStep.equivMotzkinStep.symm)).map
      (List.map PTandemStep.equivTandemStep) = phi1 w := by
  have h := phi1RunFrom_eq_lrRunFrom w 0 0
  unfold phiP phi1
  change (Option.map (fun x => (List.map PTandemStep.equivTandemStep x.1, x.2.1.length, x.2.2))
      (lrRunFrom (w.map LukasiewiczStep.equivMotzkinStep.symm) [] 0)) = phi1RunFrom w 0 0 at h
  cases hrun : lrRunFrom (w.map LukasiewiczStep.equivMotzkinStep.symm) [] 0 with
  | none =>
    rw [hrun] at h
    simp only [Option.map_none] at h
    rw [← h]
    rfl
  | some x =>
    rw [hrun] at h
    simp only [Option.map_some] at h
    rw [← h]
    rfl

/-- Equivalence between `psi1Step` and `rlStep` for `p = 1`. -/
theorem psi1Step_eq_rlStep (a : PTandemStep 1) (h v : ℕ) :
    let r := rlStep (by omega : 1 ≤ 1) (List.replicate h (default : StackLetter 1)) v a
    (LukasiewiczStep.equivMotzkinStep r.1, r.2.1.length, r.2.2) =
      psi1Step (PTandemStep.equivTandemStep a) h v := by
  cases a with
  | up j =>
    fin_cases j
    · cases v with
      | zero => simp [rlStep, psi1Step]
      | succ v => simp [rlStep, psi1Step]
    · cases h with
      | zero =>
        cases v with
        | zero => simp [rlStep, psi1Step]
        | succ v => simp [rlStep, psi1Step]
      | succ h =>
        cases v with
        | zero => simp [rlStep, psi1Step]
        | succ v => simp [rlStep, psi1Step]
  | southEast =>
    cases h with
    | zero => rfl
    | succ h =>
      have hl : (default : StackLetter 1).l = 0 := rfl
      have hm : (default : StackLetter 1).m = 0 := rfl
      simp [rlStep, List.replicate_succ, hl, hm, psi1Step]

theorem psi1RunTo_eq_rlRunTo (wBar : List (PTandemStep 1)) (h v : ℕ) :
    let r := rlRunTo (by omega : 1 ≤ 1) wBar (List.replicate h (default : StackLetter 1)) v
    (r.1.map LukasiewiczStep.equivMotzkinStep, r.2.1.length, r.2.2) =
      psi1RunTo (wBar.map PTandemStep.equivTandemStep) h v := by
  induction wBar with
  | nil => simp
  | cons a wBar ih =>
    dsimp only [rlRunTo, List.map_cons, psi1RunTo] at ih ⊢
    set r := rlRunTo (by omega : 1 ≤ 1) wBar (List.replicate h (default : StackLetter 1)) v
    have hrep : r.2.1 = List.replicate r.2.1.length (default : StackLetter 1) :=
      List.eq_replicate_iff.mpr ⟨rfl, fun x _ => Subsingleton.elim x default⟩
    have hs := psi1Step_eq_rlStep a r.2.1.length r.2.2
    dsimp only at hs
    rw [← hrep] at hs
    have h1 : r.1.map LukasiewiczStep.equivMotzkinStep =
        (psi1RunTo (wBar.map PTandemStep.equivTandemStep) h v).1 := congrArg Prod.fst ih
    have h2 : r.2.1.length = (psi1RunTo (wBar.map PTandemStep.equivTandemStep) h v).2.1 :=
      congrArg (fun x => x.2.1) ih
    have h3 : r.2.2 = (psi1RunTo (wBar.map PTandemStep.equivTandemStep) h v).2.2 :=
      congrArg (fun x => x.2.2) ih
    have hcon :
        (LukasiewiczStep.equivMotzkinStep (rlStep (by omega : 1 ≤ 1) r.2.1 r.2.2 a).1,
          (rlStep (by omega : 1 ≤ 1) r.2.1 r.2.2 a).2.1.length,
          (rlStep (by omega : 1 ≤ 1) r.2.1 r.2.2 a).2.2) =
          psi1Step (PTandemStep.equivTandemStep a)
            (psi1RunTo (wBar.map PTandemStep.equivTandemStep) h v).2.1
            (psi1RunTo (wBar.map PTandemStep.equivTandemStep) h v).2.2 := by
      convert hs using 2 <;> [exact h2.symm; exact h3.symm]
    refine Prod.ext (List.cons.injEq _ _ _ _ |>.mpr ⟨congrArg Prod.fst hcon, h1⟩)
      (Prod.ext (congrArg (fun x => x.2.1) hcon) (congrArg (fun x => x.2.2) hcon))

/-- Agreement $\psi(\bar w) = \Psi_1(\bar w)$ under the canonical alphabet identifications. -/
theorem psi1_eq_psiP (wBar : List (PTandemStep 1)) :
    (psiP (by omega : 1 ≤ 1) wBar).map LukasiewiczStep.equivMotzkinStep =
      psi1 (wBar.map PTandemStep.equivTandemStep) := by
  have h := psi1RunTo_eq_rlRunTo wBar 0 0
  exact congrArg Prod.fst h

/-! ### Worked Examples: Example 1 (p = 1, length 25) and Example 3 (p = 5, length 21) -/

/-- Input Motzkin walk $w$ of length `25` in Example 1 (Figure 4). -/
def ex1Motzkin : List MotzkinStep :=
  [.up, .down, .up, .up, .down, .down, .level, .level, .up, .up, .level, .up, .level,
   .down, .level, .down, .level, .up, .down, .down, .level, .up, .down, .level, .level]

/-- Expected Yamanouchi digits $\bar w$ of length `25` in Example 1 (Figure 4). -/
def ex1Yamanouchi : List YamanouchiDigit :=
  [.one, .two, .one, .one, .two, .two, .one, .one, .one, .one, .two, .one, .two,
   .three, .two, .three, .one, .one, .three, .two, .one, .one, .two, .one, .one]

theorem ex1_phi1_eq :
    phi1 ex1Motzkin = some (ex1Yamanouchi.map YamanouchiDigit.equivTandemStep) := by
  decide

theorem ex1_psi1_eq :
    psi1 (ex1Yamanouchi.map YamanouchiDigit.equivTandemStep) = ex1Motzkin := by
  decide

/-- Input 5-Łukasiewicz walk $w$ of length `21` in Example 3 (line 1748). -/
def ex5Lukasiewicz : List (LukasiewiczStep 5) :=
  [⟨5, by omega, by omega⟩, ⟨-1, by omega, by omega⟩, ⟨-1, by omega, by omega⟩,
   ⟨-1, by omega, by omega⟩, ⟨2, by omega, by omega⟩, ⟨-1, by omega, by omega⟩,
   ⟨-1, by omega, by omega⟩, ⟨1, by omega, by omega⟩, ⟨-1, by omega, by omega⟩,
   ⟨-1, by omega, by omega⟩, ⟨0, by omega, by omega⟩, ⟨-1, by omega, by omega⟩,
   ⟨4, by omega, by omega⟩, ⟨-1, by omega, by omega⟩, ⟨-1, by omega, by omega⟩,
   ⟨-1, by omega, by omega⟩, ⟨3, by omega, by omega⟩, ⟨-1, by omega, by omega⟩,
   ⟨-1, by omega, by omega⟩, ⟨-1, by omega, by omega⟩, ⟨-1, by omega, by omega⟩]

/-- Expected 5-tandem walk $\bar w$ of length `21` in Example 3 (line 1751). -/
def ex5Tandem : List (PTandemStep 5) :=
  ([5, -1, -1, -1, -1, -1, 3, -1, -1, 3, -1, 4, 5, -1, -1, -1, -1, 4, -1, -1, -1] :
    List ℤ).map fun z =>
      if h : 0 ≤ z then .up ⟨5 - z.toNat, by omega⟩ else .southEast

theorem ex5_phiP_eq : phiP ex5Lukasiewicz = some ex5Tandem := by decide

theorem ex5_psiP_eq : psiP (by omega : 1 ≤ 5) ex5Tandem = ex5Lukasiewicz := by decide

end Papers.arxiv_1810_04117

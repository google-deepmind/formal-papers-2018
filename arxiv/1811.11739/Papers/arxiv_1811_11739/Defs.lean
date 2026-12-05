module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel A. Cruz, Margherita Maria Ferrari,
   Natasa Jonoska, Lukas Nabergall, Masahico Saito, "Insertions Yielding Equivalent Double
   Occurrence Words", arXiv:1811.11739, https://arxiv.org/abs/1811.11739. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Count
public import Mathlib.Data.List.Range
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Basic

/-!
# Double Occurrence Words, Insertions, and Canonical Word Families

Core definitions and basic API for Cruz, Ferrari, Jonoska, Nabergall, and Saito,
*Insertions Yielding Equivalent Double Occurrence Words* (`arXiv:1811.11739`).

We formalize words over an arbitrary alphabet `α` using `List α`, with the canonical ordered
alphabet `ℕ` (0-based symbols `0, 1, 2, ...`, bounded below by `0`) for ascending-order class
representatives, pattern insertions, and the canonical families `Int(h, ν)`, `Nes(h, ν)`, and
tangled cords `T_ρ(ν, m, j)`, `T_τ(ν, m, j)`. Insertion positions `k, ℓ` are 1-based
(`1 ≤ k ≤ ℓ ≤ w.length + 1`) to match the paper's index formulas verbatim.
-/

namespace Papers.arxiv_1811_11739

public section

/-! ### Basic Word Predicates and Equivalence -/

/-- A word `w` over `α` is a *double occurrence word* (DOW) if every symbol appears either zero
or two times (`Submission.tex:122-123`). -/
def IsDOW {α : Type*} [DecidableEq α] (w : List α) : Prop :=
  ∀ a : α, w.count a = 0 ∨ w.count a = 2

/-- A word `u` over `α` is a *single occurrence word* (SOW) if it is nonempty and all its symbols
are pairwise distinct (`Submission.tex:124`). -/
def IsSOW {α : Type*} (u : List α) : Prop :=
  u ≠ [] ∧ u.Nodup

/-- Two words over `α` are *equivalent* (`w₁ ~ w₂`) if one is obtained from the other by a
symbol-to-symbol bijection `f : Equiv.Perm α` (`Submission.tex:129-131`). -/
def WordEquiv {α : Type*} (w₁ w₂ : List α) : Prop :=
  ∃ f : Equiv.Perm α, w₁.map f = w₂

/-- A word `w` over `ℕ` is in *ascending order from `next`* if every symbol either has already
appeared (`< next`) or is the next fresh symbol (`= next`, advancing the counter)
(`Submission.tex:132`). -/
def IsAscendingFrom : ℕ → List ℕ → Prop
  | _, [] => True
  | next, a :: t =>
      (a < next ∧ IsAscendingFrom next t) ∨ (a = next ∧ IsAscendingFrom (next + 1) t)

/-- A word `w : List ℕ` is in *ascending order* (`Submission.tex:132`). -/
def IsAscendingOrder (w : List ℕ) : Prop :=
  IsAscendingFrom 0 w

/-- One more than the largest symbol in `w : List ℕ` (or `0` if `w = []`). -/
def freshStart (w : List ℕ) : ℕ :=
  w.foldr (fun a m => max (a + 1) m) 0

/-- The ascending SOW of length `ν` over fresh symbols immediately following `w`
(`Submission.tex:141, 152`). -/
def freshSOW (w : List ℕ) (ν : ℕ) : List ℕ :=
  List.range' (freshStart w) ν

/-- `u ++ u` is a *repeat word in `w`* (`Submission.tex:126`). -/
def IsRepeatWordIn {α : Type*} (u w : List α) : Prop :=
  IsSOW u ∧ ∃ z₁ z₂ z₃ : List α, w = z₁ ++ u ++ z₂ ++ u ++ z₃

/-- `u ++ u.reverse` is a *return word in `w`* (`Submission.tex:127`). -/
def IsReturnWordIn {α : Type*} (u w : List α) : Prop :=
  IsSOW u ∧ ∃ z₁ z₂ z₃ : List α, w = z₁ ++ u ++ z₂ ++ u.reverse ++ z₃

/-- `u ++ u` is a *maximal repeat word in `w`* (`Submission.tex:776-779`). -/
def IsMaximalRepeatIn {α : Type*} (u w : List α) : Prop :=
  IsRepeatWordIn u w ∧ ∀ v : List α, IsRepeatWordIn v w → u <:+: v → u = v

/-- `u ++ u.reverse` is a *maximal return word in `w`* (`Submission.tex:776-779`). -/
def IsMaximalReturnIn {α : Type*} (u w : List α) : Prop :=
  IsReturnWordIn u w ∧ ∀ v : List α, IsReturnWordIn v w → u <:+: v → u = v

/-- A DOW `w` is a *palindrome* if it is equivalent to its reverse (`Submission.tex:743`). -/
def IsPalindromeDOW {α : Type*} (w : List α) : Prop :=
  WordEquiv w w.reverse

/-! ### Repeat and Return Insertions -/

/-- The type of pattern insertion: repeat (`ρ`) or return (`τ`) (`Submission.tex:145-148, 168`). -/
inductive InsertionKind where
  | rep : InsertionKind
  | ret : InsertionKind
  deriving DecidableEq, Repr

/-- Second copy transformation: identity for `rep` (`u`), reversal for `ret` (`u^R`). -/
def InsertionKind.applySecond {α : Type*} : InsertionKind → List α → List α
  | .rep, u => u
  | .ret, u => u.reverse

/-- An insertion `ℐ(ν, k, ℓ)` with kind (`ρ` or `τ`), inserted SOW length `ν`, and 1-based
insertion indices `k, ℓ` (`Submission.tex:139-150`). -/
structure Insertion where
  /-- Whether the insertion is a repeat (`ρ`) or return (`τ`) insertion. -/
  kind : InsertionKind
  /-- Length `ν` of the inserted SOW `u`. -/
  len : ℕ
  /-- First 1-based insertion position `k = |z₁| + 1`. -/
  k : ℕ
  /-- Second 1-based insertion position `ℓ = |z₁ z₂| + 1`. -/
  l : ℕ
  deriving DecidableEq, Repr

/-- Repeat insertion constructor `ρ(ν, k, ℓ)`. -/
def Insertion.rho (ν k l : ℕ) : Insertion := ⟨.rep, ν, k, l⟩

/-- Return insertion constructor `τ(ν, k, ℓ)`. -/
def Insertion.tau (ν k l : ℕ) : Insertion := ⟨.ret, ν, k, l⟩

/-- Validity of insertion `I` for word `w`: `1 ≤ ν` and `1 ≤ k ≤ ℓ ≤ |w| + 1`. -/
def Insertion.ValidFor {α : Type*} (I : Insertion) (w : List α) : Prop :=
  1 ≤ I.len ∧ 1 ≤ I.k ∧ I.k ≤ I.l ∧ I.l ≤ w.length + 1

/-- An insertion is *nontrivial* if `ν ≥ 2` (`Submission.tex:170`). -/
def Insertion.Nontrivial (I : Insertion) : Prop :=
  2 ≤ I.len

/-- The result `w ⋆ ℐ(ν, k, ℓ)` of inserting a fresh ascending SOW `u` of length `ν` at 1-based
positions `k` and `ℓ` (`Submission.tex:139-150, 171-172`). -/
def insertWord (w : List ℕ) (I : Insertion) : List ℕ :=
  let u := freshSOW w I.len
  let z₁ := w.take (I.k - 1)
  let z₂ := (w.drop (I.k - 1)).take (I.l - I.k)
  let z₃ := w.drop (I.l - 1)
  z₁ ++ u ++ z₂ ++ I.kind.applySecond u ++ z₃

/-- Two insertions are *equal for a DOW `w`* if they yield equivalent words and have the same
insertion indices `(k₁, ℓ₁) = (k₂, ℓ₂)` (`Submission.tex:183-186`). -/
def Insertion.EqualFor (w : List ℕ) (I₁ I₂ : Insertion) : Prop :=
  WordEquiv (insertWord w I₁) (insertWord w I₂) ∧ (I₁.k, I₁.l) = (I₂.k, I₂.l)

/-- *Interleaving* insertions: `k₁ < k₂ ≤ ℓ₁ < ℓ₂` (`Submission.tex:259`). -/
def Insertion.Interleaving (I₁ I₂ : Insertion) : Prop :=
  I₁.k < I₂.k ∧ I₂.k ≤ I₁.l ∧ I₁.l < I₂.l

/-- *Nested* insertions: `k₁ < k₂ ≤ ℓ₂ < ℓ₁` (`Submission.tex:260`). -/
def Insertion.Nested (I₁ I₂ : Insertion) : Prop :=
  I₁.k < I₂.k ∧ I₂.k ≤ I₂.l ∧ I₂.l < I₁.l

/-- *Sequential* insertions: `k₁ ≤ ℓ₁ < k₂ ≤ ℓ₂` (`Submission.tex:261`). -/
def Insertion.Sequential (I₁ I₂ : Insertion) : Prop :=
  I₁.k ≤ I₁.l ∧ I₁.l < I₂.k ∧ I₂.k ≤ I₂.l

/-! ### Canonical Word Families: Repeat, Return, `Int`, `Nes`, and Tangled Cords -/

/-- Canonical ascending repeat word `0 1 ... (m-1) 0 1 ... (m-1)` of size `m`. -/
def repeatWordStd (m : ℕ) : List ℕ :=
  List.range m ++ List.range m

/-- Canonical ascending return word `0 1 ... (m-1) (m-1) ... 1 0` of size `m`. -/
def returnWordStd (m : ℕ) : List ℕ :=
  List.range m ++ (List.range m).reverse

/-- *Interleaving sequence of return words* `Int(h, ν) = x₁ ... x_h x₁^R ... x_h^R`
(`Submission.tex:276-279`). -/
def interleavingRetWord (h ν : ℕ) : List ℕ :=
  (List.range h).flatMap (fun i => List.range' (i * ν) ν) ++
    (List.range h).flatMap (fun i => (List.range' (i * ν) ν).reverse)

/-- *Nested sequence of repeat words* `Nes(h, ν) = x₁ ... x_h x_h ... x₁`
(`Submission.tex:333-335`). -/
def nestedRepWord (h ν : ℕ) : List ℕ :=
  (List.range h).flatMap (fun i => List.range' (i * ν) ν) ++
    (List.range h).reverse.flatMap (fun i => List.range' (i * ν) ν)

/-- Recursive *`σ`-tangled cord at level `j`*, denoted `T_σ(ν, m, j)`
(`Submission.tex:471-479`). When `σ = .ret`, `ν ∣ m` is assumed so that `t₀ = Int(m / ν, ν)` has
length `2m`. -/
def tangledCord (σ : InsertionKind) (ν m : ℕ) : ℕ → List ℕ
  | 0 =>
      match σ with
      | .rep => repeatWordStd m
      | .ret => interleavingRetWord (m / ν) ν
  | j + 1 =>
      let prev := tangledCord σ ν m j
      insertWord prev ⟨σ, ν, prev.length - m + 1, prev.length + 1⟩

/-! ### `@[simp]` and Structural Lemmas -/

@[simp]
lemma isDOW_iff {α : Type*} [DecidableEq α] {w : List α} :
    IsDOW w ↔ ∀ a : α, w.count a = 0 ∨ w.count a = 2 :=
  Iff.rfl

lemma isDOW_iff_forall_mem {α : Type*} [DecidableEq α] {w : List α} :
    IsDOW w ↔ ∀ a ∈ w, w.count a = 2 := by
  constructor
  · intro h a ha
    rcases h a with h0 | h2
    · exact absurd (List.count_eq_zero.mp h0) (not_not.mpr ha)
    · exact h2
  · intro h a
    by_cases ha : a ∈ w
    · exact Or.inr (h a ha)
    · exact Or.inl (List.count_eq_zero.mpr ha)

lemma isDOW_nil {α : Type*} [DecidableEq α] : IsDOW ([] : List α) := by
  intro a; exact Or.inl (by simp)

lemma wordEquiv_iff {α : Type*} {w₁ w₂ : List α} :
    WordEquiv w₁ w₂ ↔ ∃ f : Equiv.Perm α, w₁.map f = w₂ :=
  Iff.rfl

@[simp]
lemma isAscendingFrom_nil (next : ℕ) : IsAscendingFrom next [] ↔ True := by
  unfold IsAscendingFrom; rfl

lemma isAscendingFrom_cons (next a : ℕ) (t : List ℕ) :
    IsAscendingFrom next (a :: t) ↔
      (a < next ∧ IsAscendingFrom next t) ∨ (a = next ∧ IsAscendingFrom (next + 1) t) := by
  rw [IsAscendingFrom]

lemma isAscendingOrder_iff {w : List ℕ} : IsAscendingOrder w ↔ IsAscendingFrom 0 w :=
  Iff.rfl

lemma freshSOW_def (w : List ℕ) (ν : ℕ) : freshSOW w ν = List.range' (freshStart w) ν := by
  unfold freshSOW; rfl

lemma isRepeatWordIn_iff {α : Type*} {u w : List α} :
    IsRepeatWordIn u w ↔ IsSOW u ∧ ∃ z₁ z₂ z₃ : List α, w = z₁ ++ u ++ z₂ ++ u ++ z₃ :=
  Iff.rfl

lemma isReturnWordIn_iff {α : Type*} {u w : List α} :
    IsReturnWordIn u w ↔ IsSOW u ∧ ∃ z₁ z₂ z₃ : List α, w = z₁ ++ u ++ z₂ ++ u.reverse ++ z₃ :=
  Iff.rfl

lemma isMaximalRepeatIn_iff {α : Type*} {u w : List α} :
    IsMaximalRepeatIn u w ↔ IsRepeatWordIn u w ∧ ∀ v, IsRepeatWordIn v w → u <:+: v → u = v :=
  Iff.rfl

lemma isMaximalReturnIn_iff {α : Type*} {u w : List α} :
    IsMaximalReturnIn u w ↔ IsReturnWordIn u w ∧ ∀ v, IsReturnWordIn v w → u <:+: v → u = v :=
  Iff.rfl

lemma isPalindromeDOW_iff {α : Type*} {w : List α} :
    IsPalindromeDOW w ↔ WordEquiv w w.reverse :=
  Iff.rfl

@[simp]
lemma insertion_rho_def (ν k l : ℕ) : Insertion.rho ν k l = ⟨.rep, ν, k, l⟩ := by
  unfold Insertion.rho; rfl

@[simp]
lemma insertion_tau_def (ν k l : ℕ) : Insertion.tau ν k l = ⟨.ret, ν, k, l⟩ := by
  unfold Insertion.tau; rfl

lemma insertion_validFor_iff {α : Type*} {I : Insertion} {w : List α} :
    I.ValidFor w ↔ 1 ≤ I.len ∧ 1 ≤ I.k ∧ I.k ≤ I.l ∧ I.l ≤ w.length + 1 :=
  Iff.rfl

lemma insertion_nontrivial_iff {I : Insertion} : I.Nontrivial ↔ 2 ≤ I.len :=
  Iff.rfl

lemma insertion_equalFor_iff {w : List ℕ} {I₁ I₂ : Insertion} :
    I₁.EqualFor w I₂ ↔
      WordEquiv (insertWord w I₁) (insertWord w I₂) ∧ (I₁.k, I₁.l) = (I₂.k, I₂.l) :=
  Iff.rfl

lemma insertion_interleaving_iff {I₁ I₂ : Insertion} :
    I₁.Interleaving I₂ ↔ I₁.k < I₂.k ∧ I₂.k ≤ I₁.l ∧ I₁.l < I₂.l :=
  Iff.rfl

lemma insertion_nested_iff {I₁ I₂ : Insertion} :
    I₁.Nested I₂ ↔ I₁.k < I₂.k ∧ I₂.k ≤ I₂.l ∧ I₂.l < I₁.l :=
  Iff.rfl

lemma insertion_sequential_iff {I₁ I₂ : Insertion} :
    I₁.Sequential I₂ ↔ I₁.k ≤ I₁.l ∧ I₁.l < I₂.k ∧ I₂.k ≤ I₂.l :=
  Iff.rfl

lemma repeatWordStd_def (m : ℕ) : repeatWordStd m = List.range m ++ List.range m := by
  unfold repeatWordStd; rfl

lemma returnWordStd_def (m : ℕ) : returnWordStd m = List.range m ++ (List.range m).reverse := by
  unfold returnWordStd; rfl

lemma interleavingRetWord_def (h ν : ℕ) :
    interleavingRetWord h ν =
      (List.range h).flatMap (fun i => List.range' (i * ν) ν) ++
        (List.range h).flatMap (fun i => (List.range' (i * ν) ν).reverse) := by
  unfold interleavingRetWord; rfl

lemma nestedRepWord_def (h ν : ℕ) :
    nestedRepWord h ν =
      (List.range h).flatMap (fun i => List.range' (i * ν) ν) ++
        (List.range h).reverse.flatMap (fun i => List.range' (i * ν) ν) := by
  unfold nestedRepWord; rfl

lemma tangledCord_zero_rep (ν m : ℕ) : tangledCord .rep ν m 0 = repeatWordStd m := by
  unfold tangledCord; rfl

lemma tangledCord_zero_ret (ν m : ℕ) :
    tangledCord .ret ν m 0 = interleavingRetWord (m / ν) ν := by
  unfold tangledCord; rfl

lemma tangledCord_succ (σ : InsertionKind) (ν m j : ℕ) :
    tangledCord σ ν m (j + 1) =
      insertWord (tangledCord σ ν m j)
        ⟨σ, ν, (tangledCord σ ν m j).length - m + 1, (tangledCord σ ν m j).length + 1⟩ := by
  rw [tangledCord]

lemma isDOW_reverse {α : Type*} [DecidableEq α] {w : List α} :
    IsDOW w.reverse ↔ IsDOW w := by
  simp [IsDOW]

lemma isDOW_map_equiv {α : Type*} [DecidableEq α] (f : Equiv.Perm α) {w : List α} :
    IsDOW (w.map f) ↔ IsDOW w := by
  constructor
  · intro h a
    have hc : (w.map f).count (f a) = w.count a := by
      rw [List.count_map_of_injective _ _ f.injective]
    simpa [hc] using h (f a)
  · intro h a
    have hc : (w.map f).count a = w.count (f.symm a) := by
      have : a = f (f.symm a) := (f.apply_symm_apply a).symm
      conv_lhs => rw [this]
      exact List.count_map_of_injective w f f.injective (f.symm a)
    simpa [hc] using h (f.symm a)

lemma isDOW_of_wordEquiv {α : Type*} [DecidableEq α] {w₁ w₂ : List α}
    (h : WordEquiv w₁ w₂) : IsDOW w₁ ↔ IsDOW w₂ := by
  rcases h with ⟨f, rfl⟩
  exact (isDOW_map_equiv f).symm

@[simp]
lemma isSOW_iff {α : Type*} {u : List α} : IsSOW u ↔ u ≠ [] ∧ u.Nodup :=
  Iff.rfl

lemma isSOW_reverse {α : Type*} {u : List α} : IsSOW u.reverse ↔ IsSOW u := by
  simp [IsSOW]

lemma isSOW_map_equiv {α : Type*} (f : Equiv.Perm α) {u : List α} :
    IsSOW (u.map f) ↔ IsSOW u := by
  simp [IsSOW, List.nodup_map_iff f.injective]

lemma isSOW_length_pos {α : Type*} {u : List α} (h : IsSOW u) : 0 < u.length :=
  List.length_pos_of_ne_nil h.1

lemma isSOW_count_eq_one {α : Type*} [DecidableEq α] {u : List α} (h : IsSOW u)
    {a : α} (ha : a ∈ u) : u.count a = 1 :=
  List.count_eq_one_of_mem h.2 ha

lemma isSOW_count_le_one {α : Type*} [DecidableEq α] {u : List α} (h : IsSOW u) (a : α) :
    u.count a ≤ 1 :=
  List.nodup_iff_count_le_one.mp h.2 a

/-! ### Properties of `WordEquiv` -/

lemma wordEquiv_refl {α : Type*} (w : List α) : WordEquiv w w :=
  ⟨Equiv.refl α, by simp⟩

lemma wordEquiv_symm {α : Type*} {w₁ w₂ : List α} (h : WordEquiv w₁ w₂) : WordEquiv w₂ w₁ := by
  rcases h with ⟨f, rfl⟩
  exact ⟨f.symm, by simp [List.map_map]⟩

lemma wordEquiv_trans {α : Type*} {w₁ w₂ w₃ : List α}
    (h₁ : WordEquiv w₁ w₂) (h₂ : WordEquiv w₂ w₃) : WordEquiv w₁ w₃ := by
  rcases h₁ with ⟨f, rfl⟩
  rcases h₂ with ⟨g, rfl⟩
  exact ⟨f.trans g, by simp [List.map_map]⟩

lemma equivalence_wordEquiv {α : Type*} : Equivalence (@WordEquiv α) :=
  ⟨wordEquiv_refl, wordEquiv_symm, wordEquiv_trans⟩

lemma wordEquiv_length {α : Type*} {w₁ w₂ : List α} (h : WordEquiv w₁ w₂) :
    w₁.length = w₂.length := by
  rcases h with ⟨f, rfl⟩
  simp

lemma wordEquiv_reverse {α : Type*} {w₁ w₂ : List α} (h : WordEquiv w₁ w₂) :
    WordEquiv w₁.reverse w₂.reverse := by
  rcases h with ⟨f, rfl⟩
  exact ⟨f, by simp [List.map_reverse]⟩

lemma wordEquiv_of_map_inj {α : Type*} {w₁ w₂ : List α} (g : α → α)
    (hinj : ∀ a ∈ w₁, ∀ b ∈ w₁, g a = g b → a = b) (hmap : w₁.map g = w₂) :
    WordEquiv w₁ w₂ := by
  classical
  suffices h : ∃ f : Equiv.Perm α, ∀ a ∈ w₁, f a = g a by
    rcases h with ⟨f, hf⟩
    exact ⟨f, by rw [List.map_congr_left hf, hmap]⟩
  have hex : ∀ (l : List α), (∀ a ∈ l, ∀ b ∈ l, g a = g b → a = b) →
      ∃ f : Equiv.Perm α, ∀ a ∈ l, f a = g a := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨Equiv.refl α, by simp⟩
    | cons x xs ih =>
      intro hgi
      obtain ⟨f, hf⟩ := ih (fun a ha b hb => hgi a (by simp [ha]) b (by simp [hb]))
      by_cases hx : x ∈ xs
      · refine ⟨f, ?_⟩
        intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with hax | hmem
        · rw [hax]; exact hf x hx
        · exact hf a hmem
      · refine ⟨f.trans (Equiv.swap (f x) (g x)), ?_⟩
        intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | hmem
        · simp
        · have hfx : f a = g a := hf a hmem
          have hne1 : f a ≠ f x := fun h => hx (f.injective h ▸ hmem)
          have hne2 : f a ≠ g x := by
            rw [hfx]
            intro h
            exact hx ((hgi a (by simp [hmem]) x (by simp) h) ▸ hmem)
          rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2, hfx]
  exact hex w₁ hinj

/-! ### Properties of `freshStart`, `freshSOW`, and `IsAscendingOrder` -/

lemma lt_freshStart_of_mem {w : List ℕ} {a : ℕ} (ha : a ∈ w) : a < freshStart w := by
  unfold freshStart
  induction w with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.foldr_cons]
    simp only [List.mem_cons] at ha
    rcases ha with rfl | hmem
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih hmem) (le_max_right _ _)

lemma not_mem_of_freshStart_le {w : List ℕ} {a : ℕ} (h : freshStart w ≤ a) : a ∉ w :=
  fun ha => Nat.not_lt.mpr h (lt_freshStart_of_mem ha)

@[simp]
lemma freshSOW_length (w : List ℕ) (ν : ℕ) : (freshSOW w ν).length = ν := by
  simp [freshSOW]

lemma freshSOW_nodup (w : List ℕ) (ν : ℕ) : (freshSOW w ν).Nodup := by
  exact List.nodup_range'

lemma freshSOW_isSOW (w : List ℕ) {ν : ℕ} (hν : 1 ≤ ν) : IsSOW (freshSOW w ν) := by
  refine ⟨?_, freshSOW_nodup w ν⟩
  intro h
  have := congrArg List.length h
  simp at this
  omega

lemma freshSOW_disjoint (w : List ℕ) (ν : ℕ) {a : ℕ} (ha : a ∈ freshSOW w ν) : a ∉ w := by
  simp only [freshSOW, List.mem_range'] at ha
  rcases ha with ⟨i, _, rfl⟩
  exact not_mem_of_freshStart_le (by omega)

lemma mem_freshSOW_iff (w : List ℕ) (ν a : ℕ) :
    a ∈ freshSOW w ν ↔ freshStart w ≤ a ∧ a < freshStart w + ν := by
  simp only [freshSOW, List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨a - freshStart w, by omega, by omega⟩

lemma freshStart_nil : freshStart [] = 0 := by
  unfold freshStart; rfl

lemma freshStart_append (w₁ w₂ : List ℕ) :
    freshStart (w₁ ++ w₂) = max (freshStart w₁) (freshStart w₂) := by
  unfold freshStart
  induction w₁ with
  | nil => simp
  | cons x xs ih => simp [ih, max_assoc]

lemma freshStart_reverse (w : List ℕ) : freshStart w.reverse = freshStart w := by
  unfold freshStart
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, ← freshStart, freshStart_append, freshStart, ih]
    simp [freshStart, max_comm]

lemma freshStart_range (m : ℕ) : freshStart (List.range m) = m := by
  induction m with
  | zero => exact freshStart_nil
  | succ m ih =>
    rw [List.range_succ, freshStart_append, ih]
    simp [freshStart]

lemma freshStart_le_of_forall_lt {w : List ℕ} {k : ℕ} (h : ∀ a ∈ w, a < k) :
    freshStart w ≤ k := by
  unfold freshStart
  induction w with
  | nil => exact Nat.zero_le k
  | cons x xs ih =>
    simp only [List.foldr_cons, max_le_iff]
    exact ⟨h x (by simp), ih (fun a ha => h a (by simp [ha]))⟩

lemma isAscendingFrom_mono_bound {next : ℕ} {w : List ℕ} (h : IsAscendingFrom next w)
    {a : ℕ} (ha : a ∈ w) : a < next + w.length := by
  induction w generalizing next with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha
    rcases h with ⟨hlt, hxs⟩ | ⟨rfl, hxs⟩
    · rcases ha with rfl | hmem
      · simp; omega
      · have := ih hxs hmem; simp at this ⊢; omega
    · rcases ha with rfl | hmem
      · simp
      · have := ih hxs hmem; simp at this ⊢; omega

lemma isAscendingFrom_unique {next : ℕ} {w₁ w₂ : List ℕ} {f : Equiv.Perm ℕ}
    (h₁ : IsAscendingFrom next w₁) (h₂ : IsAscendingFrom next w₂)
    (hfix : ∀ a < next, f a = a) (hmap : w₁.map f = w₂) : w₁ = w₂ := by
  induction w₁ generalizing next w₂ with
  | nil => simpa using hmap.symm
  | cons x xs ih =>
    cases w₂ with
    | nil => simp at hmap
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      rcases hmap with ⟨hxy, htail⟩
      rcases h₁ with ⟨hxlt, hxs⟩ | ⟨hxeq, hxs⟩
      · have hyeq : y = x := by rw [← hxy, hfix x hxlt]
        rw [hyeq] at h₂ ⊢
        rcases h₂ with ⟨_, hys⟩ | ⟨heq, _⟩
        · exact congrArg (x :: ·) (ih hxs hys hfix htail)
        · omega
      · rcases h₂ with ⟨hylt, _⟩ | ⟨hyeq, hys⟩
        · have : f y = y := hfix y hylt
          have : x = y := f.injective (hxy.trans this.symm)
          omega
        · have hfix' : ∀ a < next + 1, f a = a := by
            intro a ha
            by_cases hlt : a < next
            · exact hfix a hlt
            · have : a = next := by omega
              calc f a = f x := by rw [this, hxeq]
                _ = y := hxy
                _ = a := by rw [hyeq, this]
          rw [hxeq, hyeq]
          exact congrArg (next :: ·) (ih hxs hys hfix' htail)

/-- Uniqueness of the ascending-order class representative (`Submission.tex:133`). -/
theorem isAscendingOrder_unique {w₁ w₂ : List ℕ}
    (h₁ : IsAscendingOrder w₁) (h₂ : IsAscendingOrder w₂)
    (heq : WordEquiv w₁ w₂) : w₁ = w₂ := by
  rcases heq with ⟨f, hf⟩
  exact isAscendingFrom_unique h₁ h₂ (fun _ h => absurd h (Nat.not_lt_zero _)) hf

/-- Existence of an ascending-order class representative for every word `w : List ℕ`
(`Submission.tex:133`). -/
theorem exists_isAscendingOrder_equiv (w : List ℕ) :
    ∃ w' : List ℕ, IsAscendingOrder w' ∧ WordEquiv w w' := by
  suffices h : ∀ (l : List ℕ) (next : ℕ) (seen : ℕ → Option ℕ),
      (∀ a b, seen a = some b → b < next) →
      (∀ a₁ a₂ b, seen a₁ = some b → seen a₂ = some b → a₁ = a₂) →
      ∃ g : ℕ → ℕ, (∀ a b, seen a = some b → g a = b) ∧
        (∀ a ∈ l, ∀ b ∈ l, g a = g b → a = b) ∧
        (∀ a ∈ l, ∀ c b, seen c = some b → g a = b → a = c) ∧
        IsAscendingFrom next (l.map g) by
    obtain ⟨g, _, hinj, _, hasc⟩ := h w 0 (fun _ => none) (by simp) (by simp)
    exact ⟨w.map g, hasc, wordEquiv_of_map_inj g hinj rfl⟩
  intro l
  induction l with
  | nil =>
    intro next seen _ _
    refine ⟨fun a => (seen a).getD next, ?_, by simp, by simp, trivial⟩
    intro a b hab
    simp [hab]
  | cons a t ih =>
    intro next seen hlt hinj
    cases hseen : seen a with
    | some b =>
      obtain ⟨g, hg_seen, hg_inj, hg_old, hg_asc⟩ := ih next seen hlt hinj
      have hga : g a = b := hg_seen a b hseen
      refine ⟨g, hg_seen, ?_, ?_, ?_⟩
      · intro x hx y hy hxy
        simp only [List.mem_cons] at hx hy
        rcases hx with hxa | hx <;> rcases hy with hya | hy
        · exact hxa.trans hya.symm
        · rw [hxa] at hxy ⊢
          exact (hg_old y hy a b hseen (hxy.symm.trans hga)).symm
        · rw [hya] at hxy ⊢
          exact hg_old x hx a b hseen (hxy.trans hga)
        · exact hg_inj x hx y hy hxy
      · intro x hx c d hcd hgx
        simp only [List.mem_cons] at hx
        rcases hx with hxa | hx
        · rw [hxa] at hgx ⊢
          exact hinj a c b hseen (hga ▸ hgx ▸ hcd)
        · exact hg_old x hx c d hcd hgx
      · simp only [List.map_cons, IsAscendingFrom, hga]
        exact Or.inl ⟨hlt a b hseen, hg_asc⟩
    | none =>
      let seen' : ℕ → Option ℕ := fun x => if x = a then some next else seen x
      have hlt' : ∀ x b, seen' x = some b → b < next + 1 := by
        intro x b hxb
        simp only [seen'] at hxb
        split_ifs at hxb with hxa
        · cases hxb; omega
        · have := hlt x b hxb; omega
      have hinj' : ∀ x₁ x₂ b, seen' x₁ = some b → seen' x₂ = some b → x₁ = x₂ := by
        intro x₁ x₂ b h1 h2
        simp only [seen'] at h1 h2
        split_ifs at h1 h2 with h1a h2a h2a
        · exact h1a.trans h2a.symm
        · cases h1; have := hlt x₂ next h2; omega
        · cases h2; have := hlt x₁ next h1; omega
        · exact hinj x₁ x₂ b h1 h2
      obtain ⟨g, hg_seen', hg_inj, hg_old, hg_asc⟩ := ih (next + 1) seen' hlt' hinj'
      have hga : g a = next := hg_seen' a next (by simp [seen'])
      have hg_seen : ∀ x b, seen x = some b → g x = b := by
        intro x b hxb
        apply hg_seen' x b
        simp only [seen']
        split_ifs with hxa
        · subst hxa; rw [hseen] at hxb; cases hxb
        · exact hxb
      refine ⟨g, hg_seen, ?_, ?_, ?_⟩
      · intro x hx y hy hxy
        simp only [List.mem_cons] at hx hy
        rcases hx with hxa | hx <;> rcases hy with hya | hy
        · exact hxa.trans hya.symm
        · rw [hxa] at hxy ⊢
          exact (hg_old y hy a next (by simp [seen']) (hxy.symm.trans hga)).symm
        · rw [hya] at hxy ⊢
          exact hg_old x hx a next (by simp [seen']) (hxy.trans hga)
        · exact hg_inj x hx y hy hxy
      · intro x hx c d hcd hgx
        simp only [List.mem_cons] at hx
        rcases hx with hxa | hx
        · rw [hxa] at hgx
          have := hlt c d hcd; rw [hga] at hgx; omega
        · have hcd' : seen' c = some d := by
            simp only [seen']
            split_ifs with hca
            · subst hca; rw [hseen] at hcd; cases hcd
            · exact hcd
          exact hg_old x hx c d hcd' hgx
      · simp only [List.map_cons, IsAscendingFrom, hga]
        exact Or.inr ⟨trivial, hg_asc⟩

/-! ### Basic Properties of `insertWord` and `Insertion` -/

@[simp]
lemma applySecond_rep {α : Type*} (u : List α) : InsertionKind.rep.applySecond u = u := by
  unfold InsertionKind.applySecond; rfl

@[simp]
lemma applySecond_ret {α : Type*} (u : List α) :
    InsertionKind.ret.applySecond u = u.reverse := by
  unfold InsertionKind.applySecond; rfl

@[simp]
lemma applySecond_length {α : Type*} (σ : InsertionKind) (u : List α) :
    (σ.applySecond u).length = u.length := by
  cases σ <;> simp

@[simp]
lemma applySecond_count {α : Type*} [DecidableEq α] (σ : InsertionKind) (u : List α) (a : α) :
    (σ.applySecond u).count a = u.count a := by
  cases σ <;> simp

@[simp]
lemma applySecond_mem {α : Type*} (σ : InsertionKind) (u : List α) (a : α) :
    a ∈ σ.applySecond u ↔ a ∈ u := by
  cases σ <;> simp

lemma applySecond_map {α β : Type*} (σ : InsertionKind) (f : α → β) (u : List α) :
    (σ.applySecond u).map f = σ.applySecond (u.map f) := by
  cases σ <;> simp [List.map_reverse]

lemma insertWord_split (w : List ℕ) (I : Insertion) :
    insertWord w I =
      w.take (I.k - 1) ++ freshSOW w I.len ++
      (w.drop (I.k - 1)).take (I.l - I.k) ++ I.kind.applySecond (freshSOW w I.len) ++
      w.drop (I.l - 1) := by
  unfold insertWord; rfl

lemma word_three_split {α : Type*} (w : List α) {k l : ℕ}
    (hk : 1 ≤ k) (hkl : k ≤ l) :
    w.take (k - 1) ++ (w.drop (k - 1)).take (l - k) ++ w.drop (l - 1) = w := by
  have h1 : k - 1 + (l - k) = l - 1 := by omega
  have h2 : (w.drop (k - 1)).take (l - k) ++ w.drop (l - 1) = w.drop (k - 1) := by
    have hdrop : w.drop (l - 1) = (w.drop (k - 1)).drop (l - k) := by
      rw [List.drop_drop, h1]
    rw [hdrop, List.take_append_drop]
  rw [List.append_assoc, h2, List.take_append_drop]

lemma insertWord_eq_of_split {w z₁ z₂ z₃ : List ℕ} {I : Insertion}
    (hw : w = z₁ ++ z₂ ++ z₃) (hk1 : 1 ≤ I.k) (hk : I.k - 1 = z₁.length)
    (hl : I.l - 1 = (z₁ ++ z₂).length) (hkl : I.k ≤ I.l) :
    insertWord w I = z₁ ++ freshSOW w I.len ++ z₂ ++
      I.kind.applySecond (freshSOW w I.len) ++ z₃ := by
  have h1 : w.take (I.k - 1) = z₁ := by
    rw [hw, hk, List.append_assoc, List.take_left]
  have h2 : (w.drop (I.k - 1)).take (I.l - I.k) = z₂ := by
    have hlen : I.l - I.k = z₂.length := by
      simp only [List.length_append] at hl; omega
    rw [hw, hk, List.append_assoc, List.drop_left, hlen, List.take_left]
  have h3 : w.drop (I.l - 1) = z₃ := by
    rw [hw, hl, List.drop_left]
  rw [insertWord_split, h1, h2, h3]

lemma insertWord_length {w : List ℕ} {I : Insertion} (hI : I.ValidFor w) :
    (insertWord w I).length = w.length + 2 * I.len := by
  rcases hI with ⟨_, hk, hkl, _⟩
  have hsp := word_three_split w hk hkl
  have hlen : (w.take (I.k - 1)).length + ((w.drop (I.k - 1)).take (I.l - I.k)).length +
      (w.drop (I.l - 1)).length = w.length := by
    have := congrArg List.length hsp
    simp only [List.length_append] at this
    omega
  simp only [insertWord_split, List.length_append, freshSOW_length, applySecond_length]
  omega

lemma insertWord_isDOW {w : List ℕ} {I : Insertion} (hw : IsDOW w) (hI : I.ValidFor w) :
    IsDOW (insertWord w I) := by
  rcases hI with ⟨_, hk, hkl, _⟩
  have hsp := word_three_split w hk hkl
  intro a
  have hcw : (w.take (I.k - 1)).count a + ((w.drop (I.k - 1)).take (I.l - I.k)).count a +
      (w.drop (I.l - 1)).count a = w.count a := by
    have := congrArg (List.count a) hsp
    simp only [List.count_append] at this
    omega
  have hci : (insertWord w I).count a = w.count a + 2 * (freshSOW w I.len).count a := by
    simp only [insertWord_split, List.count_append, applySecond_count]
    omega
  rw [hci]
  by_cases ha : a ∈ freshSOW w I.len
  · have haw : a ∉ w := freshSOW_disjoint w I.len ha
    have hcw0 : w.count a = 0 := List.count_eq_zero.mpr haw
    have hcu1 : (freshSOW w I.len).count a = 1 :=
      List.count_eq_one_of_mem (freshSOW_nodup w I.len) ha
    omega
  · have hcu0 : (freshSOW w I.len).count a = 0 := List.count_eq_zero.mpr ha
    rcases hw a with h0 | h2 <;> omega

/-- Replacing the inserted fresh SOW by any other SOW of the same length disjoint from `w` gives
an equivalent word. -/
lemma insertWord_equiv_of_fresh {w z₁ z₂ z₃ u : List ℕ} {I : Insertion}
    (hw : w = z₁ ++ z₂ ++ z₃) (hI : I.ValidFor w)
    (hk : I.k - 1 = z₁.length) (hl : I.l - 1 = (z₁ ++ z₂).length)
    (hu_nodup : u.Nodup) (hu_len : u.length = I.len) (hu_disj : ∀ a ∈ u, a ∉ w) :
    WordEquiv (insertWord w I) (z₁ ++ u ++ z₂ ++ I.kind.applySecond u ++ z₃) := by
  rcases hI with ⟨_, hk1, hkl, _⟩
  rw [insertWord_eq_of_split hw hk1 hk hl hkl]
  set u₀ := freshSOW w I.len
  let g : ℕ → ℕ := fun a =>
    if h : freshStart w ≤ a ∧ a < freshStart w + I.len then
      u[a - freshStart w]'(by omega)
    else a
  have hg_w : ∀ a ∈ w, g a = a := by
    intro a ha
    have hlt := lt_freshStart_of_mem ha
    have hneg : ¬ (freshStart w ≤ a ∧ a < freshStart w + I.len) := by omega
    simp [g, hneg]
  have hg_u₀ : u₀.map g = u := by
    apply List.ext_getElem
    · simp [u₀, hu_len]
    · intro i h1 h2
      simp only [List.getElem_map]
      have hu0i : u₀[i]'(by simpa [u₀] using h1) = freshStart w + i := by
        simp [u₀, freshSOW]
      have hi : i < I.len := by simpa [u₀] using h1
      have hcond : freshStart w ≤ u₀[i]'(by simpa [u₀] using h1) ∧
          u₀[i]'(by simpa [u₀] using h1) < freshStart w + I.len := by
        rw [hu0i]; omega
      simp only [g, hcond]
      have hsub : u₀[i]'(by simpa [u₀] using h1) - freshStart w = i := by
        rw [hu0i]; omega
      simp [hsub]
  have hg_z1 : z₁.map g = z₁ := by
    rw [List.map_congr_left (fun a ha => hg_w a (by simp [hw, ha])), List.map_id']
  have hg_z2 : z₂.map g = z₂ := by
    rw [List.map_congr_left (fun a ha => hg_w a (by simp [hw, ha])), List.map_id']
  have hg_z3 : z₃.map g = z₃ := by
    rw [List.map_congr_left (fun a ha => hg_w a (by simp [hw, ha])), List.map_id']
  apply wordEquiv_of_map_inj g
  · intro a ha b hb hgab
    have hmem_iff : ∀ x, x ∈ z₁ ++ u₀ ++ z₂ ++ I.kind.applySecond u₀ ++ z₃ ↔ x ∈ w ∨ x ∈ u₀ := by
      intro x
      simp [hw, applySecond_mem]
      tauto
    rcases (hmem_iff a).mp ha with haw | hau <;> rcases (hmem_iff b).mp hb with hbw | hbu
    · rwa [hg_w a haw, hg_w b hbw] at hgab
    · rw [hg_w a haw] at hgab
      have hbu' := (mem_freshSOW_iff w I.len b).mp hbu
      have hgb : g b ∈ u := by simp only [g, hbu']; exact List.getElem_mem _
      exact absurd haw (hgab ▸ hu_disj (g b) hgb)
    · rw [hg_w b hbw] at hgab
      have hau' := (mem_freshSOW_iff w I.len a).mp hau
      have hga : g a ∈ u := by simp only [g, hau']; exact List.getElem_mem _
      exact absurd hbw (hgab.symm ▸ hu_disj (g a) hga)
    · have hau' := (mem_freshSOW_iff w I.len a).mp hau
      have hbu' := (mem_freshSOW_iff w I.len b).mp hbu
      simp only [g, hau', hbu'] at hgab
      have hidx := (List.Nodup.getElem_inj_iff hu_nodup).mp hgab
      omega
  · simp [List.map_append, hg_z1, hg_z2, hg_z3, hg_u₀, applySecond_map]

/-- Reversal of an insertion (`Submission.tex:169`):
`(w ⋆ ℐ(ν, k, ℓ))^R ~ w^R ⋆ ℐ(ν, |w| + 2 - ℓ, |w| + 2 - k)`. -/
theorem insertWord_reverse_equiv {w : List ℕ} {I : Insertion} (hI : I.ValidFor w) :
    WordEquiv (insertWord w I).reverse
      (insertWord w.reverse ⟨I.kind, I.len, w.length + 2 - I.l, w.length + 2 - I.k⟩) := by
  rcases hI with ⟨hν, hk, hkl, hl⟩
  set z₁ := w.take (I.k - 1)
  set z₂ := (w.drop (I.k - 1)).take (I.l - I.k)
  set z₃ := w.drop (I.l - 1)
  have hw : w = z₁ ++ z₂ ++ z₃ := (word_three_split w hk hkl).symm
  have hz1 : z₁.length = I.k - 1 := by simp [z₁]; omega
  have hz2 : z₂.length = I.l - I.k := by simp [z₂]; omega
  have hz3 : z₃.length = w.length - (I.l - 1) := by simp [z₃]
  have hwr : w.reverse = z₃.reverse ++ z₂.reverse ++ z₁.reverse := by
    conv_lhs => rw [hw]
    simp [List.append_assoc]
  let I' : Insertion := ⟨I.kind, I.len, w.length + 2 - I.l, w.length + 2 - I.k⟩
  have hI' : I'.ValidFor w.reverse := by
    refine ⟨hν, ?_, ?_, ?_⟩
    · change 1 ≤ w.length + 2 - I.l; omega
    · change w.length + 2 - I.l ≤ w.length + 2 - I.k; omega
    · change w.length + 2 - I.k ≤ w.reverse.length + 1; rw [List.length_reverse]; omega
  have hk' : I'.k - 1 = z₃.reverse.length := by
    change (w.length + 2 - I.l) - 1 = z₃.reverse.length
    rw [List.length_reverse, hz3]; omega
  have hl' : I'.l - 1 = (z₃.reverse ++ z₂.reverse).length := by
    change (w.length + 2 - I.k) - 1 = (z₃.reverse ++ z₂.reverse).length
    rw [List.length_append, List.length_reverse, List.length_reverse, hz3, hz2]; omega
  set u := freshSOW w I.len
  have hrev_lhs : (insertWord w I).reverse =
      z₃.reverse ++ (I.kind.applySecond u).reverse ++ z₂.reverse ++ u.reverse ++ z₁.reverse := by
    rw [insertWord_split]
    simp [z₁, z₂, z₃, u, List.append_assoc]
  rw [hrev_lhs]
  cases hk_kind : I.kind with
  | rep =>
    have hdisj : ∀ a ∈ u.reverse, a ∉ w.reverse := by
      intro a ha
      rw [List.mem_reverse] at ha ⊢
      exact freshSOW_disjoint w I.len ha
    have heq := insertWord_equiv_of_fresh (I := I') hwr hI' hk' hl'
      (List.nodup_reverse.mpr (freshSOW_nodup w I.len)) (by simp [I']) hdisj
    have hI'_eq : I' = ⟨.rep, I.len, w.length + 2 - I.l, w.length + 2 - I.k⟩ := by
      simp [I', hk_kind]
    rw [hI'_eq] at heq
    exact wordEquiv_symm (by simpa [applySecond_rep] using heq)
  | ret =>
    have hdisj : ∀ a ∈ u, a ∉ w.reverse := by
      intro a ha
      rw [List.mem_reverse]
      exact freshSOW_disjoint w I.len ha
    have heq := insertWord_equiv_of_fresh (I := I') hwr hI' hk' hl'
      (freshSOW_nodup w I.len) (by simp [I']) hdisj
    have hI'_eq : I' = ⟨.ret, I.len, w.length + 2 - I.l, w.length + 2 - I.k⟩ := by
      simp [I', hk_kind]
    rw [hI'_eq] at heq
    exact wordEquiv_symm (by simpa [applySecond_ret, List.reverse_reverse] using heq)

/-- Remark `lem_equal-ins` (`Submission.tex:174-179`), part 1:
equivalent insertions into the same word must insert SOWs of the same length. -/
theorem eq_len_of_insertWord_equiv {w : List ℕ} {I₁ I₂ : Insertion}
    (h₁ : I₁.ValidFor w) (h₂ : I₂.ValidFor w)
    (heq : WordEquiv (insertWord w I₁) (insertWord w I₂)) : I₁.len = I₂.len := by
  have hlen := wordEquiv_length heq
  rw [insertWord_length h₁, insertWord_length h₂] at hlen
  omega

/-- Insertions respect word equivalence: if `w₁ ~ w₂`, then `w₁ ⋆ I ~ w₂ ⋆ I`. -/
lemma insertWord_congr_equiv {w₁ w₂ : List ℕ} {I : Insertion}
    (hI : I.ValidFor w₁) (heq : WordEquiv w₁ w₂) :
    WordEquiv (insertWord w₁ I) (insertWord w₂ I) := by
  rcases heq with ⟨f, rfl⟩
  have hI2 : I.ValidFor (w₁.map f) := by simpa [Insertion.ValidFor] using hI
  rcases hI with ⟨_, hk, hkl, hl⟩
  set z₁ := w₁.take (I.k - 1)
  set z₂ := (w₁.drop (I.k - 1)).take (I.l - I.k)
  set z₃ := w₁.drop (I.l - 1)
  have hw1 : w₁ = z₁ ++ z₂ ++ z₃ := (word_three_split w₁ hk hkl).symm
  have hw2 : w₁.map f = z₁.map f ++ z₂.map f ++ z₃.map f := by
    conv_lhs => rw [hw1]
    simp [List.map_append]
  have hk2 : I.k - 1 = (z₁.map f).length := by simp [z₁]; omega
  have hl2 : I.l - 1 = (z₁.map f ++ z₂.map f).length := by simp [z₁, z₂]; omega
  set u := freshSOW w₁ I.len
  have hmap : (insertWord w₁ I).map f =
      z₁.map f ++ u.map f ++ z₂.map f ++ I.kind.applySecond (u.map f) ++ z₃.map f := by
    rw [insertWord_split]
    simp [z₁, z₂, z₃, u, List.map_append, applySecond_map]
  have h1 : WordEquiv (insertWord w₁ I)
      (z₁.map f ++ u.map f ++ z₂.map f ++ I.kind.applySecond (u.map f) ++ z₃.map f) :=
    ⟨f, hmap⟩
  have hdisj : ∀ a ∈ u.map f, a ∉ w₁.map f := by
    intro a ha haw
    rw [List.mem_map] at ha haw
    rcases ha with ⟨x, hx, rfl⟩
    rcases haw with ⟨y, hy, hxy⟩
    have := f.injective hxy
    subst this
    exact freshSOW_disjoint w₁ I.len hx hy
  have h2 := insertWord_equiv_of_fresh (I := I) hw2 hI2 hk2 hl2
    ((List.nodup_map_iff f.injective).mpr (freshSOW_nodup w₁ I.len))
    (by simp) hdisj
  exact wordEquiv_trans h1 (wordEquiv_symm h2)

/-- Remark `lem_equal-ins` (`Submission.tex:174-179`), part 2:
equivalence of two insertions is invariant under replacing `w` by any equivalent word `w'`. -/
theorem insertWord_equiv_of_wordEquiv {w w' : List ℕ} {I₁ I₂ : Insertion}
    (h₁ : I₁.ValidFor w) (h₂ : I₂.ValidFor w)
    (hw : WordEquiv w' w) (hins : WordEquiv (insertWord w I₁) (insertWord w I₂)) :
    WordEquiv (insertWord w' I₁) (insertWord w' I₂) := by
  have hlen := wordEquiv_length hw
  have h₁' : I₁.ValidFor w' := by simpa [Insertion.ValidFor, hlen] using h₁
  have h₂' : I₂.ValidFor w' := by simpa [Insertion.ValidFor, hlen] using h₂
  exact wordEquiv_trans (insertWord_congr_equiv h₁' hw)
    (wordEquiv_trans hins (wordEquiv_symm (insertWord_congr_equiv h₂' hw)))

/-- Section 3 observation (`Submission.tex:254-255`): if two equivalent insertions into `w` have
the same first position `k₁ = k₂`, then they also have the same second position `ℓ₁ = ℓ₂`. -/
theorem eq_l_of_eq_k {w : List ℕ} {I₁ I₂ : Insertion}
    (h₁ : I₁.ValidFor w) (h₂ : I₂.ValidFor w)
    (heq : WordEquiv (insertWord w I₁) (insertWord w I₂)) (hk : I₁.k = I₂.k) :
    I₁.l = I₂.l := by
  have hlen : I₁.len = I₂.len := eq_len_of_insertWord_equiv h₁ h₂ heq
  rcases heq with ⟨f, hf⟩
  rcases h₁ with ⟨hν, hk1, hkl1, hl1⟩
  rcases h₂ with ⟨_, hk2, hkl2, hl2⟩
  set u := freshSOW w I₁.len
  have hu2 : freshSOW w I₂.len = u := by simp [u, hlen]
  have hpref_gen : ∀ (I : Insertion), I.ValidFor w → I.k = I₁.k → I.len = I₁.len →
      (insertWord w I).take (I₁.k - 1 + I₁.len) = w.take (I₁.k - 1) ++ u := by
    intro I hI hIk hIl
    rw [insertWord_split, hIk, hIl]
    have htk : (w.take (I₁.k - 1) ++ u).length = I₁.k - 1 + I₁.len := by
      simp only [List.length_append, List.length_take, freshSOW_length, u]
      omega
    have hrw : w.take (I₁.k - 1) ++ u ++ (w.drop (I₁.k - 1)).take (I.l - I₁.k) ++
        I.kind.applySecond u ++ w.drop (I.l - 1) =
        (w.take (I₁.k - 1) ++ u) ++
        ((w.drop (I₁.k - 1)).take (I.l - I₁.k) ++ I.kind.applySecond u ++ w.drop (I.l - 1)) := by
      simp [List.append_assoc]
    change (w.take (I₁.k - 1) ++ u ++ (w.drop (I₁.k - 1)).take (I.l - I₁.k) ++
        I.kind.applySecond u ++ w.drop (I.l - 1)).take (I₁.k - 1 + I₁.len) = _
    rw [hrw, ← htk, List.take_left]
  have hpref := hpref_gen I₁ ⟨hν, hk1, hkl1, hl1⟩ rfl rfl
  have hpref2 := hpref_gen I₂ ⟨by omega, hk2, hkl2, hl2⟩ hk.symm hlen.symm
  have hmap_u : u.map f = u := by
    have ht := congrArg (List.take (I₁.k - 1 + I₁.len)) hf
    rw [← List.map_take, hpref, hpref2, List.map_append] at ht
    exact List.append_inj_right ht (by simp)
  have hpos_mem : ∀ (I : Insertion) (hI : I.ValidFor w), I.len = I₁.len →
      (insertWord w I)[I.l - 1 + I.len]'(by
        have := hI.2.2.2; have := hI.1; rw [insertWord_length hI]; omega) ∈ u := by
    intro I hI hIl
    have h1 : (w.take (I.k - 1) ++ freshSOW w I.len ++
        (w.drop (I.k - 1)).take (I.l - I.k)).length = I.l - 1 + I.len := by
      rcases hI with ⟨_, h1, h2, h3⟩; simp; omega
    have hlt_len : 0 < (I.kind.applySecond (freshSOW w I.len)).length := by
      have := hI.1; simp; omega
    have hget : (insertWord w I)[I.l - 1 + I.len]? =
        some ((I.kind.applySecond (freshSOW w I.len))[0]'hlt_len) := by
      rw [insertWord_split, List.append_assoc, List.getElem?_append_right (by omega)]
      simp only [h1, Nat.sub_self]
      rw [List.getElem?_append_left hlt_len, List.getElem?_eq_getElem hlt_len]
    have hidx : I.l - 1 + I.len < (insertWord w I).length := by
      have := hI.2.2.2; have := hI.1; rw [insertWord_length hI]; omega
    rw [List.getElem?_eq_getElem hidx, Option.some.injEq] at hget
    rw [hget]
    have hm : (I.kind.applySecond (freshSOW w I.len))[0]'hlt_len ∈
        I.kind.applySecond (freshSOW w I.len) := List.getElem_mem hlt_len
    rw [applySecond_mem] at hm
    simpa [u, hIl] using hm
  have hpos_not_mem : ∀ (I : Insertion) (hI : I.ValidFor w), I.len = I₁.len →
      ∀ (idx : ℕ) (hidx : idx < (insertWord w I).length),
      I.k - 1 + I.len ≤ idx → idx < I.l - 1 + I.len → (insertWord w I)[idx] ∉ u := by
    intro I hI _ idx hidx hlo hhi
    rcases hI with ⟨_, h1, h2, h3⟩
    have hlen1 : (w.take (I.k - 1) ++ freshSOW w I.len).length = I.k - 1 + I.len := by
      simp; omega
    have hlen2 : ((w.drop (I.k - 1)).take (I.l - I.k)).length = I.l - I.k := by
      simp; omega
    have hsub_lt : idx - (I.k - 1 + I.len) < ((w.drop (I.k - 1)).take (I.l - I.k)).length := by
      omega
    have hget : (insertWord w I)[idx]? =
        some (((w.drop (I.k - 1)).take (I.l - I.k))[idx - (I.k - 1 + I.len)]'hsub_lt) := by
      rw [insertWord_split]
      have hrw : w.take (I.k - 1) ++ freshSOW w I.len ++
          (w.drop (I.k - 1)).take (I.l - I.k) ++ I.kind.applySecond (freshSOW w I.len) ++
          w.drop (I.l - 1) =
          ((w.take (I.k - 1) ++ freshSOW w I.len) ++ (w.drop (I.k - 1)).take (I.l - I.k)) ++
          (I.kind.applySecond (freshSOW w I.len) ++ w.drop (I.l - 1)) := by
        simp [List.append_assoc]
      rw [hrw, List.getElem?_append_left (by simp [hlen2]; omega)]
      rw [List.getElem?_append_right (by omega)]
      simp only [hlen1, List.getElem?_eq_getElem hsub_lt]
    rw [List.getElem?_eq_getElem hidx, Option.some.injEq] at hget
    rw [hget]
    have hmem_w : ((w.drop (I.k - 1)).take (I.l - I.k))[idx - (I.k - 1 + I.len)]'hsub_lt ∈ w :=
      List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem hsub_lt))
    exact fun hu => freshSOW_disjoint w I₁.len hu hmem_w
  have hf_mem : ∀ a, f a ∈ u ↔ a ∈ u := by
    intro a
    constructor
    · intro hfa
      rw [← hmap_u, List.mem_map] at hfa
      rcases hfa with ⟨b, hb, hba⟩
      exact f.injective hba ▸ hb
    · intro ha
      rw [← hmap_u, List.mem_map]
      exact ⟨a, ha, rfl⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hmem1 := hpos_mem I₁ ⟨hν, hk1, hkl1, hl1⟩ rfl
    have hidx_lt : I₁.l - 1 + I₁.len < (insertWord w I₁).length := by
      rw [insertWord_length ⟨hν, hk1, hkl1, hl1⟩]; omega
    have hidx2_lt : I₁.l - 1 + I₁.len < (insertWord w I₂).length := by
      rw [insertWord_length ⟨by omega, hk2, hkl2, hl2⟩]; omega
    have hget_eq : f ((insertWord w I₁)[I₁.l - 1 + I₁.len]'hidx_lt) =
        (insertWord w I₂)[I₁.l - 1 + I₁.len]'hidx2_lt := by
      have := congrArg (fun l => l[I₁.l - 1 + I₁.len]?) hf
      simpa [hidx_lt, hidx2_lt] using this
    have hin : (insertWord w I₂)[I₁.l - 1 + I₁.len]'hidx2_lt ∈ u := by
      rw [← hget_eq, hf_mem]; exact hmem1
    exact hpos_not_mem I₂ ⟨by omega, hk2, hkl2, hl2⟩ hlen.symm
      (I₁.l - 1 + I₁.len) hidx2_lt (by omega) (by omega) hin
  · have hmem2 := hpos_mem I₂ ⟨by omega, hk2, hkl2, hl2⟩ hlen.symm
    have hidx_lt : I₂.l - 1 + I₂.len < (insertWord w I₁).length := by
      rw [insertWord_length ⟨hν, hk1, hkl1, hl1⟩]; omega
    have hidx2_lt : I₂.l - 1 + I₂.len < (insertWord w I₂).length := by
      rw [insertWord_length ⟨by omega, hk2, hkl2, hl2⟩]; omega
    have hget_eq : f ((insertWord w I₁)[I₂.l - 1 + I₂.len]'hidx_lt) =
        (insertWord w I₂)[I₂.l - 1 + I₂.len]'hidx2_lt := by
      have := congrArg (fun l => l[I₂.l - 1 + I₂.len]?) hf
      simpa [hidx_lt, hidx2_lt] using this
    have hin : (insertWord w I₁)[I₂.l - 1 + I₂.len]'hidx_lt ∈ u := by
      rw [← hf_mem, hget_eq]; exact hmem2
    exact hpos_not_mem I₁ ⟨hν, hk1, hkl1, hl1⟩ rfl
      (I₂.l - 1 + I₂.len) hidx_lt (by omega) (by omega) hin

/-- Section 2 Example (`Submission.tex:135-137`): `121323` (`[0, 1, 0, 2, 1, 2]`) and
`131232` (`[0, 2, 0, 1, 2, 1]`) are equivalent, with the first in ascending order and the second
not in ascending order. -/
theorem example_ascending_order :
    WordEquiv [0, 1, 0, 2, 1, 2] [0, 2, 0, 1, 2, 1] ∧
    IsAscendingOrder [0, 1, 0, 2, 1, 2] ∧
    ¬ IsAscendingOrder [0, 2, 0, 1, 2, 1] := by
  refine ⟨⟨Equiv.swap 1 2, by decide⟩, ?_, ?_⟩
  · simp [IsAscendingOrder, IsAscendingFrom]
  · simp [IsAscendingOrder, IsAscendingFrom]

/-- Section 2 Example `insert_ex` (`Submission.tex:156-163`):
with `w = 1232314554` (`[0, 1, 2, 1, 2, 0, 3, 4, 4, 3]`), we have
`w ⋆ ρ(2, 4, 6) ~ w ⋆ ρ(2, 2, 4)`, `w ⋆ τ(2, 7, 11) ~ w ⋆ τ(2, 9, 9)`, and
`¬ (w ⋆ ρ(2, 4, 6) ~ w ⋆ τ(2, 7, 11))`. -/
theorem example_insert_ex :
    let w := [0, 1, 2, 1, 2, 0, 3, 4, 4, 3]
    let w₁ := insertWord w (Insertion.rho 2 4 6)
    let w₂ := insertWord w (Insertion.rho 2 2 4)
    let w₃ := insertWord w (Insertion.tau 2 7 11)
    let w₄ := insertWord w (Insertion.tau 2 9 9)
    WordEquiv w₁ w₂ ∧ WordEquiv w₃ w₄ ∧ ¬ WordEquiv w₁ w₃ := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(Equiv.swap 1 5).trans (Equiv.swap 2 6), ?_⟩
    decide
  · refine ⟨(Equiv.swap 3 5).trans (Equiv.swap 4 6), ?_⟩
    decide
  · rintro ⟨f, hf⟩
    have hw1 : insertWord [0, 1, 2, 1, 2, 0, 3, 4, 4, 3] (Insertion.rho 2 4 6) =
        [0, 1, 2, 5, 6, 1, 2, 5, 6, 0, 3, 4, 4, 3] := by decide
    have hw3 : insertWord [0, 1, 2, 1, 2, 0, 3, 4, 4, 3] (Insertion.tau 2 7 11) =
        [0, 1, 2, 1, 2, 0, 5, 6, 3, 4, 4, 3, 6, 5] := by decide
    rw [hw1, hw3] at hf
    have h1 : f 1 = 1 := by
      have := congrArg (fun l => l[1]?) hf; simpa using this
    have h3 : f 5 = 1 := by
      have := congrArg (fun l => l[3]?) hf; simpa using this
    have : (5 : ℕ) = 1 := f.injective (h3.trans h1.symm)
    omega

end

end Papers.arxiv_1811_11739

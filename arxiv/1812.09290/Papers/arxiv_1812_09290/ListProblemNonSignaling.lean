module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jop Briët, Harry Buhrman, Debbie Leung,
   Teresa Piovesan, Florian Speelman, "Round elimination in exact communication complexity",
   arXiv:1812.09290, https://arxiv.org/abs/1812.09290, DOI:
   https://doi.org/10.4230/LIPIcs.TQC.2015.206. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_09290.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Non-Signaling Correlations and One-Round Non-Signaling List Complexity (Section 4.4)

This module formalizes the non-signaling communication model and one-round list-problem lemma of
Section 4.4 of Briët, Buhrman, Leung, Piovesan, and Speelman, *Round elimination in exact
communication complexity* (`arXiv:1812.09290`):

## Main definitions

* `Papers.arxiv_1812_09290.NonSignalingCorrelation`: bipartite non-signaling correlation box
  `P(a, b | s, t)`.
* `Papers.arxiv_1812_09290.OneRoundNSProtocol`: one-round classical communication protocol
  assisted by a shared non-signaling correlation box.

## Main results

* `Papers.arxiv_1812_09290.oneRoundNSCC_list` (Section 4.4 Lemma): for every list family `L`,
  there exists an exact one-round non-signaling protocol for `L-list` using `⌈log₂ ω(L)⌉` bits,
  and this is optimal.
-/

public section

namespace Papers.arxiv_1812_09290

/-! ### 5. Non-Signaling Correlations and One-Round Non-Signaling Complexity (Section 4.4) -/

section NonSignaling

/-- Bipartite non-signaling correlation box `P(a, b | s, t)` (Section 4.4): nonnegative joint
probability distributions whose Alice and Bob marginals depend only on their own inputs. -/
structure NonSignalingCorrelation (S T A B : Type*) [Fintype A] [Fintype B] where
  /-- Joint output probability `P(a, b | s, t)`. -/
  prob : S → T → A → B → ℝ
  /-- Every probability is nonnegative. -/
  nonneg : ∀ s t a b, 0 ≤ prob s t a b
  /-- Joint distribution sums to `1` for every input pair `(s, t)`. -/
  sum_one : ∀ s t, ∑ a : A, ∑ b : B, prob s t a b = 1
  /-- Alice's marginal distribution does not depend on Bob's input `t`. -/
  ns_alice : ∀ s t t' a, ∑ b : B, prob s t a b = ∑ b : B, prob s t' a b
  /-- Bob's marginal distribution does not depend on Alice's input `s`. -/
  ns_bob : ∀ s s' t b, ∑ a : A, prob s t a b = ∑ a : A, prob s' t a b

/-- A one-round (Alice-to-Bob) exact communication protocol assisted by a shared non-signaling
correlation box `corr`. -/
structure OneRoundNSProtocol (X Y R : Type*) where
  /-- Alice's box output alphabet. -/
  A : Type
  /-- Bob's box output alphabet. -/
  B : Type
  /-- Fintype instance for Alice's box output alphabet. -/
  [fintypeA : Fintype A]
  /-- Fintype instance for Bob's box output alphabet. -/
  [fintypeB : Fintype B]
  /-- Shared non-signaling correlation box. -/
  corr : NonSignalingCorrelation X Y A B
  /-- Number of classical bits communicated from Alice to Bob. -/
  bits : ℕ
  /-- Alice's classical message determined by her input `x` and box output `a`. -/
  msg : X → A → Fin (2 ^ bits)
  /-- Bob's output determined by his input `y`, box output `b`, and Alice's message. -/
  out : Y → B → Fin (2 ^ bits) → R

attribute [local instance] OneRoundNSProtocol.fintypeA OneRoundNSProtocol.fintypeB

/-- Exactness of a one-round non-signaling protocol on promise domain `D`: every pair of box
outputs `(a, b)` occurring with positive probability leads Bob to output `f x y`. -/
def OneRoundNSProtocol.SolvesExact {X Y R : Type*} (P : OneRoundNSProtocol X Y R)
    (D : Set (X × Y)) (f : X → Y → R) : Prop :=
  ∀ x y, (x, y) ∈ D → ∀ a b, 0 < P.corr.prob x y a b → P.out y b (P.msg x a) = f x y

/-- **Section 4.4 Lemma (Upper Bound)**: for every nonempty list family `L` on a finite nonempty
set `X` with `ω(L) ≥ 1`, there is a one-round non-signaling protocol solving `L-list` using
`⌈log₂ ω(L)⌉` bits of communication. -/
theorem exists_oneRoundNSProtocol_list {X : Type*} [Nonempty X]
    (L : Finset (Finset X)) (hω : 1 ≤ maxListCard L) :
    ∃ P : OneRoundNSProtocol X (Finset X) X,
      P.bits = Nat.clog 2 (maxListCard L) ∧ P.SolvesExact (listDomain L) listFun := by
  classical
  set ω := maxListCard L
  have hω_pos : 0 < ω := hω
  have hω_le : ω ≤ 2 ^ Nat.clog 2 ω := Nat.le_pow_clog (by norm_num) ω
  -- For each `S ∈ L`, fix an injection `lab S : S → Fin ω` and its left inverse `unlab S`.
  have hlab_ex : ∀ S : Finset X,
      ∃ f : X → Fin ω, S ∈ L → Set.InjOn f (S : Set X) := fun S ↦ by
    by_cases hSL : S ∈ L
    · have hcard : S.card ≤ ω := card_le_maxListCard hSL
      let e := S.equivFin
      refine ⟨fun x ↦ if hx : x ∈ S then ⟨(e ⟨x, hx⟩).val, lt_of_lt_of_le (e ⟨x, hx⟩).isLt hcard⟩
        else ⟨0, hω_pos⟩, fun _ x₁ hx₁ x₂ hx₂ hEq ↦ ?_⟩
      have hx₁' : x₁ ∈ S := hx₁
      have hx₂' : x₂ ∈ S := hx₂
      simp only [hx₁', hx₂', ↓reduceDIte, Fin.mk.injEq] at hEq
      have h1 : e ⟨x₁, hx₁'⟩ = e ⟨x₂, hx₂'⟩ := Fin.ext hEq
      exact congrArg Subtype.val (e.injective h1)
    · exact ⟨fun _ ↦ ⟨0, hω_pos⟩, fun h ↦ absurd h hSL⟩
  choose lab hlab using hlab_ex
  let shift (x : X) (S : Finset X) : ℕ := if S ∈ L ∧ x ∈ S then (lab S x).val else 0
  let prob (x : X) (S : Finset X) (a b : Fin ω) : ℝ :=
    if b.val = (a.val + shift x S) % ω then (1 / (ω : ℝ)) else 0
  let hcorr : NonSignalingCorrelation X (Finset X) (Fin ω) (Fin ω) :=
    { prob := prob
      nonneg := fun x S a b ↦ by
        dsimp only [prob]; split_ifs <;> positivity
      sum_one := fun x S ↦ by
        have hinner : ∀ a : Fin ω, ∑ b : Fin ω, prob x S a b = 1 / (ω : ℝ) := fun a ↦ by
          dsimp only [prob]
          let b₀ : Fin ω := ⟨(a.val + shift x S) % ω, Nat.mod_lt _ hω_pos⟩
          rw [Finset.sum_eq_single b₀
            (fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hb) (by simp)]
          simp [b₀]
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hωR : (ω : ℝ) ≠ 0 := by exact_mod_cast hω_pos.ne'
        field_simp [hωR]
      ns_alice := fun x S₁ S₂ a ↦ by
        have hval : ∀ S, ∑ b : Fin ω, prob x S a b = 1 / (ω : ℝ) := fun S ↦ by
          dsimp only [prob]
          let b₀ : Fin ω := ⟨(a.val + shift x S) % ω, Nat.mod_lt _ hω_pos⟩
          rw [Finset.sum_eq_single b₀
            (fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hb) (by simp)]
          simp [b₀]
        rw [hval S₁, hval S₂]
      ns_bob := fun x₁ x₂ S b ↦ by
        have hval : ∀ x, ∑ a : Fin ω, prob x S a b = 1 / (ω : ℝ) := fun x ↦ by
          dsimp only [prob]
          let a₀ : Fin ω := ⟨(b.val + (ω - shift x S % ω)) % ω, Nat.mod_lt _ hω_pos⟩
          have ha₀_eq : (a₀.val + shift x S) % ω = b.val := by
            dsimp only [a₀]
            have hmod : shift x S % ω < ω := Nat.mod_lt _ hω_pos
            have h1 : ((b.val + (ω - shift x S % ω)) % ω + shift x S) % ω =
                (b.val + (ω - shift x S % ω) + shift x S % ω) % ω := by
              conv_lhs => rw [Nat.add_mod, Nat.mod_mod]
              conv_rhs => rw [Nat.add_mod]
              rw [Nat.mod_mod]
            rw [h1, show b.val + (ω - shift x S % ω) + shift x S % ω = b.val + ω by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
          have huniq : ∀ a : Fin ω, b.val = (a.val + shift x S) % ω → a = a₀ := fun a ha ↦ by
            apply Fin.ext
            dsimp only [a₀]
            have hmod : shift x S % ω < ω := Nat.mod_lt _ hω_pos
            have h1 : (b.val + (ω - shift x S % ω)) % ω =
                ((a.val + shift x S) % ω + (ω - shift x S % ω)) % ω := by rw [ha]
            rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have h2 : (a.val + shift x S + (ω - shift x S % ω)) % ω =
                (a.val + (shift x S % ω + (ω - shift x S % ω))) % ω := by
              rw [Nat.add_assoc]
              conv_lhs => rw [Nat.add_mod, Nat.add_mod (shift x S)]
              conv_rhs => rw [Nat.add_mod, Nat.add_mod (shift x S % ω)]
              rw [Nat.mod_mod]
            rw [h2, show shift x S % ω + (ω - shift x S % ω) = ω by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
          rw [Finset.sum_eq_single a₀
            (fun a _ ha ↦ ite_eq_right_iff.mpr fun h ↦ absurd (huniq a h) ha) (by simp)]
          simp [ha₀_eq]
        rw [hval x₁, hval x₂] }
  let proto : OneRoundNSProtocol X (Finset X) X :=
    { A := Fin ω, B := Fin ω, corr := hcorr, bits := Nat.clog 2 ω,
      msg := fun _ a ↦ ⟨a.val, lt_of_lt_of_le a.isLt hω_le⟩,
      out := fun S b m ↦
        let i : ℕ := (b.val + (ω - m.val % ω)) % ω
        if h : ∃ x ∈ S, (lab S x).val = i then h.choose else Classical.arbitrary X }
  refine ⟨proto, rfl, fun x S hmem a b hpos ↦ ?_⟩
  dsimp only [proto, hcorr, prob] at hpos ⊢
  rw [listFun_apply]
  have hb_eq : b.val = (a.val + shift x S) % ω := by
    by_contra hne; simp only [hne, ↓reduceIte] at hpos; exact lt_irrefl 0 hpos
  have hshift : shift x S = (lab S x).val := by simp [shift, hmem.1, hmem.2]
  have hi_eq : (b.val + (ω - a.val % ω)) % ω = (lab S x).val := by
    rw [hb_eq, hshift, Nat.mod_eq_of_lt a.isLt]
    have ha_lt : a.val < ω := a.isLt
    have hlab_lt : (lab S x).val < ω := (lab S x).isLt
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show a.val + (lab S x).val + (ω - a.val) = (lab S x).val + ω by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hlab_lt]
  have hex : ∃ x' ∈ S, (lab S x').val = (b.val + (ω - a.val % ω)) % ω :=
    ⟨x, hmem.2, hi_eq.symm⟩
  simp only [hex, ↓reduceDIte]
  exact hlab S hmem.1 hex.choose_spec.1 hmem.2 (Fin.ext (hex.choose_spec.2.trans hi_eq))

/-- **Section 4.4 Lemma (Optimality)**: every one-round non-signaling protocol solving `L-list`
must communicate at least `⌈log₂ ω(L)⌉` bits. -/
theorem oneRoundNSProtocol_list_bits_ge {X : Type*}
    (L : Finset (Finset X)) (hL : L.Nonempty) (hω : 1 ≤ maxListCard L)
    (P : OneRoundNSProtocol X (Finset X) X) (hsol : P.SolvesExact (listDomain L) listFun) :
    Nat.clog 2 (maxListCard L) ≤ P.bits := by
  classical
  obtain ⟨S, hSL, hScard⟩ := exists_mem_card_eq_maxListCard hL
  obtain ⟨x₀, hx₀S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  -- Pick `b₀ : P.B` with positive Bob marginal `∑ a, P.corr.prob x₀ S a b₀ > 0`.
  have hex_b₀ : ∃ b₀ : P.B, 0 < ∑ a : P.A, P.corr.prob x₀ S a b₀ := by
    by_contra hno
    push Not at hno
    have hsum_le : ∑ b : P.B, ∑ a : P.A, P.corr.prob x₀ S a b ≤ 0 :=
      Finset.sum_nonpos fun b _ ↦ hno b
    rw [Finset.sum_comm, P.corr.sum_one] at hsum_le
    linarith
  obtain ⟨b₀, hb₀⟩ := hex_b₀
  -- By non-signaling (`ns_bob`), for EVERY `x ∈ S`, `∑ a, P.corr.prob x S a b₀ > 0`!
  have hex_a : ∀ x ∈ S, ∃ a : P.A, 0 < P.corr.prob x S a b₀ := by
    intro x _
    have hpos : 0 < ∑ a : P.A, P.corr.prob x S a b₀ := by
      rw [P.corr.ns_bob x x₀ S b₀]; exact hb₀
    by_contra hno
    push Not at hno
    have hle : ∑ a : P.A, P.corr.prob x S a b₀ ≤ 0 := Finset.sum_nonpos fun a _ ↦ hno a
    linarith
  let pickMsg (x : X) : Fin (2 ^ P.bits) :=
    if hx : x ∈ S then P.msg x (hex_a x hx).choose else ⟨0, Nat.two_pow_pos P.bits⟩
  have hinj : Set.InjOn pickMsg (S : Set X) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hx₁' : x₁ ∈ S := hx₁
    have hx₂' : x₂ ∈ S := hx₂
    simp only [pickMsg, hx₁', hx₂', ↓reduceDIte] at hEq
    have h1 := hsol x₁ S ⟨hSL, hx₁'⟩ (hex_a x₁ hx₁').choose b₀ (hex_a x₁ hx₁').choose_spec
    have h2 := hsol x₂ S ⟨hSL, hx₂'⟩ (hex_a x₂ hx₂').choose b₀ (hex_a x₂ hx₂').choose_spec
    rw [listFun_apply] at h1 h2
    rw [hEq] at h1
    exact h1.symm.trans h2
  have hle : S.card ≤ 2 ^ P.bits := by
    simpa [Fintype.card_fin] using Finset.card_le_card_of_injOn pickMsg
      (fun _ _ ↦ Finset.mem_univ _) hinj
  rw [hScard] at hle
  exact Nat.clog_le_iff_le_pow (by norm_num) |>.mpr hle

/-- **Section 4.4 Lemma (Combined Characterization)**: for every nonempty list family `L` on a
finite nonempty set `X` with `ω(L) ≥ 1`, `⌈log₂ ω(L)⌉` bits are both sufficient and necessary for
one-round non-signaling exact protocols solving `L-list`. -/
theorem oneRoundNSCC_list {X : Type*} [Nonempty X]
    (L : Finset (Finset X)) (hL : L.Nonempty) (hω : 1 ≤ maxListCard L) :
    (∃ P : OneRoundNSProtocol X (Finset X) X,
        P.bits = Nat.clog 2 (maxListCard L) ∧ P.SolvesExact (listDomain L) listFun) ∧
    (∀ P : OneRoundNSProtocol X (Finset X) X,
        P.SolvesExact (listDomain L) listFun → Nat.clog 2 (maxListCard L) ≤ P.bits) :=
  ⟨exists_oneRoundNSProtocol_list L hω, oneRoundNSProtocol_list_bits_ge L hL hω⟩

end NonSignaling

end Papers.arxiv_1812_09290

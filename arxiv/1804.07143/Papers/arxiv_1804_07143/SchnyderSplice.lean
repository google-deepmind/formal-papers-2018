module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Ivo Hedtke, Tilo Wiedera,
   "Exact Algorithms for the Maximum Planar Subgraph Problem: New Models and Experiments",
   arXiv:1804.07143, https://arxiv.org/abs/1804.07143. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_1804_07143.SchnyderTheory

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Section 4 (Outer-Cycle Splicing): Splicing Lemmas for Schnyder's Theorem

Order-theoretic splicing and vertex-insertion lemmas (`IsOuterSchnyder`,
`isOuterSchnyder_card_three`, `isOuterSchnyder_of_chordSplit`, `isOuterSchnyder_of_deleteVertex`)
supporting the near-triangulation induction proof of Schnyder's Theorem (Theorem 4.1 of
Schnyder 1989, `arXiv:1804.07143`, Section 4).
-/

public section

open SimpleGraph

namespace Papers.arxiv_1804_07143

section SchnyderSplice

private lemma isStrictTotalOrder_comap {β γ : Type*} {r : γ → γ → Prop}
    [IsStrictTotalOrder γ r] {f : β → γ} (hf : Function.Injective f) :
    IsStrictTotalOrder β (fun x y ↦ r (f x) (f y)) :=
  { trichotomous := fun a b h1 h2 ↦ by
      rcases trichotomous (r := r) (f a) (f b) with h | h | h
      · exact (h1 h).elim
      · exact hf h
      · exact (h2 h).elim
    irrefl := fun a h ↦ irrefl_of r (f a) h
    trans := fun _ _ _ h1 h2 ↦ trans_of r h1 h2 }

/-- Induction predicate for a `2`-connected near-triangulation with outer-path enumeration
`u 0, …, u (m - 1)` (where `u (m - 1) → u 0` is the base outer dart `d_out`). -/
def IsOuterSchnyder {V : Type*} (G : SimpleGraph V) {m : ℕ} (hm : 3 ≤ m)
    (u : Fin m → V) (R : Fin 3 → V → V → Prop) : Prop :=
  IsSchnyderOrders G R ∧
  (∀ z : V, z ≠ u ⟨0, by omega⟩ → R 0 z (u ⟨0, by omega⟩) ∧ R 1 (u ⟨0, by omega⟩) z) ∧
  (∀ z : V, z ≠ u ⟨m - 1, by omega⟩ → R 0 (u ⟨m - 1, by omega⟩) z ∧ R 1 z (u ⟨m - 1, by omega⟩)) ∧
  (∀ j k : Fin m, j < k → R 0 (u k) (u j) ∧ R 1 (u j) (u k)) ∧
  (∀ j : Fin m, ∀ z : V, z ≠ u j → R 0 (u j) z ∨ R 1 (u j) z) ∧
  (∀ (j : ℕ) (hj : j + 1 < m) (z : V),
    z ≠ u ⟨j, by omega⟩ → z ≠ u ⟨j + 1, hj⟩ →
    R 0 (u ⟨j, by omega⟩) z ∨ R 1 (u ⟨j + 1, hj⟩) z)

/-- Splicing an inner order `r₂` on `V₁ᶜ` immediately after an anchor `a : V₁` in `r₁`. -/
private def spliceAfter {V : Type*} (V₁ : Set V) [DecidablePred (· ∈ V₁)]
    (a : V₁) (r₁ : V₁ → V₁ → Prop) (r₂ : {x : V // x ∉ V₁} → {x : V // x ∉ V₁} → Prop)
    (x y : V) : Prop :=
  if hx : x ∈ V₁ then
    if hy : y ∈ V₁ then r₁ ⟨x, hx⟩ ⟨y, hy⟩
    else x = a.1 ∨ r₁ ⟨x, hx⟩ a
  else
    if hy : y ∈ V₁ then r₁ a ⟨y, hy⟩
    else r₂ ⟨x, hx⟩ ⟨y, hy⟩

private lemma isStrictTotalOrder_spliceAfter {V : Type*} (V₁ : Set V) [DecidablePred (· ∈ V₁)]
    (a : V₁) {r₁ : V₁ → V₁ → Prop} {r₂ : {x : V // x ∉ V₁} → {x : V // x ∉ V₁} → Prop}
    [IsStrictTotalOrder V₁ r₁] [IsStrictTotalOrder {x : V // x ∉ V₁} r₂] :
    IsStrictTotalOrder V (spliceAfter V₁ a r₁ r₂) :=
  { trichotomous := fun x y h1 h2 ↦ by
      unfold spliceAfter at h1 h2
      by_cases hx : x ∈ V₁ <;> by_cases hy : y ∈ V₁
      · simp only [hx, hy, ↓reduceDIte] at h1 h2
        rcases trichotomous (r := r₁) ⟨x, hx⟩ ⟨y, hy⟩ with h | h | h
        · exact (h1 h).elim
        · exact congrArg Subtype.val h
        · exact (h2 h).elim
      · simp only [hx, hy, ↓reduceDIte] at h1 h2
        rcases trichotomous (r := r₁) ⟨x, hx⟩ a with h | h | h
        · exact (h1 (Or.inr h)).elim
        · exact (h1 (Or.inl (congrArg Subtype.val h))).elim
        · exact (h2 h).elim
      · simp only [hx, hy, ↓reduceDIte] at h1 h2
        rcases trichotomous (r := r₁) a ⟨y, hy⟩ with h | h | h
        · exact (h1 h).elim
        · exact (h2 (Or.inl (congrArg Subtype.val h).symm)).elim
        · exact (h2 (Or.inr h)).elim
      · simp only [hx, hy, ↓reduceDIte] at h1 h2
        rcases trichotomous (r := r₂) ⟨x, hx⟩ ⟨y, hy⟩ with h | h | h
        · exact (h1 h).elim
        · exact congrArg Subtype.val h
        · exact (h2 h).elim
    irrefl := fun x h ↦ by
      unfold spliceAfter at h
      by_cases hx : x ∈ V₁
      · simp only [hx, ↓reduceDIte] at h; exact irrefl_of r₁ ⟨x, hx⟩ h
      · simp only [hx, ↓reduceDIte] at h; exact irrefl_of r₂ ⟨x, hx⟩ h
    trans := fun x y z hxy hyz ↦ by
      unfold spliceAfter at hxy hyz ⊢
      by_cases hx : x ∈ V₁ <;> by_cases hy : y ∈ V₁ <;> by_cases hz : z ∈ V₁
      all_goals simp only [hx, hy, hz, ↓reduceDIte] at hxy hyz ⊢
      · exact trans_of r₁ hxy hyz
      · rcases hyz with rfl | hya
        · exact Or.inr hxy
        · exact Or.inr (trans_of r₁ hxy hya)
      · rcases hxy with hxa | hxa
        · have : (⟨x, hx⟩ : V₁) = a := Subtype.ext hxa
          rwa [this]
        · exact trans_of r₁ hxa hyz
      · exact hxy
      · exact trans_of r₁ hxy hyz
      · exfalso
        rcases hyz with rfl | hya
        · exact irrefl_of r₁ a hxy
        · exact irrefl_of r₁ a (trans_of r₁ hxy hya)
      · exact hyz
      · exact trans_of r₂ hxy hyz }

/-- Splicing an inner order `r₂` on `V₁ᶜ` strictly above all of `V₁`. -/
private def spliceTop {V : Type*} (V₁ : Set V) [DecidablePred (· ∈ V₁)]
    (r₁ : V₁ → V₁ → Prop) (r₂ : {x : V // x ∉ V₁} → {x : V // x ∉ V₁} → Prop)
    (x y : V) : Prop :=
  if hx : x ∈ V₁ then
    if hy : y ∈ V₁ then r₁ ⟨x, hx⟩ ⟨y, hy⟩ else True
  else
    if hy : y ∈ V₁ then False else r₂ ⟨x, hx⟩ ⟨y, hy⟩

private lemma isStrictTotalOrder_spliceTop {V : Type*} (V₁ : Set V) [DecidablePred (· ∈ V₁)]
    {r₁ : V₁ → V₁ → Prop} {r₂ : {x : V // x ∉ V₁} → {x : V // x ∉ V₁} → Prop}
    [IsStrictTotalOrder V₁ r₁] [IsStrictTotalOrder {x : V // x ∉ V₁} r₂] :
    IsStrictTotalOrder V (spliceTop V₁ r₁ r₂) :=
  { trichotomous := fun x y h1 h2 ↦ by
      unfold spliceTop at h1 h2
      by_cases hx : x ∈ V₁ <;> by_cases hy : y ∈ V₁
      · simp only [hx, hy, ↓reduceDIte] at h1 h2
        rcases trichotomous (r := r₁) ⟨x, hx⟩ ⟨y, hy⟩ with h | h | h
        · exact (h1 h).elim
        · exact congrArg Subtype.val h
        · exact (h2 h).elim
      · simp only [hx, hy, ↓reduceDIte] at h1; exact (h1 trivial).elim
      · simp only [hx, hy, ↓reduceDIte] at h2; exact (h2 trivial).elim
      · simp only [hx, hy, ↓reduceDIte] at h1 h2
        rcases trichotomous (r := r₂) ⟨x, hx⟩ ⟨y, hy⟩ with h | h | h
        · exact (h1 h).elim
        · exact congrArg Subtype.val h
        · exact (h2 h).elim
    irrefl := fun x h ↦ by
      unfold spliceTop at h
      by_cases hx : x ∈ V₁
      · simp only [hx, ↓reduceDIte] at h; exact irrefl_of r₁ ⟨x, hx⟩ h
      · simp only [hx, ↓reduceDIte] at h; exact irrefl_of r₂ ⟨x, hx⟩ h
    trans := fun x y z hxy hyz ↦ by
      unfold spliceTop at hxy hyz ⊢
      by_cases hx : x ∈ V₁ <;> by_cases hy : y ∈ V₁ <;> by_cases hz : z ∈ V₁ <;>
        simp only [hx, hy, hz, ↓reduceDIte] at hxy hyz ⊢
      · exact trans_of r₁ hxy hyz
      · exact trans_of r₂ hxy hyz }

/-- Base case: `IsOuterSchnyder` on any `3`-vertex graph with outer-cycle bijection
`u : Fin 3 → V`. -/
theorem isOuterSchnyder_card_three {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcard : Nat.card V = 3) (u : Fin 3 → V) (hu_inj : Function.Injective u) :
    ∃ R : Fin 3 → V → V → Prop, IsOuterSchnyder G le_rfl u R := by
  cases nonempty_fintype V
  have hcardF : Fintype.card V = 3 := by rwa [← Nat.card_eq_fintype_card]
  have hu_bij : Function.Bijective u :=
    (Fintype.bijective_iff_injective_and_card u).mpr ⟨hu_inj, by rw [Fintype.card_fin, hcardF]⟩
  let e : V ≃ Fin 3 := (Equiv.ofBijective u hu_bij).symm
  have heu : ∀ k : Fin 3, e (u k) = k := fun k ↦ (Equiv.ofBijective u hu_bij).symm_apply_apply k
  let idx : Fin 3 → Fin 3 → Fin 3
    | 0, k => match k with | 0 => 2 | 1 => 1 | 2 => 0
    | 1, k => k
    | 2, k => match k with | 0 => 0 | 1 => 2 | 2 => 1
  have hidx_inj : ∀ i : Fin 3, Function.Injective (idx i) := fun i a b h ↦ by
    fin_cases i <;> fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
  let R : Fin 3 → V → V → Prop := fun i x y ↦ idx i (e x) < idx i (e y)
  refine ⟨R, isSchnyderOrders_iff.mpr
      ⟨fun i ↦ isStrictTotalOrder_comap ((hidx_inj i).comp e.injective), ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hall
    have h0 := hall 0; have h1 := hall 1
    dsimp only [R] at h0 h1
    generalize e x = a at h0 h1; generalize e y = b at h0 h1
    fin_cases a <;> fin_cases b <;> simp [idx] at h0 h1
  · intro x y hxy z hzx hzy
    have hx : e x ≠ e y := e.injective.ne hxy.ne
    have h1 : e z ≠ e x := e.injective.ne hzx
    have h2 : e z ≠ e y := e.injective.ne hzy
    dsimp only [R]
    generalize e x = a at hx h1 ⊢; generalize e y = b at hx h2 ⊢; generalize e z = c at h1 h2 ⊢
    fin_cases a <;> fin_cases b <;> fin_cases c
    all_goals first
      | exact (hx rfl).elim | exact (h1 rfl).elim | exact (h2 rfl).elim
      | exact ⟨0, by decide, by decide⟩
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨2, by decide, by decide⟩
  · intro z hz
    have hne : e z ≠ 0 := by rw [← heu 0]; exact e.injective.ne hz
    dsimp only [R]; rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, heu 0]
    generalize e z = a at hne ⊢
    fin_cases a <;> first | exact (hne rfl).elim | exact ⟨by decide, by decide⟩
  · intro z hz
    have hne : e z ≠ 2 := by rw [← heu 2]; exact e.injective.ne hz
    dsimp only [R]; rw [show (⟨3 - 1, by omega⟩ : Fin 3) = 2 from rfl, heu 2]
    generalize e z = a at hne ⊢
    fin_cases a <;> first | exact (hne rfl).elim | exact ⟨by decide, by decide⟩
  · intro j k hjk
    dsimp only [R]; rw [heu j, heu k]
    fin_cases j <;> fin_cases k <;>
      first | exact absurd hjk (by decide) | exact ⟨by decide, by decide⟩
  · intro j z hz
    have hne : e z ≠ j := by rw [← heu j]; exact e.injective.ne hz
    dsimp only [R]; rw [heu j]
    generalize e z = a at hne ⊢
    fin_cases j <;> fin_cases a <;>
      first | exact (hne rfl).elim | exact Or.inl (by decide) | exact Or.inr (by decide)
  · intro j hj z hz1 hz2
    have hne1 : e z ≠ ⟨j, by omega⟩ := by rw [← heu ⟨j, by omega⟩]; exact e.injective.ne hz1
    have hne2 : e z ≠ ⟨j + 1, hj⟩ := by rw [← heu ⟨j + 1, hj⟩]; exact e.injective.ne hz2
    dsimp only [R]; rw [heu ⟨j, by omega⟩, heu ⟨j + 1, hj⟩]
    generalize e z = a at hne1 hne2 ⊢
    have hj_cases : j = 0 ∨ j = 1 := by omega
    rcases hj_cases with rfl | rfl <;> fin_cases a <;> simp [idx] at hne1 hne2 ⊢

/-- Pure order-theoretic combination for Case 1 (chord split along `(u a, u b)`). -/
theorem isOuterSchnyder_of_chordSplit {V : Type*} {G : SimpleGraph V}
    {m m₁ m₂ : ℕ} (hm : 3 ≤ m) (hm₁ : 3 ≤ m₁) (hm₂ : 3 ≤ m₂)
    (u : Fin m → V) (hu_inj : Function.Injective u)
    (a b : ℕ) (hab : a + 2 ≤ b) (hbm : b < m) (hm₁_eq : m₁ = m - (b - a) + 1)
    (hm₂_eq : m₂ = b - a + 1)
    (V₁ V₂ : Set V) (hcov : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {u ⟨a, by omega⟩, u ⟨b, hbm⟩})
    (hadj_sub : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂))
    (u₁ : Fin m₁ → V₁) (u₂ : Fin m₂ → V₂)
    (hu₁_le : ∀ t : Fin m₁, t.1 ≤ a → (u₁ t).1 = u ⟨t.1, by omega⟩)
    (hu₁_gt : ∀ t : Fin m₁, a < t.1 → (u₁ t).1 = u ⟨t.1 + (b - a) - 1, by omega⟩)
    (hu₂_eq : ∀ t : Fin m₂, (u₂ t).1 = u ⟨a + t.1, by omega⟩)
    {R₁ : Fin 3 → V₁ → V₁ → Prop} {R₂ : Fin 3 → V₂ → V₂ → Prop}
    (hOS₁ : IsOuterSchnyder (G.induce V₁) hm₁ u₁ R₁)
    (hOS₂ : IsOuterSchnyder (G.induce V₂) hm₂ u₂ R₂) :
    ∃ R : Fin 3 → V → V → Prop, IsOuterSchnyder G hm u R := by
  classical
  have ha₁ : u ⟨a, by omega⟩ ∈ V₁ := by
    have h := hu₁_le ⟨a, by omega⟩ le_rfl; rw [← h]; exact (u₁ ⟨a, by omega⟩).2
  have hb₁ : u ⟨b, hbm⟩ ∈ V₁ := by
    have h := hu₁_gt ⟨a + 1, by omega⟩ (by dsimp; omega)
    have hidx : (⟨a + 1 + (b - a) - 1, by omega⟩ : Fin m) = ⟨b, hbm⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at h; rw [← h]; exact (u₁ ⟨a + 1, by omega⟩).2
  have hua₁ : u₁ ⟨a, by omega⟩ = ⟨u ⟨a, by omega⟩, ha₁⟩ := Subtype.ext (hu₁_le ⟨a, by omega⟩ le_rfl)
  have hub₁ : u₁ ⟨a + 1, by omega⟩ = ⟨u ⟨b, hbm⟩, hb₁⟩ := Subtype.ext (by
    have h := hu₁_gt ⟨a + 1, by omega⟩ (by dsimp; omega)
    have hidx : (⟨a + 1 + (b - a) - 1, by omega⟩ : Fin m) = ⟨b, hbm⟩ := Fin.ext (by dsimp; omega)
    rwa [hidx] at h)
  have hu₂_0 : (u₂ ⟨0, by omega⟩).1 = u ⟨a, by omega⟩ := by
    simpa using hu₂_eq ⟨0, by omega⟩
  have hu₂_end : (u₂ ⟨m₂ - 1, by omega⟩).1 = u ⟨b, hbm⟩ := by
    have h := hu₂_eq ⟨m₂ - 1, by omega⟩
    have hidx : (⟨a + (m₂ - 1), by omega⟩ : Fin m) = ⟨b, hbm⟩ := Fin.ext (by dsimp; omega)
    rwa [hidx] at h
  have hnotV1_memV2 : ∀ {x : V}, x ∉ V₁ → x ∈ V₂ := fun {x} hx ↦ by
    have hmem : x ∈ V₁ ∪ V₂ := hcov.symm ▸ Set.mem_univ x
    exact hmem.resolve_left hx
  have hnotV1_ne_a : ∀ {x : V}, x ∉ V₁ → x ≠ u ⟨a, by omega⟩ := fun hx h ↦ hx (h ▸ ha₁)
  have hnotV1_ne_b : ∀ {x : V}, x ∉ V₁ → x ≠ u ⟨b, hbm⟩ := fun hx h ↦ hx (h ▸ hb₁)
  have hV2_only_ab : ∀ {x : V}, x ∈ V₁ → x ∈ V₂ → x = u ⟨a, by omega⟩ ∨ x = u ⟨b, hbm⟩ :=
    fun {x} hx1 hx2 ↦ by
      have h : x ∈ V₁ ∩ V₂ := ⟨hx1, hx2⟩
      rw [hinter] at h
      exact h
  have := hOS₁.1.isStrictTotalOrder 0; have := hOS₁.1.isStrictTotalOrder 1; have :=
    hOS₁.1.isStrictTotalOrder 2
  have := hOS₂.1.isStrictTotalOrder 0; have := hOS₂.1.isStrictTotalOrder 1; have :=
    hOS₂.1.isStrictTotalOrder 2
  let lift₂ : {x : V // x ∉ V₁} → V₂ := fun x ↦ ⟨x.1, hnotV1_memV2 x.2⟩
  have hlift₂_inj : Function.Injective lift₂ :=
    fun x y h ↦ Subtype.ext (congrArg (Subtype.val : V₂ → V) h)
  let r₂' (i : Fin 3) : {x : V // x ∉ V₁} → {x : V // x ∉ V₁} → Prop :=
    fun x y ↦ R₂ i (lift₂ x) (lift₂ y)
  have hr₂'_sto (i : Fin 3) : IsStrictTotalOrder {x : V // x ∉ V₁} (r₂' i) := by
    have := hOS₂.1.isStrictTotalOrder i
    exact isStrictTotalOrder_comap hlift₂_inj
  let R : Fin 3 → V → V → Prop := fun i ↦
    match i with
    | 0 => spliceAfter V₁ ⟨u ⟨b, hbm⟩, hb₁⟩ (R₁ 0) (r₂' 0)
    | 1 => spliceAfter V₁ ⟨u ⟨a, by omega⟩, ha₁⟩ (R₁ 1) (r₂' 1)
    | 2 => spliceTop V₁ (R₁ 2) (r₂' 2)
  have hab_ord : R₁ 0 ⟨u ⟨b, hbm⟩, hb₁⟩ ⟨u ⟨a, by omega⟩, ha₁⟩ ∧
      R₁ 1 ⟨u ⟨a, by omega⟩, ha₁⟩ ⟨u ⟨b, hbm⟩, hb₁⟩ := by
    have h := hOS₁.2.2.2.1 ⟨a, by omega⟩ ⟨a + 1, by omega⟩ (by simp)
    rwa [hua₁, hub₁] at h
  have hI3_ab : ∀ z : V₁, z.1 ≠ u ⟨a, by omega⟩ → z.1 ≠ u ⟨b, hbm⟩ →
      R₁ 0 ⟨u ⟨a, by omega⟩, ha₁⟩ z ∨ R₁ 1 ⟨u ⟨b, hbm⟩, hb₁⟩ z := by
    intro z hza hzb
    have h := hOS₁.2.2.2.2.2 a (by omega) z
      (by rw [hua₁]; exact fun heq ↦ hza (congrArg Subtype.val heq))
      (by rw [hub₁]; exact fun heq ↦ hzb (congrArg Subtype.val heq))
    rwa [hua₁, hub₁] at h
  -- Key property: `R 0` and `R 1` agree with `R₂ 0` and `R₂ 1` on ALL of `V₂`.
  have hR0_V2 : ∀ (x y : V₂), R 0 x.1 y.1 ↔ R₂ 0 x y := by
    intro x y
    dsimp only [R, spliceAfter]
    by_cases hx : x.1 ∈ V₁ <;> by_cases hy : y.1 ∈ V₁
    · simp only [hx, hy, ↓reduceDIte]
      rcases hV2_only_ab hx x.2 with hxa | hxb <;> rcases hV2_only_ab hy y.2 with hya | hyb
      · have hxy : x = y := Subtype.ext (hxa.trans hya.symm)
        subst hxy
        exact ⟨fun h ↦ (irrefl_of (R₁ 0) _ h).elim, fun h ↦ (irrefl_of (R₂ 0) _ h).elim⟩
      · have hx0 : x = u₂ ⟨0, by omega⟩ := Subtype.ext (hxa.trans hu₂_0.symm)
        have hy0 : y = u₂ ⟨m₂ - 1, by omega⟩ := Subtype.ext (hyb.trans hu₂_end.symm)
        have h1 : ¬ R₁ 0 ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
          have hx' : (⟨x.1, hx⟩ : V₁) = ⟨u ⟨a, by omega⟩, ha₁⟩ := Subtype.ext hxa
          have hy' : (⟨y.1, hy⟩ : V₁) = ⟨u ⟨b, hbm⟩, hb₁⟩ := Subtype.ext hyb
          rw [hx', hy']
          exact fun h ↦ irrefl_of (R₁ 0) _ (trans_of (R₁ 0) h hab_ord.1)
        have h2 : ¬ R₂ 0 x y := by
          rw [hx0, hy0]
          have hord := (hOS₂.2.2.2.1 ⟨0, by omega⟩ ⟨m₂ - 1, by omega⟩ (by simp; omega)).1
          exact fun h ↦ irrefl_of (R₂ 0) _ (trans_of (R₂ 0) h hord)
        exact iff_of_false h1 h2
      · have hx0 : x = u₂ ⟨m₂ - 1, by omega⟩ := Subtype.ext (hxb.trans hu₂_end.symm)
        have hy0 : y = u₂ ⟨0, by omega⟩ := Subtype.ext (hya.trans hu₂_0.symm)
        have h1 : R₁ 0 ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
          have hx' : (⟨x.1, hx⟩ : V₁) = ⟨u ⟨b, hbm⟩, hb₁⟩ := Subtype.ext hxb
          have hy' : (⟨y.1, hy⟩ : V₁) = ⟨u ⟨a, by omega⟩, ha₁⟩ := Subtype.ext hya
          rw [hx', hy']; exact hab_ord.1
        have h2 : R₂ 0 x y := by
          rw [hx0, hy0]
          exact (hOS₂.2.2.2.1 ⟨0, by omega⟩ ⟨m₂ - 1, by omega⟩ (by simp; omega)).1
        exact iff_of_true h1 h2
      · have hxy : x = y := Subtype.ext (hxb.trans hyb.symm)
        subst hxy
        exact ⟨fun h ↦ (irrefl_of (R₁ 0) _ h).elim, fun h ↦ (irrefl_of (R₂ 0) _ h).elim⟩
    · simp only [hx, hy, ↓reduceDIte]
      have hy_ne_a : y ≠ u₂ ⟨0, by omega⟩ :=
        fun h ↦ hy (by rw [congrArg Subtype.val h, hu₂_0]; exact ha₁)
      have hy_ne_b : y ≠ u₂ ⟨m₂ - 1, by omega⟩ :=
        fun h ↦ hy (by rw [congrArg Subtype.val h, hu₂_end]; exact hb₁)
      rcases hV2_only_ab hx x.2 with hxa | hxb
      · have hx0 : x = u₂ ⟨0, by omega⟩ := Subtype.ext (hxa.trans hu₂_0.symm)
        have h1 : ¬ (x.1 = u ⟨b, hbm⟩ ∨ R₁ 0 ⟨x.1, hx⟩ ⟨u ⟨b, hbm⟩, hb₁⟩) := by
          rintro (h | h)
          · have := congrArg Fin.val (hu_inj (hxa.symm.trans h)); dsimp at this; omega
          · have hx' : (⟨x.1, hx⟩ : V₁) = ⟨u ⟨a, by omega⟩, ha₁⟩ := Subtype.ext hxa
            rw [hx'] at h; exact irrefl_of (R₁ 0) _ (trans_of (R₁ 0) h hab_ord.1)
        have h2 : ¬ R₂ 0 x y := by
          rw [hx0]
          have hmax := (hOS₂.2.1 y hy_ne_a).1
          exact fun h ↦ irrefl_of (R₂ 0) _ (trans_of (R₂ 0) h hmax)
        exact iff_of_false h1 h2
      · have hx0 : x = u₂ ⟨m₂ - 1, by omega⟩ := Subtype.ext (hxb.trans hu₂_end.symm)
        have h2 : R₂ 0 x y := by rw [hx0]; exact (hOS₂.2.2.1 y hy_ne_b).1
        exact iff_of_true (Or.inl hxb) h2
    · simp only [hx, hy, ↓reduceDIte]
      have hx_ne_a : x ≠ u₂ ⟨0, by omega⟩ :=
        fun h ↦ hx (by rw [congrArg Subtype.val h, hu₂_0]; exact ha₁)
      have hx_ne_b : x ≠ u₂ ⟨m₂ - 1, by omega⟩ :=
        fun h ↦ hx (by rw [congrArg Subtype.val h, hu₂_end]; exact hb₁)
      rcases hV2_only_ab hy y.2 with hya | hyb
      · have hy0 : y = u₂ ⟨0, by omega⟩ := Subtype.ext (hya.trans hu₂_0.symm)
        have h1 : R₁ 0 ⟨u ⟨b, hbm⟩, hb₁⟩ ⟨y.1, hy⟩ := by
          have hy' : (⟨y.1, hy⟩ : V₁) = ⟨u ⟨a, by omega⟩, ha₁⟩ := Subtype.ext hya
          rw [hy']; exact hab_ord.1
        have h2 : R₂ 0 x y := by rw [hy0]; exact (hOS₂.2.1 x hx_ne_a).1
        exact iff_of_true h1 h2
      · have hy0 : y = u₂ ⟨m₂ - 1, by omega⟩ := Subtype.ext (hyb.trans hu₂_end.symm)
        have h1 : ¬ R₁ 0 ⟨u ⟨b, hbm⟩, hb₁⟩ ⟨y.1, hy⟩ := by
          have hy' : (⟨y.1, hy⟩ : V₁) = ⟨u ⟨b, hbm⟩, hb₁⟩ := Subtype.ext hyb
          rw [hy']; exact irrefl_of (R₁ 0) _
        have h2 : ¬ R₂ 0 x y := by
          rw [hy0]
          have hmin := (hOS₂.2.2.1 x hx_ne_b).1
          exact fun h ↦ irrefl_of (R₂ 0) _ (trans_of (R₂ 0) h hmin)
        exact iff_of_false h1 h2
    · simp only [hx, hy, ↓reduceDIte]; rfl
  have hR1_V2 : ∀ (x y : V₂), R 1 x.1 y.1 ↔ R₂ 1 x y := by
    intro x y
    dsimp only [R, spliceAfter]
    by_cases hx : x.1 ∈ V₁ <;> by_cases hy : y.1 ∈ V₁
    · simp only [hx, hy, ↓reduceDIte]
      rcases hV2_only_ab hx x.2 with hxa | hxb <;> rcases hV2_only_ab hy y.2 with hya | hyb
      · have hxy : x = y := Subtype.ext (hxa.trans hya.symm)
        subst hxy
        exact ⟨fun h ↦ (irrefl_of (R₁ 1) _ h).elim, fun h ↦ (irrefl_of (R₂ 1) _ h).elim⟩
      · have hx0 : x = u₂ ⟨0, by omega⟩ := Subtype.ext (hxa.trans hu₂_0.symm)
        have hy0 : y = u₂ ⟨m₂ - 1, by omega⟩ := Subtype.ext (hyb.trans hu₂_end.symm)
        have h1 : R₁ 1 ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
          have hx' : (⟨x.1, hx⟩ : V₁) = ⟨u ⟨a, by omega⟩, ha₁⟩ := Subtype.ext hxa
          have hy' : (⟨y.1, hy⟩ : V₁) = ⟨u ⟨b, hbm⟩, hb₁⟩ := Subtype.ext hyb
          rw [hx', hy']; exact hab_ord.2
        have h2 : R₂ 1 x y := by
          rw [hx0, hy0]
          exact (hOS₂.2.2.2.1 ⟨0, by omega⟩ ⟨m₂ - 1, by omega⟩ (by simp; omega)).2
        exact iff_of_true h1 h2
      · have hx0 : x = u₂ ⟨m₂ - 1, by omega⟩ := Subtype.ext (hxb.trans hu₂_end.symm)
        have hy0 : y = u₂ ⟨0, by omega⟩ := Subtype.ext (hya.trans hu₂_0.symm)
        have h1 : ¬ R₁ 1 ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
          have hx' : (⟨x.1, hx⟩ : V₁) = ⟨u ⟨b, hbm⟩, hb₁⟩ := Subtype.ext hxb
          have hy' : (⟨y.1, hy⟩ : V₁) = ⟨u ⟨a, by omega⟩, ha₁⟩ := Subtype.ext hya
          rw [hx', hy']; exact fun h ↦ irrefl_of (R₁ 1) _ (trans_of (R₁ 1) h hab_ord.2)
        have h2 : ¬ R₂ 1 x y := by
          rw [hx0, hy0]
          have hord := (hOS₂.2.2.2.1 ⟨0, by omega⟩ ⟨m₂ - 1, by omega⟩ (by simp; omega)).2
          exact fun h ↦ irrefl_of (R₂ 1) _ (trans_of (R₂ 1) h hord)
        exact iff_of_false h1 h2
      · have hxy : x = y := Subtype.ext (hxb.trans hyb.symm)
        subst hxy
        exact ⟨fun h ↦ (irrefl_of (R₁ 1) _ h).elim, fun h ↦ (irrefl_of (R₂ 1) _ h).elim⟩
    · simp only [hx, hy, ↓reduceDIte]
      have hy_ne_a : y ≠ u₂ ⟨0, by omega⟩ :=
        fun h ↦ hy (by rw [congrArg Subtype.val h, hu₂_0]; exact ha₁)
      have hy_ne_b : y ≠ u₂ ⟨m₂ - 1, by omega⟩ :=
        fun h ↦ hy (by rw [congrArg Subtype.val h, hu₂_end]; exact hb₁)
      rcases hV2_only_ab hx x.2 with hxa | hxb
      · have hx0 : x = u₂ ⟨0, by omega⟩ := Subtype.ext (hxa.trans hu₂_0.symm)
        have h2 : R₂ 1 x y := by rw [hx0]; exact (hOS₂.2.1 y hy_ne_a).2
        exact iff_of_true (Or.inl hxa) h2
      · have hx0 : x = u₂ ⟨m₂ - 1, by omega⟩ := Subtype.ext (hxb.trans hu₂_end.symm)
        have h1 : ¬ (x.1 = u ⟨a, by omega⟩ ∨ R₁ 1 ⟨x.1, hx⟩ ⟨u ⟨a, by omega⟩, ha₁⟩) := by
          rintro (h | h)
          · have := congrArg Fin.val (hu_inj (hxb.symm.trans h)); dsimp at this; omega
          · have hx' : (⟨x.1, hx⟩ : V₁) = ⟨u ⟨b, hbm⟩, hb₁⟩ := Subtype.ext hxb
            rw [hx'] at h; exact irrefl_of (R₁ 1) _ (trans_of (R₁ 1) h hab_ord.2)
        have h2 : ¬ R₂ 1 x y := by
          rw [hx0]
          have hmax := (hOS₂.2.2.1 y hy_ne_b).2
          exact fun h ↦ irrefl_of (R₂ 1) _ (trans_of (R₂ 1) h hmax)
        exact iff_of_false h1 h2
    · simp only [hx, hy, ↓reduceDIte]
      have hx_ne_a : x ≠ u₂ ⟨0, by omega⟩ :=
        fun h ↦ hx (by rw [congrArg Subtype.val h, hu₂_0]; exact ha₁)
      have hx_ne_b : x ≠ u₂ ⟨m₂ - 1, by omega⟩ :=
        fun h ↦ hx (by rw [congrArg Subtype.val h, hu₂_end]; exact hb₁)
      rcases hV2_only_ab hy y.2 with hya | hyb
      · have hy0 : y = u₂ ⟨0, by omega⟩ := Subtype.ext (hya.trans hu₂_0.symm)
        have h1 : ¬ R₁ 1 ⟨u ⟨a, by omega⟩, ha₁⟩ ⟨y.1, hy⟩ := by
          have hy' : (⟨y.1, hy⟩ : V₁) = ⟨u ⟨a, by omega⟩, ha₁⟩ := Subtype.ext hya
          rw [hy']; exact irrefl_of (R₁ 1) _
        have h2 : ¬ R₂ 1 x y := by
          rw [hy0]
          have hmin := (hOS₂.2.1 x hx_ne_a).2
          exact fun h ↦ irrefl_of (R₂ 1) _ (trans_of (R₂ 1) h hmin)
        exact iff_of_false h1 h2
      · have hy0 : y = u₂ ⟨m₂ - 1, by omega⟩ := Subtype.ext (hyb.trans hu₂_end.symm)
        have h1 : R₁ 1 ⟨u ⟨a, by omega⟩, ha₁⟩ ⟨y.1, hy⟩ := by
          have hy' : (⟨y.1, hy⟩ : V₁) = ⟨u ⟨b, hbm⟩, hb₁⟩ := Subtype.ext hyb
          rw [hy']; exact hab_ord.2
        have h2 : R₂ 1 x y := by rw [hy0]; exact (hOS₂.2.2.1 x hx_ne_b).2
        exact iff_of_true h1 h2
    · simp only [hx, hy, ↓reduceDIte]; rfl
  -- Helper: any `x ∈ V₂` and `z ∈ V₁ \ V₂` satisfy `R 0 x z ∨ R 1 x z` uniformly via `hI3_ab`.
  have hV2_lt_V1 : ∀ {z : V} (hz1 : z ∈ V₁), z ≠ u ⟨a, by omega⟩ → z ≠ u ⟨b, hbm⟩ →
      (∀ x : V₂, R 0 x.1 z) ∨ (∀ x : V₂, R 1 x.1 z) := by
    intro z hz1 hza hzb
    rcases hI3_ab ⟨z, hz1⟩ hza hzb with haz | hbz
    · left; intro x
      dsimp only [R, spliceAfter]
      by_cases hx : x.1 ∈ V₁
      · simp only [hx, hz1, ↓reduceDIte]
        rcases hV2_only_ab hx x.2 with hxa | hxb
        · have hx' : (⟨x.1, hx⟩ : V₁) = ⟨u ⟨a, by omega⟩, ha₁⟩ := Subtype.ext hxa
          rwa [hx']
        · have hx' : (⟨x.1, hx⟩ : V₁) = ⟨u ⟨b, hbm⟩, hb₁⟩ := Subtype.ext hxb
          rw [hx']; exact trans_of (R₁ 0) hab_ord.1 haz
      · simp only [hx, hz1, ↓reduceDIte]
        exact trans_of (R₁ 0) hab_ord.1 haz
    · right; intro x
      dsimp only [R, spliceAfter]
      by_cases hx : x.1 ∈ V₁
      · simp only [hx, hz1, ↓reduceDIte]
        rcases hV2_only_ab hx x.2 with hxa | hxb
        · have hx' : (⟨x.1, hx⟩ : V₁) = ⟨u ⟨a, by omega⟩, ha₁⟩ := Subtype.ext hxa
          rw [hx']; exact trans_of (R₁ 1) hab_ord.2 hbz
        · have hx' : (⟨x.1, hx⟩ : V₁) = ⟨u ⟨b, hbm⟩, hb₁⟩ := Subtype.ext hxb
          rwa [hx']
      · simp only [hx, hz1, ↓reduceDIte]
        exact trans_of (R₁ 1) hab_ord.2 hbz
  -- Verify `IsOuterSchnyder G hm u R`.
  refine ⟨R, isSchnyderOrders_iff.mpr ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact isStrictTotalOrder_spliceAfter V₁ ⟨u ⟨b, hbm⟩, hb₁⟩
    · exact isStrictTotalOrder_spliceAfter V₁ ⟨u ⟨a, by omega⟩, ha₁⟩
    · exact isStrictTotalOrder_spliceTop V₁
  · -- Empty intersection `(S1)`.
    intro x y hall
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
    by_cases hx : x ∈ V₁ <;> by_cases hy : y ∈ V₁
    · exact hOS₁.1.inter_empty ⟨x, hx⟩ ⟨y, hy⟩ fun i ↦ by
        fin_cases i
        · simpa [R, spliceAfter, hx, hy] using h0
        · simpa [R, spliceAfter, hx, hy] using h1
        · simpa [R, spliceTop, hx, hy] using h2
    · simp only [R, spliceAfter, hx, hy, ↓reduceDIte] at h0 h1
      by_cases hxa : x = u ⟨a, by omega⟩
      · rcases h0 with h | h
        · have := congrArg Fin.val (hu_inj (hxa.symm.trans h)); dsimp at this; omega
        · have hx' : (⟨x, hx⟩ : V₁) = ⟨u ⟨a, by omega⟩, ha₁⟩ := Subtype.ext hxa
          rw [hx'] at h; exact irrefl_of (R₁ 0) _ (trans_of (R₁ 0) h hab_ord.1)
      · by_cases hxb : x = u ⟨b, hbm⟩
        · rcases h1 with h | h
          · have := congrArg Fin.val (hu_inj (hxb.symm.trans h)); dsimp at this; omega
          · have hx' : (⟨x, hx⟩ : V₁) = ⟨u ⟨b, hbm⟩, hb₁⟩ := Subtype.ext hxb
            rw [hx'] at h; exact irrefl_of (R₁ 1) _ (trans_of (R₁ 1) h hab_ord.2)
        · have h0' : R₁ 0 ⟨x, hx⟩ ⟨u ⟨b, hbm⟩, hb₁⟩ := h0.resolve_left hxb
          have h1' : R₁ 1 ⟨x, hx⟩ ⟨u ⟨a, by omega⟩, ha₁⟩ := h1.resolve_left hxa
          rcases hI3_ab ⟨x, hx⟩ hxa hxb with h | h
          · exact irrefl_of (R₁ 0) _ (trans_of (R₁ 0) h0' (trans_of (R₁ 0) hab_ord.1 h))
          · exact irrefl_of (R₁ 1) _ (trans_of (R₁ 1) h1' (trans_of (R₁ 1) hab_ord.2 h))
    · simp only [R, spliceTop, hx, hy, ↓reduceDIte] at h2
    · exact hOS₂.1.inter_empty ⟨x, hnotV1_memV2 hx⟩ ⟨y, hnotV1_memV2 hy⟩ fun i ↦ by
        fin_cases i
        · simpa [R, spliceAfter, hx, hy, r₂', lift₂] using h0
        · simpa [R, spliceAfter, hx, hy, r₂', lift₂] using h1
        · simpa [R, spliceTop, hx, hy, r₂', lift₂] using h2
  · -- Edge condition `(S2)`.
    intro x y hxy z hzx hzy
    rcases hadj_sub hxy with ⟨hx1, hy1⟩ | ⟨hx2, hy2⟩
    · by_cases hz1 : z ∈ V₁
      · obtain ⟨i, hi1, hi2⟩ := hOS₁.1.exists_lt (show (G.induce V₁).Adj ⟨x, hx1⟩ ⟨y, hy1⟩ from hxy)
          ⟨z, hz1⟩ (fun h ↦ hzx (congrArg Subtype.val h)) (fun h ↦ hzy (congrArg Subtype.val h))
        refine ⟨i, ?_, ?_⟩ <;>
          (fin_cases i <;> simp only [R, spliceAfter, spliceTop, hx1, hy1, hz1, ↓reduceDIte] <;>
            assumption)
      · exact ⟨2, by simp [R, spliceTop, hx1, hz1], by simp [R, spliceTop, hy1, hz1]⟩
    · by_cases hz2 : z ∈ V₂
      · obtain ⟨i, hi1, hi2⟩ := hOS₂.1.exists_lt (show (G.induce V₂).Adj ⟨x, hx2⟩ ⟨y, hy2⟩ from hxy)
          ⟨z, hz2⟩ (fun h ↦ hzx (congrArg Subtype.val h)) (fun h ↦ hzy (congrArg Subtype.val h))
        fin_cases i
        · exact ⟨0, (hR0_V2 ⟨x, hx2⟩ ⟨z, hz2⟩).mpr hi1, (hR0_V2 ⟨y, hy2⟩ ⟨z, hz2⟩).mpr hi2⟩
        · exact ⟨1, (hR1_V2 ⟨x, hx2⟩ ⟨z, hz2⟩).mpr hi1, (hR1_V2 ⟨y, hy2⟩ ⟨z, hz2⟩).mpr hi2⟩
        · by_cases hz1 : z ∈ V₁
          · rcases hV2_only_ab hz1 hz2 with hza | hzb
            · have hz0 : (⟨z, hz2⟩ : V₂) = u₂ ⟨0, by omega⟩ := Subtype.ext (hza.trans hu₂_0.symm)
              refine ⟨0, (hR0_V2 ⟨x, hx2⟩ ⟨z, hz2⟩).mpr ?_, (hR0_V2 ⟨y, hy2⟩ ⟨z, hz2⟩).mpr ?_⟩
              · rw [hz0]; exact (hOS₂.2.1 ⟨x, hx2⟩
                  (fun h ↦ hzx ((congrArg Subtype.val h).trans (hu₂_0.trans hza.symm)).symm)).1
              · rw [hz0]; exact (hOS₂.2.1 ⟨y, hy2⟩
                  (fun h ↦ hzy ((congrArg Subtype.val h).trans (hu₂_0.trans hza.symm)).symm)).1
            · have hz0 : (⟨z, hz2⟩ : V₂) = u₂ ⟨m₂ - 1, by omega⟩ :=
              Subtype.ext (hzb.trans hu₂_end.symm)
              refine ⟨1, (hR1_V2 ⟨x, hx2⟩ ⟨z, hz2⟩).mpr ?_, (hR1_V2 ⟨y, hy2⟩ ⟨z, hz2⟩).mpr ?_⟩
              · rw [hz0]; exact (hOS₂.2.2.1 ⟨x, hx2⟩
                  (fun h ↦ hzx ((congrArg Subtype.val h).trans (hu₂_end.trans hzb.symm)).symm)).2
              · rw [hz0]; exact (hOS₂.2.2.1 ⟨y, hy2⟩
                  (fun h ↦ hzy ((congrArg Subtype.val h).trans (hu₂_end.trans hzb.symm)).symm)).2
          · refine ⟨2, ?_, ?_⟩
            · dsimp only [R, spliceTop]
              by_cases hx1 : x ∈ V₁ <;> simp only [hx1, hz1, ↓reduceDIte]
              exact hi1
            · dsimp only [R, spliceTop]
              by_cases hy1 : y ∈ V₁ <;> simp only [hy1, hz1, ↓reduceDIte]
              exact hi2
      · have hz1 : z ∈ V₁ := (hcov.symm ▸ Set.mem_univ z).resolve_right hz2
        have hza : z ≠ u ⟨a, by omega⟩ :=
          fun h ↦ hz2 (by rw [h, ← hu₂_0]; exact (u₂ ⟨0, by omega⟩).2)
        have hzb : z ≠ u ⟨b, hbm⟩ :=
          fun h ↦ hz2 (by rw [h, ← hu₂_end]; exact (u₂ ⟨m₂ - 1, by omega⟩).2)
        rcases hV2_lt_V1 hz1 hza hzb with h0 | h1
        · exact ⟨0, h0 ⟨x, hx2⟩, h0 ⟨y, hy2⟩⟩
        · exact ⟨1, h1 ⟨x, hx2⟩, h1 ⟨y, hy2⟩⟩
  · -- `(I0)` at `u 0`.
    intro z hz
    have hu0_eq : (u₁ ⟨0, by omega⟩).1 = u ⟨0, by omega⟩ := hu₁_le ⟨0, by omega⟩ (Nat.zero_le a)
    have hu0_mem : u ⟨0, by omega⟩ ∈ V₁ := hu0_eq ▸ (u₁ ⟨0, by omega⟩).2
    by_cases hz1 : z ∈ V₁
    · have h := hOS₁.2.1 ⟨z, hz1⟩ (fun heq ↦ hz ((congrArg Subtype.val heq).trans hu0_eq))
      have h0 : (⟨u ⟨0, by omega⟩, hu0_mem⟩ : V₁) = u₁ ⟨0, by omega⟩ := Subtype.ext hu0_eq.symm
      rw [← h0] at h
      exact ⟨by simpa [R, spliceAfter, hz1, hu0_mem] using h.1,
        by simpa [R, spliceAfter, hu0_mem, hz1] using h.2⟩
    · constructor
      · dsimp only [R, spliceAfter]; simp only [hz1, hu0_mem, ↓reduceDIte]
        have hb_ne_0 : (⟨u ⟨b, hbm⟩, hb₁⟩ : V₁) ≠ u₁ ⟨0, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val (hu_inj ((congrArg Subtype.val h).trans hu0_eq))
          dsimp at this; omega
        have h := (hOS₁.2.1 ⟨u ⟨b, hbm⟩, hb₁⟩ hb_ne_0).1
        rwa [show u₁ ⟨0, by omega⟩ = ⟨u ⟨0, by omega⟩, hu0_mem⟩ from Subtype.ext hu0_eq] at h
      · dsimp only [R, spliceAfter]; simp only [hu0_mem, hz1, ↓reduceDIte]
        by_cases ha0 : a = 0
        · left; congr 1; exact Fin.ext ha0.symm
        · right
          have ha_ne_0 : (⟨u ⟨a, by omega⟩, ha₁⟩ : V₁) ≠ u₁ ⟨0, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val (hu_inj ((congrArg Subtype.val h).trans hu0_eq))
            dsimp at this; omega
          have h := (hOS₁.2.1 ⟨u ⟨a, by omega⟩, ha₁⟩ ha_ne_0).2
          rwa [show u₁ ⟨0, by omega⟩ = ⟨u ⟨0, by omega⟩, hu0_mem⟩ from Subtype.ext hu0_eq] at h
  · -- `(I0)` at `u (m - 1)`.
    intro z hz
    have hum_eq : (u₁ ⟨m₁ - 1, by omega⟩).1 = u ⟨m - 1, by omega⟩ := by
      have h := hu₁_gt ⟨m₁ - 1, by omega⟩ (by dsimp; omega)
      have hidx : (⟨m₁ - 1 + (b - a) - 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [hidx] at h
    have hum_mem : u ⟨m - 1, by omega⟩ ∈ V₁ := hum_eq ▸ (u₁ ⟨m₁ - 1, by omega⟩).2
    by_cases hz1 : z ∈ V₁
    · have h := hOS₁.2.2.1 ⟨z, hz1⟩ (fun heq ↦ hz ((congrArg Subtype.val heq).trans hum_eq))
      have h0 : (⟨u ⟨m - 1, by omega⟩, hum_mem⟩ : V₁) = u₁ ⟨m₁ - 1, by omega⟩ :=
        Subtype.ext hum_eq.symm
      rw [← h0] at h
      exact ⟨by simpa [R, spliceAfter, hum_mem, hz1] using h.1,
        by simpa [R, spliceAfter, hz1, hum_mem] using h.2⟩
    · constructor
      · dsimp only [R, spliceAfter]; simp only [hum_mem, hz1, ↓reduceDIte]
        by_cases hbm1 : b = m - 1
        · left; congr 1; exact Fin.ext hbm1.symm
        · right
          have hb_ne_m : (⟨u ⟨b, hbm⟩, hb₁⟩ : V₁) ≠ u₁ ⟨m₁ - 1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val (hu_inj ((congrArg Subtype.val h).trans hum_eq))
            dsimp at this; omega
          have h := (hOS₁.2.2.1 ⟨u ⟨b, hbm⟩, hb₁⟩ hb_ne_m).1
          rwa [show u₁ ⟨m₁ - 1, by omega⟩ = ⟨u ⟨m - 1, by omega⟩, hum_mem⟩ from
            Subtype.ext hum_eq] at h
      · dsimp only [R, spliceAfter]; simp only [hz1, hum_mem, ↓reduceDIte]
        have ha_ne_m : (⟨u ⟨a, by omega⟩, ha₁⟩ : V₁) ≠ u₁ ⟨m₁ - 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val (hu_inj ((congrArg Subtype.val h).trans hum_eq))
          dsimp at this; omega
        have h := (hOS₁.2.2.1 ⟨u ⟨a, by omega⟩, ha₁⟩ ha_ne_m).2
        rwa [show u₁ ⟨m₁ - 1, by omega⟩ = ⟨u ⟨m - 1, by omega⟩, hum_mem⟩ from
          Subtype.ext hum_eq] at h
  · -- `(I1)`: outer path monotonicity.
    have hstep : ∀ (j : ℕ) (hj : j + 1 < m),
        R 0 (u ⟨j + 1, hj⟩) (u ⟨j, by omega⟩) ∧ R 1 (u ⟨j, by omega⟩) (u ⟨j + 1, hj⟩) := by
      intro j hj
      by_cases h1 : j + 1 ≤ a
      · have hj1 := hu₁_le ⟨j, by omega⟩ (by dsimp; omega)
        have hj2 := hu₁_le ⟨j + 1, by omega⟩ h1
        have hord := hOS₁.2.2.2.1 ⟨j, by omega⟩ ⟨j + 1, by omega⟩ (by simp)
        have hm1 : u ⟨j, by omega⟩ ∈ V₁ := hj1 ▸ (u₁ ⟨j, by omega⟩).2
        have hm2 : u ⟨j + 1, hj⟩ ∈ V₁ := hj2 ▸ (u₁ ⟨j + 1, by omega⟩).2
        rw [show u₁ ⟨j, by omega⟩ = ⟨u ⟨j, by omega⟩, hm1⟩ from Subtype.ext hj1,
          show u₁ ⟨j + 1, by omega⟩ = ⟨u ⟨j + 1, hj⟩, hm2⟩ from Subtype.ext hj2] at hord
        exact ⟨by simpa [R, spliceAfter, hm1, hm2] using hord.1,
          by simpa [R, spliceAfter, hm1, hm2] using hord.2⟩
      · by_cases h2 : b ≤ j
        · let t1 : Fin m₁ := ⟨j - (b - a) + 1, by omega⟩
          let t2 : Fin m₁ := ⟨j + 1 - (b - a) + 1, by omega⟩
          have hj1 : (u₁ t1).1 = u ⟨j, by omega⟩ := by
            have h := hu₁_gt t1 (by dsimp only [t1]; omega)
            have hidx : (⟨t1.1 + (b - a) - 1, by omega⟩ : Fin m) = ⟨j, by omega⟩ :=
              Fin.ext (by dsimp only [t1]; omega)
            rwa [hidx] at h
          have hj2 : (u₁ t2).1 = u ⟨j + 1, hj⟩ := by
            have h := hu₁_gt t2 (by dsimp only [t2]; omega)
            have hidx : (⟨t2.1 + (b - a) - 1, by omega⟩ : Fin m) = ⟨j + 1, hj⟩ :=
              Fin.ext (by dsimp only [t2]; omega)
            rwa [hidx] at h
          have hord := hOS₁.2.2.2.1 t1 t2 (by change t1.1 < t2.1; dsimp only [t1, t2]; omega)
          have hm1 : u ⟨j, by omega⟩ ∈ V₁ := hj1 ▸ (u₁ t1).2
          have hm2 : u ⟨j + 1, hj⟩ ∈ V₁ := hj2 ▸ (u₁ t2).2
          rw [show u₁ t1 = ⟨u ⟨j, by omega⟩, hm1⟩ from Subtype.ext hj1,
            show u₁ t2 = ⟨u ⟨j + 1, hj⟩, hm2⟩ from Subtype.ext hj2] at hord
          exact ⟨by simpa [R, spliceAfter, hm1, hm2] using hord.1,
            by simpa [R, spliceAfter, hm1, hm2] using hord.2⟩
        · let s1 : Fin m₂ := ⟨j - a, by omega⟩
          let s2 : Fin m₂ := ⟨j + 1 - a, by omega⟩
          have hj1 : (u₂ s1).1 = u ⟨j, by omega⟩ := by
            have h := hu₂_eq s1
            have hidx : (⟨a + s1.1, by omega⟩ : Fin m) = ⟨j, by omega⟩ :=
              Fin.ext (by dsimp only [s1]; omega)
            rwa [hidx] at h
          have hj2 : (u₂ s2).1 = u ⟨j + 1, hj⟩ := by
            have h := hu₂_eq s2
            have hidx : (⟨a + s2.1, by omega⟩ : Fin m) = ⟨j + 1, hj⟩ :=
              Fin.ext (by dsimp only [s2]; omega)
            rwa [hidx] at h
          have hord := hOS₂.2.2.2.1 s1 s2 (by change s1.1 < s2.1; dsimp only [s1, s2]; omega)
          exact ⟨by rw [← hj2, ← hj1]; exact (hR0_V2 (u₂ s2) (u₂ s1)).mpr hord.1,
            by rw [← hj1, ← hj2]; exact (hR1_V2 (u₂ s1) (u₂ s2)).mpr hord.2⟩
    intro ⟨j, hj⟩ ⟨k, hk⟩ hjk
    change j < k at hjk
    have : IsStrictTotalOrder V (R 0) := isStrictTotalOrder_spliceAfter V₁ ⟨u ⟨b, hbm⟩, hb₁⟩
    have : IsStrictTotalOrder V (R 1) := isStrictTotalOrder_spliceAfter V₁ ⟨u ⟨a, by omega⟩, ha₁⟩
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases heq : j = k
      · subst heq; exact hstep j hk
      · have hprev := ih (by omega) (by omega)
        have hlast := hstep k hk
        exact ⟨trans_of (R 0) hlast.1 hprev.1, trans_of (R 1) hprev.2 hlast.2⟩
  · -- `(I2)`: outer vertices below every other vertex in `R 0` or `R 1`.
    intro j z hz
    by_cases h1 : j.1 ≤ a
    · have hj1 := hu₁_le ⟨j.1, by omega⟩ h1
      have hmem : u j ∈ V₁ := hj1 ▸ (u₁ ⟨j.1, by omega⟩).2
      by_cases hz1 : z ∈ V₁
      · have h := hOS₁.2.2.2.2.1 ⟨j.1, by omega⟩ ⟨z, hz1⟩
          (fun heq ↦ hz ((congrArg Subtype.val heq).trans hj1))
        rw [show u₁ ⟨j.1, by omega⟩ = ⟨u j, hmem⟩ from Subtype.ext hj1] at h
        rcases h with h0 | h1'
        · exact Or.inl (by simpa [R, spliceAfter, hmem, hz1] using h0)
        · exact Or.inr (by simpa [R, spliceAfter, hmem, hz1] using h1')
      · right
        dsimp only [R, spliceAfter]; simp only [hmem, hz1, ↓reduceDIte]
        by_cases hja : j.1 = a
        · left; congr 1; exact Fin.ext hja
        · right
          have hord := (hOS₁.2.2.2.1 ⟨j.1, by omega⟩ ⟨a, by omega⟩ (by simp; omega)).2
          rwa [show u₁ ⟨j.1, by omega⟩ = ⟨u j, hmem⟩ from Subtype.ext hj1, hua₁] at hord
    · by_cases h2 : b ≤ j.1
      · let t : Fin m₁ := ⟨j.1 - (b - a) + 1, by omega⟩
        have hjt : (u₁ t).1 = u j := by
          have h := hu₁_gt t (by dsimp only [t]; omega)
          have hidx : (⟨t.1 + (b - a) - 1, by omega⟩ : Fin m) = j :=
            Fin.ext (by dsimp only [t]; omega)
          rwa [hidx] at h
        have hmem : u j ∈ V₁ := hjt ▸ (u₁ t).2
        by_cases hz1 : z ∈ V₁
        · have h := hOS₁.2.2.2.2.1 t ⟨z, hz1⟩
            (fun heq ↦ hz ((congrArg Subtype.val heq).trans hjt))
          rw [show u₁ t = ⟨u j, hmem⟩ from Subtype.ext hjt] at h
          rcases h with h0 | h1'
          · exact Or.inl (by simpa [R, spliceAfter, hmem, hz1] using h0)
          · exact Or.inr (by simpa [R, spliceAfter, hmem, hz1] using h1')
        · left
          dsimp only [R, spliceAfter]; simp only [hmem, hz1, ↓reduceDIte]
          by_cases hjb : j.1 = b
          · left; congr 1; exact Fin.ext hjb
          · right
            have hord := (hOS₁.2.2.2.1 ⟨a + 1, by omega⟩ t
              (by change a + 1 < t.1; dsimp only [t]; omega)).1
            rwa [show u₁ t = ⟨u j, hmem⟩ from Subtype.ext hjt, hub₁] at hord
      · let s : Fin m₂ := ⟨j.1 - a, by omega⟩
        have hjs : (u₂ s).1 = u j := by
          have h := hu₂_eq s
          have hidx : (⟨a + s.1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only [s]; omega)
          rwa [hidx] at h
        by_cases hz2 : z ∈ V₂
        · have h := hOS₂.2.2.2.2.1 s ⟨z, hz2⟩
            (fun heq ↦ hz ((congrArg Subtype.val heq).trans hjs))
          rcases h with h0 | h1'
          · exact Or.inl (by rw [← hjs]; exact (hR0_V2 (u₂ s) ⟨z, hz2⟩).mpr h0)
          · exact Or.inr (by rw [← hjs]; exact (hR1_V2 (u₂ s) ⟨z, hz2⟩).mpr h1')
        · have hz1 : z ∈ V₁ := (hcov.symm ▸ Set.mem_univ z).resolve_right hz2
          have hza : z ≠ u ⟨a, by omega⟩ :=
            fun h ↦ hz2 (by rw [h, ← hu₂_0]; exact (u₂ ⟨0, by omega⟩).2)
          have hzb : z ≠ u ⟨b, hbm⟩ :=
            fun h ↦ hz2 (by rw [h, ← hu₂_end]; exact (u₂ ⟨m₂ - 1, by omega⟩).2)
          rcases hV2_lt_V1 hz1 hza hzb with h0 | h1'
          · exact Or.inl (by rw [← hjs]; exact h0 (u₂ s))
          · exact Or.inr (by rw [← hjs]; exact h1' (u₂ s))
  · -- `(I3)`: consecutive outer edge property.
    intro j hj z hz1 hz2
    by_cases h1 : j + 1 ≤ a
    · have hj1 := hu₁_le ⟨j, by omega⟩ (by dsimp; omega)
      have hj2 := hu₁_le ⟨j + 1, by omega⟩ h1
      have hm1 : u ⟨j, by omega⟩ ∈ V₁ := hj1 ▸ (u₁ ⟨j, by omega⟩).2
      have hm2 : u ⟨j + 1, hj⟩ ∈ V₁ := hj2 ▸ (u₁ ⟨j + 1, by omega⟩).2
      by_cases hzV1 : z ∈ V₁
      · have h := hOS₁.2.2.2.2.2 j (by omega) ⟨z, hzV1⟩
          (fun heq ↦ hz1 ((congrArg Subtype.val heq).trans hj1))
          (fun heq ↦ hz2 ((congrArg Subtype.val heq).trans hj2))
        rw [show u₁ ⟨j, by omega⟩ = ⟨u ⟨j, by omega⟩, hm1⟩ from Subtype.ext hj1,
          show u₁ ⟨j + 1, by omega⟩ = ⟨u ⟨j + 1, hj⟩, hm2⟩ from Subtype.ext hj2] at h
        rcases h with h0 | h1'
        · exact Or.inl (by simpa [R, spliceAfter, hm1, hzV1] using h0)
        · exact Or.inr (by simpa [R, spliceAfter, hm2, hzV1] using h1')
      · right
        dsimp only [R, spliceAfter]; simp only [hm2, hzV1, ↓reduceDIte]
        by_cases hja : j + 1 = a
        · left; congr 1; exact Fin.ext hja
        · right
          have hord := (hOS₁.2.2.2.1 ⟨j + 1, by omega⟩ ⟨a, by omega⟩ (by simp; omega)).2
          rwa [show u₁ ⟨j + 1, by omega⟩ = ⟨u ⟨j + 1, hj⟩, hm2⟩ from Subtype.ext hj2, hua₁] at hord
    · by_cases h2 : b ≤ j
      · let t1 : Fin m₁ := ⟨j - (b - a) + 1, by omega⟩
        let t2 : Fin m₁ := ⟨j + 1 - (b - a) + 1, by omega⟩
        have hj1 : (u₁ t1).1 = u ⟨j, by omega⟩ := by
          have h := hu₁_gt t1 (by dsimp only [t1]; omega)
          have hidx : (⟨t1.1 + (b - a) - 1, by omega⟩ : Fin m) = ⟨j, by omega⟩ :=
            Fin.ext (by dsimp only [t1]; omega)
          rwa [hidx] at h
        have hj2 : (u₁ t2).1 = u ⟨j + 1, hj⟩ := by
          have h := hu₁_gt t2 (by dsimp only [t2]; omega)
          have hidx : (⟨t2.1 + (b - a) - 1, by omega⟩ : Fin m) = ⟨j + 1, hj⟩ :=
            Fin.ext (by dsimp only [t2]; omega)
          rwa [hidx] at h
        have hm1 : u ⟨j, by omega⟩ ∈ V₁ := hj1 ▸ (u₁ t1).2
        have hm2 : u ⟨j + 1, hj⟩ ∈ V₁ := hj2 ▸ (u₁ t2).2
        by_cases hzV1 : z ∈ V₁
        · have ht2_eq : (⟨t1.1 + 1, by dsimp only [t1]; omega⟩ : Fin m₁) = t2 :=
            Fin.ext (by dsimp only [t1, t2]; omega)
          have h := hOS₁.2.2.2.2.2 t1.1 (by dsimp only [t1]; omega) ⟨z, hzV1⟩
            (fun heq ↦ hz1 ((congrArg Subtype.val heq).trans hj1))
            (fun heq ↦ hz2 ((congrArg Subtype.val heq).trans
              ((congrArg (fun k ↦ (u₁ k).1) ht2_eq).trans hj2)))
          rw [show u₁ ⟨t1.1, _⟩ = ⟨u ⟨j, by omega⟩, hm1⟩ from Subtype.ext hj1,
            ht2_eq, show u₁ t2 = ⟨u ⟨j + 1, hj⟩, hm2⟩ from Subtype.ext hj2] at h
          rcases h with h0 | h1'
          · exact Or.inl (by simpa [R, spliceAfter, hm1, hzV1] using h0)
          · exact Or.inr (by simpa [R, spliceAfter, hm2, hzV1] using h1')
        · left
          dsimp only [R, spliceAfter]; simp only [hm1, hzV1, ↓reduceDIte]
          by_cases hjb : j = b
          · left; congr 1; exact Fin.ext hjb
          · right
            have hord := (hOS₁.2.2.2.1 ⟨a + 1, by omega⟩ t1
              (by change a + 1 < t1.1; dsimp only [t1]; omega)).1
            rwa [show u₁ t1 = ⟨u ⟨j, by omega⟩, hm1⟩ from Subtype.ext hj1, hub₁] at hord
      · let s1 : Fin m₂ := ⟨j - a, by omega⟩
        let s2 : Fin m₂ := ⟨j + 1 - a, by omega⟩
        have hj1 : (u₂ s1).1 = u ⟨j, by omega⟩ := by
          have h := hu₂_eq s1
          have hidx : (⟨a + s1.1, by omega⟩ : Fin m) = ⟨j, by omega⟩ :=
            Fin.ext (by dsimp only [s1]; omega)
          rwa [hidx] at h
        have hj2 : (u₂ s2).1 = u ⟨j + 1, hj⟩ := by
          have h := hu₂_eq s2
          have hidx : (⟨a + s2.1, by omega⟩ : Fin m) = ⟨j + 1, hj⟩ :=
            Fin.ext (by dsimp only [s2]; omega)
          rwa [hidx] at h
        by_cases hzV2 : z ∈ V₂
        · have hs2_eq : (⟨s1.1 + 1, by dsimp only [s1]; omega⟩ : Fin m₂) = s2 :=
            Fin.ext (by dsimp only [s1, s2]; omega)
          have h := hOS₂.2.2.2.2.2 s1.1 (by dsimp only [s1]; omega) ⟨z, hzV2⟩
            (fun heq ↦ hz1 ((congrArg Subtype.val heq).trans hj1))
            (fun heq ↦ hz2 ((congrArg Subtype.val heq).trans
              ((congrArg (fun k ↦ (u₂ k).1) hs2_eq).trans hj2)))
          rw [hs2_eq] at h
          rcases h with h0 | h1'
          · exact Or.inl (by rw [← hj1]; exact (hR0_V2 (u₂ s1) ⟨z, hzV2⟩).mpr h0)
          · exact Or.inr (by rw [← hj2]; exact (hR1_V2 (u₂ s2) ⟨z, hzV2⟩).mpr h1')
        · have hzV1 : z ∈ V₁ := (hcov.symm ▸ Set.mem_univ z).resolve_right hzV2
          have hza : z ≠ u ⟨a, by omega⟩ :=
            fun h ↦ hzV2 (by rw [h, ← hu₂_0]; exact (u₂ ⟨0, by omega⟩).2)
          have hzb : z ≠ u ⟨b, hbm⟩ :=
            fun h ↦ hzV2 (by rw [h, ← hu₂_end]; exact (u₂ ⟨m₂ - 1, by omega⟩).2)
          rcases hV2_lt_V1 hzV1 hza hzb with h0 | h1'
          · exact Or.inl (by rw [← hj1]; exact h0 (u₂ s1))
          · exact Or.inr (by rw [← hj2]; exact h1' (u₂ s2))

/-- Pure order-theoretic insertion for Case 2 (chordless deletion of `v₂ = u (m - 2)`). -/
theorem isOuterSchnyder_of_deleteVertex {V : Type*} {G : SimpleGraph V}
    {m m' : ℕ} (hm : 3 ≤ m) (hm' : 3 ≤ m') (hm_le : m - 2 < m')
    (u : Fin m → V) (hu_inj : Function.Injective u)
    (v₂ : V) (hv₂ : v₂ = u ⟨m - 2, by omega⟩)
    (u' : Fin m' → ({v₂}ᶜ : Set V))
    (hu'_pref : ∀ t : ℕ, (ht : t ≤ m - 3) → (u' ⟨t, by omega⟩).1 = u ⟨t, by omega⟩)
    (hu'_end : (u' ⟨m' - 1, by omega⟩).1 = u ⟨m - 1, by omega⟩)
    (hv₂_nbr : ∀ w : ({v₂}ᶜ : Set V), G.Adj v₂ w.1 →
      ∃ k : Fin m', m - 3 ≤ k.1 ∧ u' k = w)
    {R' : Fin 3 → ({v₂}ᶜ : Set V) → ({v₂}ᶜ : Set V) → Prop}
    (hOS' : IsOuterSchnyder (G.induce ({v₂}ᶜ : Set V)) hm' u' R') :
    ∃ R : Fin 3 → V → V → Prop, IsOuterSchnyder G hm u R := by
  classical
  let V₁ : Set V := ({v₂}ᶜ : Set V)
  have hnotV1_iff : ∀ x : V, x ∉ V₁ ↔ x = v₂ := fun x ↦ by simp [V₁]
  have hsub_sto : IsStrictTotalOrder {x : V // x ∉ V₁} (fun _ _ ↦ False) :=
    { trichotomous := fun ⟨x, hx⟩ ⟨y, hy⟩ _ _ ↦
        Subtype.ext (((hnotV1_iff x).mp hx).trans ((hnotV1_iff y).mp hy).symm)
      irrefl := fun _ h ↦ h
      trans := fun _ _ _ h _ ↦ h }
  have := hOS'.1.isStrictTotalOrder 0; have := hOS'.1.isStrictTotalOrder 1; have :=
    hOS'.1.isStrictTotalOrder 2
  let aEnd : V₁ := u' ⟨m' - 1, by omega⟩
  let aPrev : V₁ := u' ⟨m - 3, by omega⟩
  let R : Fin 3 → V → V → Prop := fun i ↦
    match i with
    | 0 => spliceAfter V₁ aEnd (R' 0) (fun _ _ ↦ False)
    | 1 => spliceAfter V₁ aPrev (R' 1) (fun _ _ ↦ False)
    | 2 => spliceTop V₁ (R' 2) (fun _ _ ↦ False)
  have hv₂_not : v₂ ∉ V₁ := fun h ↦ h rfl
  have haEnd_ne_prev : aPrev ≠ aEnd := by
    intro h
    have hval := congrArg Subtype.val h
    rw [hu'_pref (m - 3) le_rfl, hu'_end] at hval
    have := congrArg Fin.val (hu_inj hval); dsimp at this; omega
  have hord_prev_end : R' 0 aEnd aPrev ∧ R' 1 aPrev aEnd :=
    hOS'.2.2.2.1 ⟨m - 3, by omega⟩ ⟨m' - 1, by omega⟩ (by simp; omega)
  refine ⟨R, isSchnyderOrders_iff.mpr ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact isStrictTotalOrder_spliceAfter V₁ aEnd
    · exact isStrictTotalOrder_spliceAfter V₁ aPrev
    · exact isStrictTotalOrder_spliceTop V₁
  · -- Empty intersection `(S1)`.
    intro x y hall
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
    by_cases hx : x ∈ V₁ <;> by_cases hy : y ∈ V₁
    · exact hOS'.1.inter_empty ⟨x, hx⟩ ⟨y, hy⟩ fun i ↦ by
        fin_cases i
        · simpa [R, spliceAfter, hx, hy] using h0
        · simpa [R, spliceAfter, hx, hy] using h1
        · simpa [R, spliceTop, hx, hy] using h2
    · simp only [R, spliceAfter, hx, hy, ↓reduceDIte] at h0 h1
      have hxa : (⟨x, hx⟩ : V₁) = aEnd := by
        rcases h0 with h | h
        · exact Subtype.ext h
        · exfalso
          by_cases heq : (⟨x, hx⟩ : V₁) = aEnd
          · rw [heq] at h; exact irrefl_of (R' 0) aEnd h
          · exact irrefl_of (R' 0) _ (trans_of (R' 0) h (hOS'.2.2.1 ⟨x, hx⟩ heq).1)
      rw [hxa] at h1
      rcases h1 with h | h
      · exact haEnd_ne_prev (Subtype.ext (h.symm.trans (congrArg Subtype.val hxa)))
      · exact irrefl_of (R' 1) _ (trans_of (R' 1) h hord_prev_end.2)
    · simp only [R, spliceTop, hx, hy, ↓reduceDIte] at h2
    · simp only [R, spliceTop, hx, hy, ↓reduceDIte] at h2
  · -- Edge condition `(S2)`.
    intro x y hxy z hzx hzy
    by_cases hx : x ∈ V₁ <;> by_cases hy : y ∈ V₁
    · by_cases hz : z ∈ V₁
      · obtain ⟨i, hi1, hi2⟩ := hOS'.1.exists_lt (show (G.induce V₁).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
          ⟨z, hz⟩ (fun h ↦ hzx (congrArg Subtype.val h)) (fun h ↦ hzy (congrArg Subtype.val h))
        refine ⟨i, ?_, ?_⟩ <;>
          (fin_cases i <;> simp only [R, spliceAfter, spliceTop, hx, hy, hz, ↓reduceDIte] <;>
            assumption)
      · exact ⟨2, by simp [R, spliceTop, hx, hz], by simp [R, spliceTop, hy, hz]⟩
    · have hy_eq : y = v₂ := (hnotV1_iff y).mp hy
      subst y
      have hz : z ∈ V₁ := fun h ↦ hzy h
      obtain ⟨k, hk_ge, hk_eq⟩ := hv₂_nbr ⟨x, hx⟩ hxy.symm
      by_cases hz_end : (⟨z, hz⟩ : V₁) = aEnd
      · refine ⟨1, ?_, ?_⟩
        · simp only [R, spliceAfter, hx, hz, ↓reduceDIte, hz_end]
          have hx_ne : (⟨x, hx⟩ : V₁) ≠ aEnd :=
            fun h ↦ hzx (congrArg Subtype.val (hz_end.trans h.symm))
          exact (hOS'.2.2.1 ⟨x, hx⟩ hx_ne).2
        · simp only [R, spliceAfter, hv₂_not, hz, ↓reduceDIte, hz_end]
          exact hord_prev_end.2
      · have hv₂_lt0 : R 0 v₂ z := by
          simp only [R, spliceAfter, hv₂_not, hz, ↓reduceDIte]
          exact (hOS'.2.2.1 ⟨z, hz⟩ hz_end).1
        rcases hOS'.2.2.2.2.1 k ⟨z, hz⟩ (fun h ↦ hzx (congrArg Subtype.val (h.trans hk_eq))) with
            h0 | h1
        · rw [hk_eq] at h0
          exact ⟨0, by simpa [R, spliceAfter, hx, hz] using h0, hv₂_lt0⟩
        · refine ⟨1, by rw [hk_eq] at h1; simpa [R, spliceAfter, hx, hz] using h1, ?_⟩
          simp only [R, spliceAfter, hv₂_not, hz, ↓reduceDIte]
          by_cases hk_eq_prev : k.1 = m - 3
          · have hk' : k = ⟨m - 3, by omega⟩ := Fin.ext hk_eq_prev
            rwa [hk'] at h1
          · have hlt : (⟨m - 3, by omega⟩ : Fin m') < k := by change m - 3 < k.1; omega
            exact trans_of (R' 1) (hOS'.2.2.2.1 ⟨m - 3, by omega⟩ k hlt).2 h1
    · have hx_eq : x = v₂ := (hnotV1_iff x).mp hx
      subst x
      have hz : z ∈ V₁ := fun h ↦ hzx h
      obtain ⟨k, hk_ge, hk_eq⟩ := hv₂_nbr ⟨y, hy⟩ hxy
      by_cases hz_end : (⟨z, hz⟩ : V₁) = aEnd
      · refine ⟨1, ?_, ?_⟩
        · simp only [R, spliceAfter, hv₂_not, hz, ↓reduceDIte, hz_end]
          exact hord_prev_end.2
        · simp only [R, spliceAfter, hy, hz, ↓reduceDIte, hz_end]
          have hy_ne : (⟨y, hy⟩ : V₁) ≠ aEnd :=
            fun h ↦ hzy (congrArg Subtype.val (hz_end.trans h.symm))
          exact (hOS'.2.2.1 ⟨y, hy⟩ hy_ne).2
      · have hv₂_lt0 : R 0 v₂ z := by
          simp only [R, spliceAfter, hv₂_not, hz, ↓reduceDIte]
          exact (hOS'.2.2.1 ⟨z, hz⟩ hz_end).1
        rcases hOS'.2.2.2.2.1 k ⟨z, hz⟩ (fun h ↦ hzy (congrArg Subtype.val (h.trans hk_eq))) with
            h0 | h1
        · rw [hk_eq] at h0
          exact ⟨0, hv₂_lt0, by simpa [R, spliceAfter, hy, hz] using h0⟩
        · refine ⟨1, ?_, by rw [hk_eq] at h1; simpa [R, spliceAfter, hy, hz] using h1⟩
          simp only [R, spliceAfter, hv₂_not, hz, ↓reduceDIte]
          by_cases hk_eq_prev : k.1 = m - 3
          · have hk' : k = ⟨m - 3, by omega⟩ := Fin.ext hk_eq_prev
            rwa [hk'] at h1
          · have hlt : (⟨m - 3, by omega⟩ : Fin m') < k := by change m - 3 < k.1; omega
            exact trans_of (R' 1) (hOS'.2.2.2.1 ⟨m - 3, by omega⟩ k hlt).2 h1
    · exfalso
      exact hxy.ne (((hnotV1_iff x).mp hx).trans ((hnotV1_iff y).mp hy).symm)
  · -- `(I0)` at `u 0`.
    intro z hz
    have hu0_eq : (u' ⟨0, by omega⟩).1 = u ⟨0, by omega⟩ := hu'_pref 0 (Nat.zero_le _)
    have hu0_mem : u ⟨0, by omega⟩ ∈ V₁ := hu0_eq ▸ (u' ⟨0, by omega⟩).2
    by_cases hz1 : z ∈ V₁
    · have h := hOS'.2.1 ⟨z, hz1⟩ (fun heq ↦ hz ((congrArg Subtype.val heq).trans hu0_eq))
      rw [show u' ⟨0, by omega⟩ = ⟨u ⟨0, by omega⟩, hu0_mem⟩ from Subtype.ext hu0_eq] at h
      exact ⟨by simpa [R, spliceAfter, hz1, hu0_mem] using h.1,
        by simpa [R, spliceAfter, hu0_mem, hz1] using h.2⟩
    · constructor
      · simp only [R, spliceAfter, hz1, hu0_mem, ↓reduceDIte]
        have hne : aEnd ≠ u' ⟨0, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val
            (hu_inj (hu'_end.symm.trans ((congrArg Subtype.val h).trans hu0_eq)))
          dsimp at this; omega
        have h := (hOS'.2.1 aEnd hne).1
        rwa [show u' ⟨0, by omega⟩ = ⟨u ⟨0, by omega⟩, hu0_mem⟩ from Subtype.ext hu0_eq] at h
      · simp only [R, spliceAfter, hu0_mem, hz1, ↓reduceDIte]
        by_cases hm3 : m = 3
        · left; rw [show aPrev.1 = u ⟨0, by omega⟩ from by
            have := hu'_pref (m - 3) le_rfl; rwa [show (⟨m - 3, by omega⟩ : Fin m) =
              ⟨0, by omega⟩ from
              Fin.ext (by dsimp; omega)] at this]
        · right
          have hord := (hOS'.2.2.2.1 ⟨0, by omega⟩ ⟨m - 3, by omega⟩ (by simp; omega)).2
          rwa [show u' ⟨0, by omega⟩ = ⟨u ⟨0, by omega⟩, hu0_mem⟩ from Subtype.ext hu0_eq] at hord
  · -- `(I0)` at `u (m - 1)`.
    intro z hz
    have hum_mem : u ⟨m - 1, by omega⟩ ∈ V₁ := hu'_end ▸ aEnd.2
    have haEnd_eq : (⟨u ⟨m - 1, by omega⟩, hum_mem⟩ : V₁) = aEnd := Subtype.ext hu'_end.symm
    by_cases hz1 : z ∈ V₁
    · have h := hOS'.2.2.1 ⟨z, hz1⟩ (fun heq ↦ hz ((congrArg Subtype.val heq).trans hu'_end))
      rw [show u' ⟨m' - 1, by omega⟩ = ⟨u ⟨m - 1, by omega⟩, hum_mem⟩ from Subtype.ext hu'_end] at h
      exact ⟨by simpa [R, spliceAfter, hum_mem, hz1] using h.1,
        by simpa [R, spliceAfter, hz1, hum_mem] using h.2⟩
    · constructor
      · simp only [R, spliceAfter, hum_mem, hz1, ↓reduceDIte]; exact Or.inl hu'_end.symm
      · simp only [R, spliceAfter, hz1, hum_mem, ↓reduceDIte, haEnd_eq]; exact hord_prev_end.2
  · -- `(I1)`: outer path monotonicity.
    have hstep : ∀ (j : ℕ) (hj : j + 1 < m),
        R 0 (u ⟨j + 1, hj⟩) (u ⟨j, by omega⟩) ∧ R 1 (u ⟨j, by omega⟩) (u ⟨j + 1, hj⟩) := by
      intro j hj
      by_cases h1 : j + 1 ≤ m - 3
      · have hj1 := hu'_pref j (by omega)
        have hj2 := hu'_pref (j + 1) h1
        have hm1 : u ⟨j, by omega⟩ ∈ V₁ := hj1 ▸ (u' ⟨j, by omega⟩).2
        have hm2 : u ⟨j + 1, hj⟩ ∈ V₁ := hj2 ▸ (u' ⟨j + 1, by omega⟩).2
        have hord := hOS'.2.2.2.1 ⟨j, by omega⟩ ⟨j + 1, by omega⟩ (by simp)
        rw [show u' ⟨j, by omega⟩ = ⟨u ⟨j, by omega⟩, hm1⟩ from Subtype.ext hj1,
          show u' ⟨j + 1, by omega⟩ = ⟨u ⟨j + 1, hj⟩, hm2⟩ from Subtype.ext hj2] at hord
        exact ⟨by simpa [R, spliceAfter, hm1, hm2] using hord.1,
          by simpa [R, spliceAfter, hm1, hm2] using hord.2⟩
      · by_cases h2 : j = m - 3
        · have hj1 : (⟨j, by omega⟩ : Fin m) = ⟨m - 3, by omega⟩ := Fin.ext h2
          have hj2 : (⟨j + 1, hj⟩ : Fin m) = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj1, hj2, ← hv₂]
          have hpmem : u ⟨m - 3, by omega⟩ ∈ V₁ := hu'_pref (m - 3) le_rfl ▸ aPrev.2
          have haP : (⟨u ⟨m - 3, by omega⟩, hpmem⟩ : V₁) = aPrev :=
            Subtype.ext (hu'_pref (m - 3) le_rfl).symm
          exact ⟨(by simp only [R, spliceAfter, hv₂_not, hpmem, ↓reduceDIte, haP]
                     exact hord_prev_end.1),
                 (by simp only [R, spliceAfter, hpmem, hv₂_not, ↓reduceDIte]
                     exact Or.inl (hu'_pref (m - 3) le_rfl).symm)⟩
        · have hj1 : (⟨j, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          have hj2 : (⟨j + 1, hj⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj1, hj2, ← hv₂]
          have hmem : u ⟨m - 1, by omega⟩ ∈ V₁ := hu'_end ▸ aEnd.2
          have haE : (⟨u ⟨m - 1, by omega⟩, hmem⟩ : V₁) = aEnd := Subtype.ext hu'_end.symm
          exact ⟨(by simp only [R, spliceAfter, hmem, hv₂_not, ↓reduceDIte]
                     exact Or.inl hu'_end.symm),
                 (by simp only [R, spliceAfter, hv₂_not, hmem, ↓reduceDIte, haE]
                     exact hord_prev_end.2)⟩
    intro ⟨j, hj⟩ ⟨k, hk⟩ hjk
    change j < k at hjk
    have : IsStrictTotalOrder V (R 0) := isStrictTotalOrder_spliceAfter V₁ aEnd
    have : IsStrictTotalOrder V (R 1) := isStrictTotalOrder_spliceAfter V₁ aPrev
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases heq : j = k
      · subst heq; exact hstep j hk
      · have hprev := ih (by omega) (by omega)
        have hlast := hstep k hk
        exact ⟨trans_of (R 0) hlast.1 hprev.1, trans_of (R 1) hprev.2 hlast.2⟩
  · -- `(I2)`: outer vertices below every other vertex in `R 0` or `R 1`.
    intro j z hz
    by_cases h1 : j.1 ≤ m - 3
    · have hj1 := hu'_pref j.1 h1
      have hmem : u j ∈ V₁ := hj1 ▸ (u' ⟨j.1, by omega⟩).2
      by_cases hz1 : z ∈ V₁
      · have h := hOS'.2.2.2.2.1 ⟨j.1, by omega⟩ ⟨z, hz1⟩
          (fun heq ↦ hz ((congrArg Subtype.val heq).trans hj1))
        rw [show u' ⟨j.1, by omega⟩ = ⟨u j, hmem⟩ from Subtype.ext hj1] at h
        rcases h with h0 | h1'
        · exact Or.inl (by simpa [R, spliceAfter, hmem, hz1] using h0)
        · exact Or.inr (by simpa [R, spliceAfter, hmem, hz1] using h1')
      · right
        simp only [R, spliceAfter, hmem, hz1, ↓reduceDIte]
        by_cases hjeq : j.1 = m - 3
        · left
          have : (⟨j.1, by omega⟩ : Fin m') = ⟨m - 3, by omega⟩ := Fin.ext hjeq
          rw [← hj1, this]
        · right
          have hord := (hOS'.2.2.2.1 ⟨j.1, by omega⟩ ⟨m - 3, by omega⟩ (by simp; omega)).2
          rwa [show u' ⟨j.1, by omega⟩ = ⟨u j, hmem⟩ from Subtype.ext hj1] at hord
    · by_cases h2 : j.1 = m - 2
      · have hjv : u j = v₂ := by rw [hv₂]; congr 1; exact Fin.ext h2
        rw [hjv] at hz ⊢
        have hz1 : z ∈ V₁ := fun h ↦ hz h
        by_cases hze : (⟨z, hz1⟩ : V₁) = aEnd
        · right; simp only [R, spliceAfter, hv₂_not, hz1, ↓reduceDIte, hze]; exact hord_prev_end.2
        · left; simp only [R, spliceAfter, hv₂_not, hz1, ↓reduceDIte]; exact (hOS'.2.2.1 ⟨z,
          hz1⟩ hze).1
      · have hjm : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hjm] at hz ⊢
        have hmem : u ⟨m - 1, by omega⟩ ∈ V₁ := hu'_end ▸ aEnd.2
        have haE : (⟨u ⟨m - 1, by omega⟩, hmem⟩ : V₁) = aEnd := Subtype.ext hu'_end.symm
        by_cases hz1 : z ∈ V₁
        · left
          simp only [R, spliceAfter, hmem, hz1, ↓reduceDIte, haE]
          exact (hOS'.2.2.1 ⟨z, hz1⟩ (fun heq ↦ hz ((congrArg Subtype.val heq).trans hu'_end))).1
        · left
          simp only [R, spliceAfter, hmem, hz1, ↓reduceDIte]; exact Or.inl hu'_end.symm
  · -- `(I3)`: consecutive outer edge property.
    intro j hj z hz1 hz2
    by_cases h1 : j + 1 ≤ m - 3
    · have hj1 := hu'_pref j (by omega)
      have hj2 := hu'_pref (j + 1) h1
      have hm1 : u ⟨j, by omega⟩ ∈ V₁ := hj1 ▸ (u' ⟨j, by omega⟩).2
      have hm2 : u ⟨j + 1, hj⟩ ∈ V₁ := hj2 ▸ (u' ⟨j + 1, by omega⟩).2
      by_cases hzV1 : z ∈ V₁
      · have h := hOS'.2.2.2.2.2 j (by omega) ⟨z, hzV1⟩
          (fun heq ↦ hz1 ((congrArg Subtype.val heq).trans hj1))
          (fun heq ↦ hz2 ((congrArg Subtype.val heq).trans hj2))
        rw [show u' ⟨j, by omega⟩ = ⟨u ⟨j, by omega⟩, hm1⟩ from Subtype.ext hj1,
          show u' ⟨j + 1, by omega⟩ = ⟨u ⟨j + 1, hj⟩, hm2⟩ from Subtype.ext hj2] at h
        rcases h with h0 | h1'
        · exact Or.inl (by simpa [R, spliceAfter, hm1, hzV1] using h0)
        · exact Or.inr (by simpa [R, spliceAfter, hm2, hzV1] using h1')
      · right
        simp only [R, spliceAfter, hm2, hzV1, ↓reduceDIte]
        by_cases hjeq : j + 1 = m - 3
        · left
          have : (⟨j + 1, by omega⟩ : Fin m') = ⟨m - 3, by omega⟩ := Fin.ext hjeq
          rw [← hj2, this]
        · right
          have hord := (hOS'.2.2.2.1 ⟨j + 1, by omega⟩ ⟨m - 3, by omega⟩ (by simp; omega)).2
          rwa [show u' ⟨j + 1, by omega⟩ = ⟨u ⟨j + 1, hj⟩, hm2⟩ from Subtype.ext hj2] at hord
    · by_cases h2 : j = m - 3
      · have hj1 : (⟨j, by omega⟩ : Fin m) = ⟨m - 3, by omega⟩ := Fin.ext h2
        have hj2 : (⟨j + 1, hj⟩ : Fin m) = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hj1] at hz1 ⊢; rw [hj2, ← hv₂] at hz2 ⊢
        have hzV1 : z ∈ V₁ := fun h ↦ hz2 h
        have hpmem : u ⟨m - 3, by omega⟩ ∈ V₁ := hu'_pref (m - 3) le_rfl ▸ aPrev.2
        have haP : (⟨u ⟨m - 3, by omega⟩, hpmem⟩ : V₁) = aPrev :=
          Subtype.ext (hu'_pref (m - 3) le_rfl).symm
        rcases hOS'.2.2.2.2.1 ⟨m - 3, by omega⟩ ⟨z, hzV1⟩
            (fun heq ↦ hz1 ((congrArg Subtype.val heq).trans (hu'_pref (m - 3) le_rfl))) with
            h0 | h1'
        · exact Or.inl (by simpa [R, spliceAfter, hpmem, hzV1, haP] using h0)
        · exact Or.inr (by simpa [R, spliceAfter, hv₂_not, hzV1] using h1')
      · have hj1 : (⟨j, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have hj2 : (⟨j + 1, hj⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hj1, ← hv₂] at hz1 ⊢; rw [hj2] at hz2 ⊢
        have hzV1 : z ∈ V₁ := fun h ↦ hz1 h
        left
        simp only [R, spliceAfter, hv₂_not, hzV1, ↓reduceDIte]
        exact (hOS'.2.2.1 ⟨z, hzV1⟩ (fun heq ↦ hz2 ((congrArg Subtype.val heq).trans hu'_end))).1

/-- Extract the underlying Schnyder `3`-orders from an outer-compatible tuple. -/
theorem IsOuterSchnyder.isSchnyderOrders {V : Type*} {G : SimpleGraph V} {m : ℕ} {hm : 3 ≤ m}
    {u : Fin m → V} {R : Fin 3 → V → V → Prop} (h : IsOuterSchnyder G hm u R) :
    IsSchnyderOrders G R := h.1

/-- The outer-cycle vertex enumeration `u` of an outer-compatible tuple is injective. -/
theorem IsOuterSchnyder.outer_injective {V : Type*} {G : SimpleGraph V} {m : ℕ} {hm : 3 ≤ m}
    {u : Fin m → V} {R : Fin 3 → V → V → Prop} (h : IsOuterSchnyder G hm u R) :
    Function.Injective u := fun i j hij ↦ by
  by_contra hne
  have := h.1.isStrictTotalOrder 0
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact irrefl_of (R 0) (u i) (hij ▸ (h.2.2.2.1 i j hlt).1)
  · exact irrefl_of (R 0) (u j) (hij.symm ▸ (h.2.2.2.1 j i hgt).1)

end SchnyderSplice

end Papers.arxiv_1804_07143

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomek Bartoszynski, Saharon Shelah, "A note
   on small sets of reals", arXiv:1805.02703v1, https://arxiv.org/abs/1805.02703v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1805_02703.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset

/-!
# Probabilistic Hitting Lemma for Balanced Coordinate Splits

Formalizes the probabilistic combinatorial core of Bartoszyński and Shelah, *"A note on small sets
of reals"* (`arXiv:1805.02703v1`, Section 3): for every target density $\varepsilon > 0$ and ratio
$c > 0$, sufficiently large finite binary cubes $2^S$ admit subsets $A \subseteq 2^S$ of relative
density $|A| / 2^{|S|} < \varepsilon$ that meet every product $B_0 \times B_1$ across every split
$S = u \sqcup (S \setminus u)$ with $c|S| \le |u| \le (1 - c)|S|$ and $|B_0|/2^{|u|} \ge 1/2$,
$|B_1|/2^{|S \setminus u|} \ge 1/2$. We also establish the uniform quantitative instantiation at
density $\varepsilon_m = 1 / m^2$, block size $|S| \ge 2m + 1$, and split ratio $[1/5, 4/5]$
(valid for all $m \ge 140$).

## Main declarations

- `Papers.arxiv_1805_02703.HitsSplitsInRatio`: predicate asserting that `A : Finset (∀ _ : S,
  Bool)` meets every half-dense product `B₀ × B₁` across splits `u ⊆ S` with
  `c * |S| ≤ |u| ≤ (1 - c) * |S|`.
- `Papers.arxiv_1805_02703.HitsSplitsInRatio.exists_mem_of_disjoint_cover`,
  `Papers.arxiv_1805_02703.HitsSplitsInRatio.exists_mem_of_eq_union`: direct elimination across
  disjoint decompositions `S ⊆ U₀ ∪ U₁` or `S = U₀ ∪ U₁` with `U₀, U₁ ⊆ S`.
- `Papers.arxiv_1805_02703.equivBlockFinset`,
  `Papers.arxiv_1805_02703.HitsSplitsInRatio.equiv`: transport of block families and balanced
  hitting along a coordinate bijection `↥S ≃ ↥T`.
- `Papers.arxiv_1805_02703.exists_hitting_finset_prob`: probabilistic hitting lemma on
  `Fin n → Bool` for ratio `[1/4, 3/4]`.
- `Papers.arxiv_1805_02703.exists_hitting_finset_general_ratio`: generalization to arbitrary
  positive split ratios `c > 0` on finite coordinate blocks `S : Finset ℕ`.
- `Papers.arxiv_1805_02703.exists_hitting_finset_inv_sq_one_fifth_of_ge`,
  `Papers.arxiv_1805_02703.exists_hitting_finset_inv_sq_one_fifth`,
  `Papers.arxiv_1805_02703.exists_hitting_finset_inv_sq_one_fourth`: quantitative asymptotic
  instantiation with density `< 1 / m^2` on blocks of size `≥ 2m + 1`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1805.02703v1`, Section 3):
- Lemma 12 and its independent Bernoulli proof (`main.tex:539-588`):
  `exists_hitting_finset_prob`, `exists_hitting_finset_prob_general_ratio`,
  `exists_hitting_finset_general_ratio`.
- Quantitative selection of $J^0_n, J^1_n$ for $\varepsilon_n = 1/n^2$ and $n \ge 140$
  (`main.tex:606-610`): `exists_hitting_finset_inv_sq_one_fifth_of_ge`,
  `exists_hitting_finset_inv_sq_one_fifth`, `exists_hitting_finset_inv_sq_one_fourth`.
-/

public section

namespace Papers.arxiv_1805_02703

/-! ### Balanced-split hitting predicate and block transport API -/

/-- A family `A : Finset (∀ _ : S, Bool)` on a finite coordinate block `S : Finset ℕ` hits all
half-dense product families in split ratio `[c, 1 - c]`: for every subblock `u ⊆ S` with
`c * |S| ≤ |u| ≤ (1 - c) * |S|` and every `B₀ ⊆ 2^u` and `B₁ ⊆ 2^{S \ u}` of relative sizes at
least `1 / 2`, some `s ∈ A` restricts into `B₀` on `u` and into `B₁` on `S \ u`. -/
@[expose] def HitsSplitsInRatio (c : ℝ) (S : Finset ℕ) (A : Finset (∀ _ : S, Bool)) : Prop :=
  ∀ (u : Finset ℕ) (hu : u ⊆ S)
    (B₀ : Finset (∀ _ : u, Bool)) (B₁ : Finset (∀ _ : ↥(S \ u), Bool)),
    c * (S.card : ℝ) ≤ (u.card : ℝ) →
    (u.card : ℝ) ≤ (1 - c) * (S.card : ℝ) →
    (1 : ℝ) / 2 ≤ (B₀.card : ℝ) / (2 : ℝ) ^ u.card →
    (1 : ℝ) / 2 ≤ (B₁.card : ℝ) / (2 : ℝ) ^ (S \ u).card →
    ∃ s ∈ A, restrictBlock hu s ∈ B₀ ∧ restrictBlock Finset.sdiff_subset s ∈ B₁

lemma hitsSplitsInRatio_def (c : ℝ) (S : Finset ℕ) (A : Finset (∀ _ : S, Bool)) :
    HitsSplitsInRatio c S A =
      (∀ (u : Finset ℕ) (hu : u ⊆ S)
        (B₀ : Finset (∀ _ : u, Bool)) (B₁ : Finset (∀ _ : ↥(S \ u), Bool)),
        c * (S.card : ℝ) ≤ (u.card : ℝ) →
        (u.card : ℝ) ≤ (1 - c) * (S.card : ℝ) →
        (1 : ℝ) / 2 ≤ (B₀.card : ℝ) / (2 : ℝ) ^ u.card →
        (1 : ℝ) / 2 ≤ (B₁.card : ℝ) / (2 : ℝ) ^ (S \ u).card →
        ∃ s ∈ A, restrictBlock hu s ∈ B₀ ∧ restrictBlock Finset.sdiff_subset s ∈ B₁) := rfl

@[simp, grind =]
theorem hitsSplitsInRatio_iff {c : ℝ} {S : Finset ℕ} {A : Finset (∀ _ : S, Bool)} :
    HitsSplitsInRatio c S A ↔
      ∀ (u : Finset ℕ) (hu : u ⊆ S)
        (B₀ : Finset (∀ _ : u, Bool)) (B₁ : Finset (∀ _ : ↥(S \ u), Bool)),
        c * (S.card : ℝ) ≤ (u.card : ℝ) →
        (u.card : ℝ) ≤ (1 - c) * (S.card : ℝ) →
        (1 : ℝ) / 2 ≤ (B₀.card : ℝ) / (2 : ℝ) ^ u.card →
        (1 : ℝ) / 2 ≤ (B₁.card : ℝ) / (2 : ℝ) ^ (S \ u).card →
        ∃ s ∈ A, restrictBlock hu s ∈ B₀ ∧ restrictBlock Finset.sdiff_subset s ∈ B₁ := Iff.rfl

/-- Increasing the lower ratio threshold `c₁ ≤ c₂` shrinks the interval `[c, 1 - c]` and therefore
preserves `HitsSplitsInRatio`. -/
theorem HitsSplitsInRatio.mono_ratio {c₁ c₂ : ℝ} {S : Finset ℕ} {A : Finset (∀ _ : S, Bool)}
    (hc : c₁ ≤ c₂) (hA : HitsSplitsInRatio c₁ S A) : HitsSplitsInRatio c₂ S A := by
  intro u hu B₀ B₁ hlo hhi hB₀ hB₁
  have hScard : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  exact hA u hu B₀ B₁
    (le_trans (mul_le_mul_of_nonneg_right hc hScard) hlo)
    (le_trans hhi (mul_le_mul_of_nonneg_right (by linarith) hScard))
    hB₀ hB₁

/-- Enlarging `A₁ ⊆ A₂` preserves `HitsSplitsInRatio`. -/
theorem HitsSplitsInRatio.mono_finset {c : ℝ} {S : Finset ℕ}
    {A₁ A₂ : Finset (∀ _ : S, Bool)} (hsub : A₁ ⊆ A₂) (hA : HitsSplitsInRatio c S A₁) :
    HitsSplitsInRatio c S A₂ := by
  intro u hu B₀ B₁ hlo hhi hB₀ hB₁
  obtain ⟨s, hs, hs₀, hs₁⟩ := hA u hu B₀ B₁ hlo hhi hB₀ hB₁
  exact ⟨s, hsub hs, hs₀, hs₁⟩

private lemma restrictBlock_mem_castBlockFinset {A₁ A₂ B : Finset ℕ} (h : A₁ = A₂)
    (h₁ : A₁ ⊆ B) (h₂ : A₂ ⊆ B) (J : Finset (∀ _ : A₁, Bool)) (s : ∀ _ : B, Bool) :
    restrictBlock h₂ s ∈ castBlockFinset h J ↔ restrictBlock h₁ s ∈ J := by
  subst h; rfl

/-- Elimination of `HitsSplitsInRatio` across a disjoint cover `S ⊆ U₀ ∪ U₁` with `U₀ ⊆ S` and
`U₁ ⊆ S`, avoiding manual rewriting between `U₁` and `S \ U₀`. -/
theorem HitsSplitsInRatio.exists_mem_of_disjoint_cover {c : ℝ} {S U₀ U₁ : Finset ℕ}
    {A : Finset (∀ _ : S, Bool)} (hA : HitsSplitsInRatio c S A)
    (h₀ : U₀ ⊆ S) (h₁ : U₁ ⊆ S) (hcover : S ⊆ U₀ ∪ U₁) (hd : Disjoint U₀ U₁)
    (B₀ : Finset (∀ _ : U₀, Bool)) (B₁ : Finset (∀ _ : U₁, Bool))
    (hlo : c * (S.card : ℝ) ≤ (U₀.card : ℝ))
    (hhi : (U₀.card : ℝ) ≤ (1 - c) * (S.card : ℝ))
    (hB₀ : (1 : ℝ) / 2 ≤ (B₀.card : ℝ) / (2 : ℝ) ^ U₀.card)
    (hB₁ : (1 : ℝ) / 2 ≤ (B₁.card : ℝ) / (2 : ℝ) ^ U₁.card) :
    ∃ s ∈ A, restrictBlock h₀ s ∈ B₀ ∧ restrictBlock h₁ s ∈ B₁ := by
  have heq : U₁ = S \ U₀ := by
    ext x
    simp only [Finset.mem_sdiff]
    refine ⟨fun hx ↦ ⟨h₁ hx, Finset.disjoint_right.mp hd hx⟩, fun ⟨hxS, hx₀⟩ ↦ ?_⟩
    rcases Finset.mem_union.mp (hcover hxS) with h | h
    · exact absurd h hx₀
    · exact h
  have hB₁' :
      (1 : ℝ) / 2 ≤ ((castBlockFinset heq B₁).card : ℝ) / (2 : ℝ) ^ (S \ U₀).card := by
    rw [card_castBlockFinset, ← heq]
    exact hB₁
  obtain ⟨s, hs, hs₀, hs₁⟩ := hA U₀ h₀ B₀ (castBlockFinset heq B₁) hlo hhi hB₀ hB₁'
  rw [restrictBlock_mem_castBlockFinset heq h₁ Finset.sdiff_subset] at hs₁
  exact ⟨s, hs, hs₀, hs₁⟩

/-- Elimination of `HitsSplitsInRatio` across an exact disjoint union `S = U₀ ∪ U₁`. -/
theorem HitsSplitsInRatio.exists_mem_of_eq_union {c : ℝ} {S U₀ U₁ : Finset ℕ}
    {A : Finset (∀ _ : S, Bool)} (hA : HitsSplitsInRatio c S A)
    (hU : S = U₀ ∪ U₁) (hd : Disjoint U₀ U₁)
    (B₀ : Finset (∀ _ : U₀, Bool)) (B₁ : Finset (∀ _ : U₁, Bool))
    (hlo : c * (S.card : ℝ) ≤ (U₀.card : ℝ))
    (hhi : (U₀.card : ℝ) ≤ (1 - c) * (S.card : ℝ))
    (hB₀ : (1 : ℝ) / 2 ≤ (B₀.card : ℝ) / (2 : ℝ) ^ U₀.card)
    (hB₁ : (1 : ℝ) / 2 ≤ (B₁.card : ℝ) / (2 : ℝ) ^ U₁.card) :
    ∃ s ∈ A,
      restrictBlock (hU ▸ Finset.subset_union_left) s ∈ B₀ ∧
      restrictBlock (hU ▸ Finset.subset_union_right) s ∈ B₁ :=
  hA.exists_mem_of_disjoint_cover
    (hU ▸ Finset.subset_union_left)
    (hU ▸ Finset.subset_union_right)
    (hU ▸ Finset.Subset.refl _) hd B₀ B₁ hlo hhi hB₀ hB₁

/-- Transport a family of assignments `A : Finset (∀ _ : S, Bool)` along a bijection `e : ↥S ≃ ↥T`
between finite coordinate blocks. -/
@[expose] def equivBlockFinset {S T : Finset ℕ} (e : ↥S ≃ ↥T) (A : Finset (∀ _ : S, Bool)) :
    Finset (∀ _ : T, Bool) :=
  A.map (Equiv.arrowCongr e (Equiv.refl Bool)).toEmbedding

lemma equivBlockFinset_def {S T : Finset ℕ} (e : ↥S ≃ ↥T) (A : Finset (∀ _ : S, Bool)) :
    equivBlockFinset e A = A.map (Equiv.arrowCongr e (Equiv.refl Bool)).toEmbedding := rfl

@[simp]
theorem card_equivBlockFinset {S T : Finset ℕ} (e : ↥S ≃ ↥T) (A : Finset (∀ _ : S, Bool)) :
    (equivBlockFinset e A).card = A.card :=
  Finset.card_map _

@[simp]
theorem mem_equivBlockFinset_iff {S T : Finset ℕ} (e : ↥S ≃ ↥T) {A : Finset (∀ _ : S, Bool)}
    {t : ∀ _ : T, Bool} :
    t ∈ equivBlockFinset e A ↔ (fun i : S ↦ t (e i)) ∈ A := by
  rw [equivBlockFinset_def, Finset.mem_map_equiv]
  rfl

/-- `HitsSplitsInRatio` is invariant under coordinate bijections `e : ↥S ≃ ↥T`. -/
theorem HitsSplitsInRatio.equiv {c : ℝ} {S T : Finset ℕ} (e : ↥S ≃ ↥T)
    {A : Finset (∀ _ : S, Bool)} (hA : HitsSplitsInRatio c S A) :
    HitsSplitsInRatio c T (equivBlockFinset e A) := by
  have hST_card : S.card = T.card := by
    simpa [Fintype.card_coe] using Fintype.card_congr e
  intro v hv B₀ B₁ hlo hhi hB₀ hB₁
  let u : Finset ℕ := S.filter fun x ↦ ∃ hx : x ∈ S, (e ⟨x, hx⟩).1 ∈ v
  have hu : u ⊆ S := Finset.filter_subset _ _
  let e₀ : ↥u ≃ ↥v :=
    { toFun := fun i ↦
        ⟨(e ⟨i.1, hu i.2⟩).1, by
          obtain ⟨_, hx, hmem⟩ := Finset.mem_filter.mp i.2
          exact hmem⟩
      invFun := fun j ↦
        ⟨(e.symm ⟨j.1, hv j.2⟩).1, by
          refine Finset.mem_filter.mpr ⟨(e.symm ⟨j.1, hv j.2⟩).2, (e.symm ⟨j.1, hv j.2⟩).2, ?_⟩
          simp [j.2]⟩
      left_inv := fun i ↦ by ext; simp
      right_inv := fun j ↦ by ext; simp }
  let e₁ : ↥(S \ u) ≃ ↥(T \ v) :=
    { toFun := fun i ↦
        ⟨(e ⟨i.1, Finset.sdiff_subset i.2⟩).1, by
          obtain ⟨hiS, hnot⟩ := Finset.mem_sdiff.mp i.2
          refine Finset.mem_sdiff.mpr ⟨(e ⟨i.1, hiS⟩).2, fun hmem ↦ hnot ?_⟩
          exact Finset.mem_filter.mpr ⟨hiS, hiS, hmem⟩⟩
      invFun := fun j ↦
        ⟨(e.symm ⟨j.1, Finset.sdiff_subset j.2⟩).1, by
          obtain ⟨hjT, hnot⟩ := Finset.mem_sdiff.mp j.2
          refine Finset.mem_sdiff.mpr ⟨(e.symm ⟨j.1, hjT⟩).2, fun hmem ↦ hnot ?_⟩
          obtain ⟨_, hx, hxv⟩ := Finset.mem_filter.mp hmem
          have heq : e ⟨(e.symm ⟨j.1, hjT⟩).1, hx⟩ = ⟨j.1, hjT⟩ := e.apply_symm_apply _
          simpa [heq] using hxv⟩
      left_inv := fun i ↦ by ext; simp
      right_inv := fun j ↦ by ext; simp }
  have hu_card : u.card = v.card := by simpa [Fintype.card_coe] using Fintype.card_congr e₀
  have hsdiff_card : (S \ u).card = (T \ v).card := by
    simpa [Fintype.card_coe] using Fintype.card_congr e₁
  let B₀' := equivBlockFinset e₀.symm B₀
  let B₁' := equivBlockFinset e₁.symm B₁
  have hlo' : c * (S.card : ℝ) ≤ (u.card : ℝ) := by rwa [hST_card, hu_card]
  have hhi' : (u.card : ℝ) ≤ (1 - c) * (S.card : ℝ) := by rwa [hST_card, hu_card]
  have hB₀' : (1 : ℝ) / 2 ≤ (B₀'.card : ℝ) / (2 : ℝ) ^ u.card := by
    simpa [B₀', hu_card] using hB₀
  have hB₁' : (1 : ℝ) / 2 ≤ (B₁'.card : ℝ) / (2 : ℝ) ^ (S \ u).card := by
    simpa [B₁', hsdiff_card] using hB₁
  obtain ⟨s, hs, hs₀, hs₁⟩ := hA u hu B₀' B₁' hlo' hhi' hB₀' hB₁'
  refine ⟨fun j ↦ s (e.symm j), ?_, ?_, ?_⟩
  · rw [mem_equivBlockFinset_iff]
    simpa using hs
  · rw [mem_equivBlockFinset_iff] at hs₀
    convert hs₀ using 1
    funext j
    simp [e₀, restrictBlock_apply]
  · rw [mem_equivBlockFinset_iff] at hs₁
    convert hs₁ using 1
    funext j
    simp [e₁, restrictBlock_apply]

/-! ### Independent Bernoulli distribution over finite subset spaces -/

private def bernoulliSubsetWeight {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) (A : Finset α) : ℝ :=
  p ^ A.card * (1 - p) ^ (Aᶜ : Finset α).card

private lemma bernoulliSubsetWeight_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (A : Finset α) :
    0 ≤ bernoulliSubsetWeight p A := by
  have h1 : 0 ≤ 1 - p := by linarith
  unfold bernoulliSubsetWeight
  positivity

private lemma bernoulliSubsetWeight_eq_prod {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) (A : Finset α) :
    bernoulliSubsetWeight p A = (∏ _a ∈ A, p) * (∏ _a ∈ Aᶜ, (1 - p)) := by
  simp [bernoulliSubsetWeight, Finset.prod_const]

private lemma sum_bernoulliSubsetWeight {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) :
    ∑ A : Finset α, bernoulliSubsetWeight p A = 1 := by
  simp_rw [bernoulliSubsetWeight_eq_prod, ← Fintype.prod_add]
  simp

private lemma sum_bernoulliSubsetWeight_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) (S : Finset α) :
    ∑ A ∈ Finset.univ.filter (fun A : Finset α ↦ Disjoint A S),
      bernoulliSubsetWeight p A = (1 - p) ^ S.card := by
  let f : α → ℝ := fun a ↦ if a ∈ S then 0 else p
  let g : α → ℝ := fun _ ↦ 1 - p
  have hterm : ∀ A : Finset α,
      (if Disjoint A S then bernoulliSubsetWeight p A else 0) =
        (∏ a ∈ A, f a) * (∏ a ∈ Aᶜ, g a) := fun A ↦ by
    by_cases hdisj : Disjoint A S
    · rw [ite_eq_left hdisj, bernoulliSubsetWeight_eq_prod]
      congr 1
      refine Finset.prod_congr rfl fun a ha ↦ ?_
      simp [f, Finset.disjoint_left.mp hdisj ha]
    · rw [ite_eq_right hdisj]
      obtain ⟨a, haA, haS⟩ := Finset.not_disjoint_iff.mp hdisj
      have hzero : ∏ x ∈ A, f x = 0 := Finset.prod_eq_zero haA (by simp [f, haS])
      rw [hzero, zero_mul]
  rw [Finset.sum_filter]
  simp_rw [hterm, ← Fintype.prod_add]
  have hfg : ∀ a : α, f a + g a = if a ∈ S then 1 - p else 1 := fun a ↦ by
    by_cases ha : a ∈ S <;> simp [f, g, ha]
  simp_rw [hfg]
  simp [Finset.prod_const]

private def coordDev {α : Type*} [DecidableEq α] (p : ℝ) (a : α) (A : Finset α) : ℝ :=
  (if a ∈ A then 1 else 0) - p

private lemma prod_coordDev_factor {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) (a : α) (A : Finset α) :
    (∏ c ∈ A, (if c = a then 1 - p else 1)) * (∏ c ∈ Aᶜ, (if c = a then -p else 1)) =
      coordDev p a A := by
  by_cases ha : a ∈ A
  · have hnot : a ∉ (Aᶜ : Finset α) := Finset.notMem_compl.mpr ha
    have h₁ : (∏ c ∈ A, (if c = a then 1 - p else 1)) = 1 - p := by
      simp [ha]
    have h₂ : (∏ c ∈ Aᶜ, (if c = a then -p else 1)) = 1 :=
      Finset.prod_eq_one fun c hc ↦ ite_eq_right fun (hca : c = a) ↦ hnot (hca ▸ hc)
    rw [h₁, h₂, mul_one, coordDev, ite_eq_left ha]
  · have hmem : a ∈ (Aᶜ : Finset α) := Finset.mem_compl.mpr ha
    have h₁ : (∏ c ∈ A, (if c = a then 1 - p else 1)) = 1 :=
      Finset.prod_eq_one fun c hc ↦ ite_eq_right fun (hca : c = a) ↦ ha (hca ▸ hc)
    have h₂ : (∏ c ∈ Aᶜ, (if c = a then -p else 1)) = -p := by
      simp [hmem]
    rw [h₁, h₂, one_mul, coordDev, ite_eq_right ha]
    ring

private lemma sum_bernoulliSubsetWeight_mul_coordDev_mul {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) (a b : α) :
    ∑ A : Finset α, bernoulliSubsetWeight p A * (coordDev p a A * coordDev p b A) =
      if a = b then p * (1 - p) else 0 := by
  let u : α → ℝ := fun c ↦
    p * ((if c = a then 1 - p else 1) * (if c = b then 1 - p else 1))
  let v : α → ℝ := fun c ↦
    (1 - p) * ((if c = a then -p else 1) * (if c = b then -p else 1))
  have hterm : ∀ A : Finset α,
      bernoulliSubsetWeight p A * (coordDev p a A * coordDev p b A) =
        (∏ c ∈ A, u c) * (∏ c ∈ Aᶜ, v c) := fun A ↦ by
    simp only [u, v, Finset.prod_mul_distrib, bernoulliSubsetWeight_eq_prod,
      ← prod_coordDev_factor p a A, ← prod_coordDev_factor p b A]
    ring
  simp_rw [hterm, ← Fintype.prod_add]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl]
    have hfac : ∀ c : α, u c + v c = if c = a then p * (1 - p) else 1 := fun c ↦ by
      by_cases hca : c = a
      · simp [u, v, hca]; ring
      · simp [u, v, hca]
    simp_rw [hfac]
    simp
  · rw [ite_eq_right hab]
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    simp [u, v, hab]
    ring

private lemma sum_bernoulliSubsetWeight_centered_sq {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) :
    ∑ A : Finset α, bernoulliSubsetWeight p A * ((A.card : ℝ) - (Fintype.card α : ℝ) * p) ^ 2 =
      (Fintype.card α : ℝ) * p * (1 - p) := by
  have hsum_dev : ∀ A : Finset α,
      (A.card : ℝ) - (Fintype.card α : ℝ) * p = ∑ a : α, coordDev p a A := fun A ↦ by
    simp [coordDev, Finset.sum_sub_distrib, Finset.sum_const]
  have hsq : ∀ A : Finset α,
      bernoulliSubsetWeight p A * ((A.card : ℝ) - (Fintype.card α : ℝ) * p) ^ 2 =
        ∑ a : α, ∑ b : α, bernoulliSubsetWeight p A * (coordDev p a A * coordDev p b A) :=
    fun A ↦ by
      rw [hsum_dev A, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset α))),
    sum_bernoulliSubsetWeight_mul_coordDev_mul]
  simp [Finset.sum_const, mul_assoc]

private lemma sum_bernoulliSubsetWeight_card_ge_le {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] {ε : ℝ} (hε : 0 < ε) :
    let p := min (ε / 2) (1 / 2)
    ∑ A ∈ Finset.univ.filter (fun A : Finset α ↦ ε ≤ (A.card : ℝ) / (Fintype.card α : ℝ)),
      bernoulliSubsetWeight p A ≤ 1 / ((Fintype.card α : ℝ) * p) := by
  intro p
  have hp_pos : 0 < p := lt_min (half_pos hε) (by positivity)
  have hp_le_half : p ≤ 1 / 2 := min_le_right _ _
  have hp_le_eps : p ≤ ε / 2 := min_le_left _ _
  have hp₀ : 0 ≤ p := hp_pos.le
  have hp₁ : p ≤ 1 := by linarith
  set N : ℝ := (Fintype.card α : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hNp_pos : 0 < N * p := mul_pos hN_pos hp_pos
  let bad := Finset.univ.filter (fun A : Finset α ↦ ε ≤ (A.card : ℝ) / N)
  have hcheb :
      (N * p) ^ 2 * (∑ A ∈ bad, bernoulliSubsetWeight p A) ≤ N * p * (1 - p) := by
    calc (N * p) ^ 2 * (∑ A ∈ bad, bernoulliSubsetWeight p A)
        = ∑ A ∈ bad, bernoulliSubsetWeight p A * (N * p) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun A _ ↦ mul_comm _ _
      _ ≤ ∑ A ∈ bad, bernoulliSubsetWeight p A * ((A.card : ℝ) - N * p) ^ 2 := by
            refine Finset.sum_le_sum fun A hA ↦ ?_
            have hAε : ε ≤ (A.card : ℝ) / N := (Finset.mem_filter.mp hA).2
            have hAN : N * ε ≤ (A.card : ℝ) := by
              have := mul_le_mul_of_nonneg_left hAε hN_pos.le
              rwa [mul_div_cancel₀ _ hN_pos.ne'] at this
            have hdev : N * p ≤ (A.card : ℝ) - N * p := by nlinarith
            refine mul_le_mul_of_nonneg_left ?_ (bernoulliSubsetWeight_nonneg hp₀ hp₁ A)
            nlinarith
      _ ≤ ∑ A : Finset α, bernoulliSubsetWeight p A * ((A.card : ℝ) - N * p) ^ 2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun A _ _ ↦ ?_
            exact mul_nonneg (bernoulliSubsetWeight_nonneg hp₀ hp₁ A) (sq_nonneg _)
      _ = N * p * (1 - p) := sum_bernoulliSubsetWeight_centered_sq p
  rw [le_div_iff₀ hNp_pos]
  have h1p : 1 - p ≤ 1 := by linarith
  nlinarith

private lemma sum_union_le_of_nonneg {β : Type*} [DecidableEq β] {w : β → ℝ}
    (hw : ∀ x, 0 ≤ w x) (s t : Finset β) :
    ∑ x ∈ s ∪ t, w x ≤ ∑ x ∈ s, w x + ∑ x ∈ t, w x := by
  have hdisj : Disjoint s (t \ s) := Finset.disjoint_sdiff
  have hunion : s ∪ t = s ∪ (t \ s) := (Finset.union_sdiff_self_eq_union).symm
  rw [hunion, Finset.sum_union hdisj]
  have hsub : ∑ x ∈ t \ s, w x ≤ ∑ x ∈ t, w x :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x _ _ ↦ hw x
  linarith

private lemma sum_biUnion_le_of_nonneg {ι β : Type*} [DecidableEq β]
    {w : β → ℝ} (hw : ∀ x, 0 ≤ w x) (s : Finset ι) (t : ι → Finset β) :
    ∑ x ∈ s.biUnion t, w x ≤ ∑ i ∈ s, ∑ x ∈ t i, w x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion := sum_union_le_of_nonneg hw (t a) (s.biUnion t)
    linarith

/-! ### Master threshold lemma on `Fin n → Bool` and transfer to `Finset ℕ` -/

private def prodFinBlock {n : ℕ} (u : Finset (Fin n))
    (B₀ : Finset (∀ _ : u, Bool)) (B₁ : Finset (∀ _ : ↥(uᶜ), Bool)) :
    Finset (Fin n → Bool) :=
  Finset.univ.filter fun s : Fin n → Bool ↦
    (fun i : u ↦ s i.1) ∈ B₀ ∧ (fun i : ↥(uᶜ) ↦ s i.1) ∈ B₁

private lemma card_prodFinBlock {n : ℕ} (u : Finset (Fin n))
    (B₀ : Finset (∀ _ : u, Bool)) (B₁ : Finset (∀ _ : ↥(uᶜ), Bool)) :
    (prodFinBlock u B₀ B₁).card = B₀.card * B₁.card := by
  let e : (Fin n → Bool) ≃ (∀ _ : u, Bool) × (∀ _ : ↥(uᶜ), Bool) :=
    { toFun := fun s ↦ (fun i ↦ s i.1, fun j ↦ s j.1)
      invFun := fun P k ↦
        if hk : k ∈ u then P.1 ⟨k, hk⟩ else P.2 ⟨k, Finset.mem_compl.mpr hk⟩
      left_inv := fun s ↦ by
        funext k
        by_cases hk : k ∈ u <;> simp [hk]
      right_inv := fun P ↦ by
        ext i
        · simp [i.2]
        · simp [Finset.mem_compl.mp i.2] }
  have hbij : (prodFinBlock u B₀ B₁).card = (B₀ ×ˢ B₁).card := by
    refine Finset.card_bij (fun s _ ↦ e s) ?_ ?_ ?_
    · intro s hs
      obtain ⟨h₀, h₁⟩ := (Finset.mem_filter.mp hs).2
      exact Finset.mem_product.mpr ⟨h₀, h₁⟩
    · intro s₁ _ s₂ _ h
      exact e.injective h
    · intro P hP
      obtain ⟨h₀, h₁⟩ := Finset.mem_product.mp hP
      refine ⟨e.symm P, ?_, e.apply_symm_apply P⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · convert h₀ using 1
        funext i
        simp [e, i.2]
      · convert h₁ using 1
        funext j
        simp [e, Finset.mem_compl.mp j.2]
  rw [hbij, Finset.card_product]

private lemma two_pow_sub_two_le_card_prodFinBlock {n K : ℕ} (hKn : K < n)
    {u : Finset (Fin n)} (hu : u.card ≤ K) (huc : (uᶜ : Finset (Fin n)).card ≤ K)
    {B₀ : Finset (∀ _ : u, Bool)} {B₁ : Finset (∀ _ : ↥(uᶜ), Bool)}
    (hB₀ : (1 : ℝ) / 2 ≤ (B₀.card : ℝ) / (2 : ℝ) ^ u.card)
    (hB₁ : (1 : ℝ) / 2 ≤ (B₁.card : ℝ) / (2 : ℝ) ^ (uᶜ : Finset (Fin n)).card) :
    2 ^ (n - 2) ≤ (prodFinBlock u B₀ B₁).card := by
  have hsum : (uᶜ : Finset (Fin n)).card + u.card = n := by simp
  have hu_pos : 1 ≤ u.card := by omega
  have huc_pos : 1 ≤ (uᶜ : Finset (Fin n)).card := by omega
  have hB₀_nat : 2 ^ (u.card - 1) ≤ B₀.card := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ u.card := by positivity
    have hmul := mul_le_mul_of_nonneg_right hB₀ hpow_pos.le
    rw [div_mul_cancel₀ _ hpow_pos.ne'] at hmul
    have hexp : (1 : ℝ) / 2 * (2 : ℝ) ^ u.card = (2 : ℝ) ^ (u.card - 1) := by
      conv_lhs => rhs; rw [show u.card = u.card - 1 + 1 by omega, pow_succ]
      ring
    rw [hexp] at hmul
    exact_mod_cast hmul
  have hB₁_nat : 2 ^ ((uᶜ : Finset (Fin n)).card - 1) ≤ B₁.card := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (uᶜ : Finset (Fin n)).card := by positivity
    have hmul := mul_le_mul_of_nonneg_right hB₁ hpow_pos.le
    rw [div_mul_cancel₀ _ hpow_pos.ne'] at hmul
    have hexp :
        (1 : ℝ) / 2 * (2 : ℝ) ^ (uᶜ : Finset (Fin n)).card =
          (2 : ℝ) ^ ((uᶜ : Finset (Fin n)).card - 1) := by
      conv_lhs =>
        rhs
        rw [show (uᶜ : Finset (Fin n)).card = (uᶜ : Finset (Fin n)).card - 1 + 1 by omega,
          pow_succ]
      ring
    rw [hexp] at hmul
    exact_mod_cast hmul
  rw [card_prodFinBlock]
  calc 2 ^ (n - 2)
      = 2 ^ ((u.card - 1) + ((uᶜ : Finset (Fin n)).card - 1)) := by
          congr 1; omega
    _ = 2 ^ (u.card - 1) * 2 ^ ((uᶜ : Finset (Fin n)).card - 1) := pow_add _ _ _
    _ ≤ B₀.card * B₁.card := Nat.mul_le_mul hB₀_nat hB₁_nat

private lemma one_sub_pow_le_exp_neg {p : ℝ} (hp₁ : p ≤ 1) (M : ℕ) :
    (1 - p) ^ M ≤ Real.exp (-p * (M : ℝ)) := by
  have h1p : 0 ≤ 1 - p := by linarith
  calc (1 - p) ^ M
      ≤ (Real.exp (-p)) ^ M := pow_le_pow_left₀ h1p (Real.one_sub_le_exp_neg p) M
    _ = Real.exp (M • (-p)) := (Real.exp_nsmul (-p) M).symm
    _ = Real.exp (-p * (M : ℝ)) := by rw [nsmul_eq_mul]; ring_nf

private lemma card_finset_pair_le {n K : ℕ} {u : Finset (Fin n)}
    (hu : u.card ≤ K) (huc : (uᶜ : Finset (Fin n)).card ≤ K) :
    Fintype.card (Finset (∀ _ : u, Bool) × Finset (∀ _ : ↥(uᶜ), Bool)) ≤
      2 ^ (2 ^ (K + 1)) := by
  rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_finset,
    Fintype.card_pi, Fintype.card_pi]
  simp only [Finset.prod_const, Fintype.card_bool, Finset.card_univ, Fintype.card_coe, ← pow_add]
  refine Nat.pow_le_pow_right (by omega) ?_
  have h1 : 2 ^ u.card ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hu
  have h2 : 2 ^ (uᶜ : Finset (Fin n)).card ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) huc
  calc 2 ^ u.card + 2 ^ (uᶜ : Finset (Fin n)).card
      ≤ 2 ^ K + 2 ^ K := add_le_add h1 h2
    _ = 2 ^ (K + 1) := by rw [pow_succ]; omega

private lemma exists_hitting_fin_of_threshold {n K : ℕ} {ε : ℝ} (hε : 0 < ε) (hKn : K < n)
    (hthresh :
      let p := min (ε / 2) (1 / 2)
      1 / ((2 : ℝ) ^ n * p) +
        (2 : ℝ) ^ (n + 2 ^ (K + 1)) * Real.exp (-p * (2 : ℝ) ^ (n - 2)) < 1) :
    ∃ A : Finset (Fin n → Bool),
      (A.card : ℝ) / (2 : ℝ) ^ n < ε ∧
      ∀ (u : Finset (Fin n)) (B₀ : Finset (∀ _ : u, Bool))
        (B₁ : Finset (∀ _ : ↥(uᶜ), Bool)),
        u.card ≤ K →
        (uᶜ : Finset (Fin n)).card ≤ K →
        (1 : ℝ) / 2 ≤ (B₀.card : ℝ) / (2 : ℝ) ^ u.card →
        (1 : ℝ) / 2 ≤ (B₁.card : ℝ) / (2 : ℝ) ^ (uᶜ : Finset (Fin n)).card →
        ∃ s ∈ A, (fun i : u ↦ s i.1) ∈ B₀ ∧ (fun i : ↥(uᶜ) ↦ s i.1) ∈ B₁ := by
  classical
  let p := min (ε / 2) (1 / 2)
  have hp_pos : 0 < p := lt_min (half_pos hε) (by positivity)
  have hp₀ : 0 ≤ p := hp_pos.le
  have hp₁ : p ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have h1p₀ : 0 ≤ 1 - p := by linarith
  have h1p₁ : 1 - p ≤ 1 := by linarith
  have hcard_space : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    simp
  let w : Finset (Fin n → Bool) → ℝ := bernoulliSubsetWeight p
  have hw : ∀ A, 0 ≤ w A := bernoulliSubsetWeight_nonneg hp₀ hp₁
  let badSize : Finset (Finset (Fin n → Bool)) :=
    Finset.univ.filter fun A : Finset (Fin n → Bool) ↦ ε ≤ (A.card : ℝ) / (2 : ℝ) ^ n
  have hbadSize_le : ∑ A ∈ badSize, w A ≤ 1 / ((2 : ℝ) ^ n * p) := by
    simpa [badSize, w, p, hcard_space] using
      sum_bernoulliSubsetWeight_card_ge_le (α := Fin n → Bool) hε
  let badPairs (u : Finset (Fin n)) :
      Finset (Finset (∀ _ : u, Bool) × Finset (∀ _ : ↥(uᶜ), Bool)) :=
    Finset.univ.filter fun P ↦
      (1 : ℝ) / 2 ≤ (P.1.card : ℝ) / (2 : ℝ) ^ u.card ∧
      (1 : ℝ) / 2 ≤ (P.2.card : ℝ) / (2 : ℝ) ^ (uᶜ : Finset (Fin n)).card
  let badForSplit (u : Finset (Fin n)) : Finset (Finset (Fin n → Bool)) :=
    (badPairs u).biUnion fun P ↦
      Finset.univ.filter fun A ↦ Disjoint A (prodFinBlock u P.1 P.2)
  let validSplits : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun u : Finset (Fin n) ↦
      u.card ≤ K ∧ (uᶜ : Finset (Fin n)).card ≤ K
  let badHit : Finset (Finset (Fin n → Bool)) := validSplits.biUnion badForSplit
  have hbadForSplit_le : ∀ u ∈ validSplits,
      ∑ A ∈ badForSplit u, w A ≤
        (2 : ℝ) ^ (2 ^ (K + 1)) * Real.exp (-p * (2 : ℝ) ^ (n - 2)) := by
    intro u hu
    obtain ⟨huK, hucK⟩ := (Finset.mem_filter.mp hu).2
    calc ∑ A ∈ badForSplit u, w A
        ≤ ∑ P ∈ badPairs u,
            ∑ A ∈ Finset.univ.filter (fun A ↦ Disjoint A (prodFinBlock u P.1 P.2)), w A :=
          sum_biUnion_le_of_nonneg hw _ _
      _ ≤ ∑ _P ∈ badPairs u, Real.exp (-p * (2 : ℝ) ^ (n - 2)) := by
          refine Finset.sum_le_sum fun P hP ↦ ?_
          obtain ⟨hP₀, hP₁⟩ := (Finset.mem_filter.mp hP).2
          rw [sum_bernoulliSubsetWeight_disjoint]
          have hcard_ge := two_pow_sub_two_le_card_prodFinBlock hKn huK hucK hP₀ hP₁
          calc (1 - p) ^ (prodFinBlock u P.1 P.2).card
              ≤ (1 - p) ^ (2 ^ (n - 2)) := pow_le_pow_of_le_one h1p₀ h1p₁ hcard_ge
            _ ≤ Real.exp (-p * ((2 ^ (n - 2) : ℕ) : ℝ)) := one_sub_pow_le_exp_neg hp₁ _
            _ = Real.exp (-p * (2 : ℝ) ^ (n - 2)) := by push_cast; rfl
      _ = ((badPairs u).card : ℝ) * Real.exp (-p * (2 : ℝ) ^ (n - 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (2 ^ (K + 1)) * Real.exp (-p * (2 : ℝ) ^ (n - 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          have hcard_le : (badPairs u).card ≤ 2 ^ (2 ^ (K + 1)) :=
            (Finset.card_le_univ _).trans (card_finset_pair_le huK hucK)
          exact_mod_cast hcard_le
  have hbadHit_le :
      ∑ A ∈ badHit, w A ≤
        (2 : ℝ) ^ (n + 2 ^ (K + 1)) * Real.exp (-p * (2 : ℝ) ^ (n - 2)) := by
    calc ∑ A ∈ badHit, w A
        ≤ ∑ u ∈ validSplits, ∑ A ∈ badForSplit u, w A := sum_biUnion_le_of_nonneg hw _ _
      _ ≤ ∑ _u ∈ validSplits,
            (2 : ℝ) ^ (2 ^ (K + 1)) * Real.exp (-p * (2 : ℝ) ^ (n - 2)) :=
          Finset.sum_le_sum hbadForSplit_le
      _ = (validSplits.card : ℝ) *
            ((2 : ℝ) ^ (2 ^ (K + 1)) * Real.exp (-p * (2 : ℝ) ^ (n - 2))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ n *
            ((2 : ℝ) ^ (2 ^ (K + 1)) * Real.exp (-p * (2 : ℝ) ^ (n - 2))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard_splits : validSplits.card ≤ 2 ^ n := by
            calc validSplits.card
                ≤ Fintype.card (Finset (Fin n)) := Finset.card_le_univ _
              _ = 2 ^ n := by simp [Fintype.card_finset]
          exact_mod_cast hcard_splits
      _ = (2 : ℝ) ^ (n + 2 ^ (K + 1)) * Real.exp (-p * (2 : ℝ) ^ (n - 2)) := by
          rw [pow_add]
          ring
  let allBad := badSize ∪ badHit
  have hsum_lt_one : ∑ A ∈ allBad, w A < 1 := by
    calc ∑ A ∈ allBad, w A
        ≤ ∑ A ∈ badSize, w A + ∑ A ∈ badHit, w A := sum_union_le_of_nonneg hw _ _
      _ ≤ 1 / ((2 : ℝ) ^ n * p) +
            (2 : ℝ) ^ (n + 2 ^ (K + 1)) * Real.exp (-p * (2 : ℝ) ^ (n - 2)) :=
          add_le_add hbadSize_le hbadHit_le
      _ < 1 := hthresh
  have hexists : ∃ A : Finset (Fin n → Bool), A ∉ allBad := by
    by_contra! hall
    have heq_univ : allBad = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [heq_univ, sum_bernoulliSubsetWeight] at hsum_lt_one
    exact lt_irrefl 1 hsum_lt_one
  obtain ⟨A, hA⟩ := hexists
  have hnot_size : A ∉ badSize := fun h ↦ hA (Finset.mem_union_left _ h)
  have hnot_hit : A ∉ badHit := fun h ↦ hA (Finset.mem_union_right _ h)
  refine ⟨A, ?_, ?_⟩
  · simp only [badSize, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot_size
    exact hnot_size
  · intro u B₀ B₁ huK hucK hB₀ hB₁
    have hu_mem : u ∈ validSplits :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, huK, hucK⟩
    have hP_mem : (B₀, B₁) ∈ badPairs u :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB₀, hB₁⟩
    have hnot_disj : ¬ Disjoint A (prodFinBlock u B₀ B₁) := by
      intro hdisj
      apply hnot_hit
      refine Finset.mem_biUnion.mpr ⟨u, hu_mem, Finset.mem_biUnion.mpr ⟨(B₀, B₁), hP_mem, ?_⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj⟩
    obtain ⟨s, hsA, hsP⟩ := Finset.not_disjoint_iff.mp hnot_disj
    obtain ⟨hs₀, hs₁⟩ := (Finset.mem_filter.mp hsP).2
    exact ⟨s, hsA, hs₀, hs₁⟩

private lemma exists_hitting_finset_of_fin {S : Finset ℕ} {K : ℕ} {c ε : ℝ}
    (hcK : ∀ u : Finset ℕ, u ⊆ S →
      c * (S.card : ℝ) ≤ (u.card : ℝ) → (u.card : ℝ) ≤ (1 - c) * (S.card : ℝ) →
      u.card ≤ K ∧ (S \ u).card ≤ K)
    (hfin : ∃ A₀ : Finset (Fin S.card → Bool),
      (A₀.card : ℝ) / (2 : ℝ) ^ S.card < ε ∧
      ∀ (u : Finset (Fin S.card)) (B₀ : Finset (∀ _ : u, Bool))
        (B₁ : Finset (∀ _ : ↥(uᶜ), Bool)),
        u.card ≤ K →
        (uᶜ : Finset (Fin S.card)).card ≤ K →
        (1 : ℝ) / 2 ≤ (B₀.card : ℝ) / (2 : ℝ) ^ u.card →
        (1 : ℝ) / 2 ≤ (B₁.card : ℝ) / (2 : ℝ) ^ (uᶜ : Finset (Fin S.card)).card →
        ∃ s ∈ A₀, (fun i : u ↦ s i.1) ∈ B₀ ∧ (fun i : ↥(uᶜ) ↦ s i.1) ∈ B₁) :
    ∃ A : Finset (∀ _ : S, Bool),
      (A.card : ℝ) / (2 : ℝ) ^ S.card < ε ∧ HitsSplitsInRatio c S A := by
  classical
  obtain ⟨A₀, hA₀_card, hA₀_hit⟩ := hfin
  let e : ↥S ≃ Fin S.card := S.equivFin
  let A : Finset (∀ _ : S, Bool) :=
    A₀.map ⟨fun s i ↦ s (e i), fun s₁ s₂ h ↦ by
      funext j
      simpa using congr_fun h (e.symm j)⟩
  refine ⟨A, by simpa [A] using hA₀_card, ?_⟩
  intro u hu B₀ B₁ hlo hhi hB₀ hB₁
  obtain ⟨huK, hsuK⟩ := hcK u hu hlo hhi
  let u' : Finset (Fin S.card) := Finset.univ.filter fun j ↦ (e.symm j).1 ∈ u
  let e₀ : ↥u ≃ ↥u' :=
    { toFun := fun i ↦
        ⟨e ⟨i.1, hu i.2⟩, by simp [u', i.2]⟩
      invFun := fun j ↦
        ⟨(e.symm j.1).1, (Finset.mem_filter.mp j.2).2⟩
      left_inv := fun i ↦ by ext; simp
      right_inv := fun j ↦ by ext; simp }
  let e₁ : ↥(S \ u) ≃ ↥(u'ᶜ) :=
    { toFun := fun i ↦
        ⟨e ⟨i.1, Finset.sdiff_subset i.2⟩, by
          simp [u', (Finset.mem_sdiff.mp i.2).2]⟩
      invFun := fun j ↦
        ⟨(e.symm j.1).1, by
          have hj : j.1 ∉ u' := Finset.mem_compl.mp j.2
          simp only [u', Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_sdiff.mpr ⟨(e.symm j.1).2, hj⟩⟩
      left_inv := fun i ↦ by ext; simp
      right_inv := fun j ↦ by ext; simp }
  have hu'_card : u'.card = u.card := by
    have h := (Fintype.card_congr e₀).symm
    rwa [Fintype.card_coe, Fintype.card_coe] at h
  have huc'_card : (u'ᶜ : Finset (Fin S.card)).card = (S \ u).card := by
    have h := (Fintype.card_congr e₁).symm
    rwa [Fintype.card_coe, Fintype.card_coe] at h
  let B₀' : Finset (∀ _ : u', Bool) :=
    B₀.map ⟨fun f j ↦ f (e₀.symm j), fun f₁ f₂ h ↦ by
      funext i
      simpa using congr_fun h (e₀ i)⟩
  let B₁' : Finset (∀ _ : ↥(u'ᶜ), Bool) :=
    B₁.map ⟨fun g j ↦ g (e₁.symm j), fun g₁ g₂ h ↦ by
      funext i
      simpa using congr_fun h (e₁ i)⟩
  have hB₀' : (1 : ℝ) / 2 ≤ (B₀'.card : ℝ) / (2 : ℝ) ^ u'.card := by
    simpa [B₀', hu'_card] using hB₀
  have hB₁' : (1 : ℝ) / 2 ≤ (B₁'.card : ℝ) / (2 : ℝ) ^ (u'ᶜ : Finset (Fin S.card)).card := by
    rw [Finset.card_map, huc'_card]
    exact hB₁
  obtain ⟨s₀, hs₀A, hs₀₀, hs₀₁⟩ :=
    hA₀_hit u' B₀' B₁' (hu'_card ▸ huK) (huc'_card ▸ hsuK) hB₀' hB₁'
  refine ⟨fun i ↦ s₀ (e i), Finset.mem_map.mpr ⟨s₀, hs₀A, rfl⟩, ?_, ?_⟩
  · obtain ⟨f, hfB₀, hf_eq⟩ := Finset.mem_map.mp hs₀₀
    convert hfB₀ using 1
    funext i
    have hval := congr_fun hf_eq (e₀ i)
    simpa [e₀, restrictBlock_apply] using hval.symm
  · obtain ⟨g, hgB₁, hg_eq⟩ := Finset.mem_map.mp hs₀₁
    convert hgB₁ using 1
    funext i
    have hval := congr_fun hg_eq (e₁ i)
    simpa [e₁, restrictBlock_apply] using hval.symm

/-! ### Exponential growth estimates and main probabilistic hitting theorems -/

private lemma pow_four_le_two_pow {k : ℕ} (hk : 16 ≤ k) : k ^ 4 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by
      let t := k - 16
      have hkt : k = t + 16 := by omega
      rw [hkt]
      nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
    calc (k + 1) ^ 4
        ≤ 2 * k ^ 4 := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]

private lemma sq_mul_add_two_le_two_pow {n : ℕ} (hn : 281 ≤ n) :
    n ^ 2 * (n + 2) ≤ 2 ^ (n - 3) := by
  have hn3 : 16 ≤ n - 3 := by omega
  have hpoly : n ^ 2 * (n + 2) ≤ (n - 3) ^ 4 := by
    let k := n - 3
    have hk : 8 ≤ k := by omega
    have hn1 : n ≤ 2 * k := by omega
    have hn2 : n + 2 ≤ 2 * k := by omega
    calc n ^ 2 * (n + 2)
        ≤ (2 * k) ^ 2 * (2 * k) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hn1 2) hn2
      _ = 8 * k ^ 3 := by ring
      _ ≤ k * k ^ 3 := Nat.mul_le_mul_right _ hk
      _ = k ^ 4 := by ring
  exact hpoly.trans (pow_four_le_two_pow hn3)

private lemma two_pow_mul_exp_neg_le_third {n K : ℕ} {p : ℝ}
    (hexp_dom : (n : ℝ) + 2 + (2 : ℝ) ^ (K + 1) ≤ p * (2 : ℝ) ^ (n - 2)) :
    (2 : ℝ) ^ (n + 2 ^ (K + 1)) * Real.exp (-p * (2 : ℝ) ^ (n - 2)) ≤ 1 / 3 := by
  have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 := by
    simpa [one_add_one_eq_two] using Real.add_one_le_exp 1
  have hpow_le : (2 : ℝ) ^ (n + 2 ^ (K + 1)) ≤ Real.exp ((n + 2 ^ (K + 1) : ℕ) : ℝ) := by
    calc (2 : ℝ) ^ (n + 2 ^ (K + 1))
        ≤ (Real.exp 1) ^ (n + 2 ^ (K + 1)) := pow_le_pow_left₀ (by positivity) h2_le_exp _
      _ = Real.exp ((n + 2 ^ (K + 1)) • (1 : ℝ)) := (Real.exp_nsmul 1 _).symm
      _ = Real.exp ((n + 2 ^ (K + 1) : ℕ) : ℝ) := by simp
  have h3_le_exp2 : (3 : ℝ) ≤ Real.exp 2 := by
    simpa [(by norm_num : (2 : ℝ) + 1 = 3)] using Real.add_one_le_exp 2
  have hexp_neg2 : Real.exp (-2) ≤ 1 / 3 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) h3_le_exp2
  calc (2 : ℝ) ^ (n + 2 ^ (K + 1)) * Real.exp (-p * (2 : ℝ) ^ (n - 2))
      ≤ Real.exp ((n + 2 ^ (K + 1) : ℕ) : ℝ) * Real.exp (-p * (2 : ℝ) ^ (n - 2)) :=
        mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg _)
    _ = Real.exp (((n + 2 ^ (K + 1) : ℕ) : ℝ) + (-p * (2 : ℝ) ^ (n - 2))) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (-2) := by
        refine Real.exp_le_exp.mpr ?_
        push_cast
        linarith
    _ ≤ 1 / 3 := hexp_neg2

/-- General-ratio probabilistic hitting lemma on `Fin n → Bool`: for every `c > 0` and `ε > 0`,
all sufficiently large `n` admit a subset `A ⊆ 2^n` of relative size `< ε` meeting every
half-dense product `B₀ × B₁` across splits `u ⊆ Fin n` with `c * n ≤ |u| ≤ (1 - c) * n`. -/
theorem exists_hitting_finset_prob_general_ratio {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ A : Finset (Fin n → Bool),
      (A.card : ℝ) / (2 : ℝ) ^ n < ε ∧
      ∀ (u : Finset (Fin n)) (B₀ : Finset (∀ _ : u, Bool))
        (B₁ : Finset (∀ _ : ↥(uᶜ), Bool)),
        c * (n : ℝ) ≤ (u.card : ℝ) →
        (u.card : ℝ) ≤ (1 - c) * (n : ℝ) →
        (1 : ℝ) / 2 ≤ (B₀.card : ℝ) / (2 : ℝ) ^ u.card →
        (1 : ℝ) / 2 ≤ (B₁.card : ℝ) / (2 : ℝ) ^ (uᶜ : Finset (Fin n)).card →
        ∃ s ∈ A, (fun i : u ↦ s i.1) ∈ B₀ ∧ (fun i : ↥(uᶜ) ↦ s i.1) ∈ B₁ := by
  by_cases hc_half : 1 / 2 < c
  · refine ⟨1, fun n hn ↦ ⟨∅, by simpa using hε, ?_⟩⟩
    intro u _ _ hlo hhi _ _
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : c * (n : ℝ) ≤ (1 - c) * (n : ℝ) := hlo.trans hhi
    have : c ≤ 1 - c := le_of_mul_le_mul_right hle hn_pos
    linarith
  · push Not at hc_half
    let p := min (ε / 2) (1 / 2)
    have hp_pos : 0 < p := lt_min (half_pos hε) (by positivity)
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max (4 / p) (1 / c))
    let M : ℕ := max M₀ 1
    have hM_ge_one : 1 ≤ M := le_max_right _ _
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have h4p_lt : 4 / p < (M : ℝ) :=
      (le_max_left _ _).trans_lt (hM₀.trans_le (Nat.cast_le.mpr (le_max_left _ _)))
    have h1c_lt : 1 / c < (M : ℝ) :=
      (le_max_right _ _).trans_lt (hM₀.trans_le (Nat.cast_le.mpr (le_max_left _ _)))
    have h4_le_pM : 4 ≤ p * (M : ℝ) := by
      have := (div_lt_iff₀ hp_pos).mp h4p_lt
      linarith
    have h1M_le_c : (1 : ℝ) / (M : ℝ) ≤ c := by
      rw [div_le_iff₀ hM_pos]
      have := (div_lt_iff₀ hc).mp h1c_lt
      linarith
    refine ⟨5 * M ^ 2 + 300, fun n hn ↦ ?_⟩
    let K : ℕ := Nat.floor ((1 - c) * (n : ℝ))
    have hnonneg : 0 ≤ (1 - c) * (n : ℝ) := by
      have : 0 ≤ 1 - c := by linarith
      positivity
    have hMKn : M * K + n ≤ M * n := by
      have hK_le : (K : ℝ) ≤ (1 - c) * (n : ℝ) := Nat.floor_le hnonneg
      have h1 : (K : ℝ) ≤ (1 - 1 / (M : ℝ)) * (n : ℝ) :=
        hK_le.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
      have h2 : (M : ℝ) * (K : ℝ) + (n : ℝ) ≤ (M : ℝ) * (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left h1 hM_pos.le
        have hsimp :
            (M : ℝ) * ((1 - 1 / (M : ℝ)) * (n : ℝ)) = (M : ℝ) * (n : ℝ) - (n : ℝ) := by
          field_simp [hM_pos.ne']
        linarith
      exact_mod_cast h2
    have h4M_lt_n : 4 * M < n := by nlinarith
    have hK4_lt : K + 4 < n := by
      by_contra hge
      have hmul : M * n ≤ M * (K + 4) := Nat.mul_le_mul_left M (by omega)
      nlinarith
    have hKn : K < n := by omega
    let d : ℕ := n - 4 - K
    have hd_add : (K + 1) + d = n - 3 := by omega
    have hM_le_d : M ≤ d := by
      have hMd : M * M ≤ M * d := by
        have hsum : K + d + 4 = n := by omega
        have hmul : M * K + M * d + 4 * M = M * n := by nlinarith
        nlinarith
      exact Nat.le_of_mul_le_mul_left hMd (by omega)
    have hnat_bound : M * (n + 2 + 2 ^ (K + 1)) ≤ 2 ^ (n - 2) := by
      have hpart1 : M * (n + 2) ≤ 2 ^ (n - 3) := by
        have hMn2 : M ≤ n ^ 2 := by nlinarith
        calc M * (n + 2)
            ≤ n ^ 2 * (n + 2) := Nat.mul_le_mul_right _ hMn2
          _ ≤ 2 ^ (n - 3) := sq_mul_add_two_le_two_pow (by omega)
      have hpart2 : M * 2 ^ (K + 1) ≤ 2 ^ (n - 3) := by
        have hM2d : M ≤ 2 ^ d := hM_le_d.trans (Nat.le_of_lt d.lt_two_pow_self)
        calc M * 2 ^ (K + 1)
            ≤ 2 ^ d * 2 ^ (K + 1) := Nat.mul_le_mul_right _ hM2d
          _ = 2 ^ ((K + 1) + d) := by rw [mul_comm, ← pow_add]
          _ = 2 ^ (n - 3) := by rw [hd_add]
      calc M * (n + 2 + 2 ^ (K + 1))
          = M * (n + 2) + M * 2 ^ (K + 1) := by ring
        _ ≤ 2 ^ (n - 3) + 2 ^ (n - 3) := add_le_add hpart1 hpart2
        _ = 2 ^ (n - 2) := by
            conv_rhs => rw [show n - 2 = (n - 3) + 1 by omega, pow_succ]
            omega
    have hexp_dom : (n : ℝ) + 2 + (2 : ℝ) ^ (K + 1) ≤ p * (2 : ℝ) ^ (n - 2) := by
      have hcast :
          (M : ℝ) * ((n : ℝ) + 2 + (2 : ℝ) ^ (K + 1)) ≤ (2 : ℝ) ^ (n - 2) := by
        exact_mod_cast hnat_bound
      have h1_le_pM : (1 : ℝ) ≤ p * (M : ℝ) := by linarith
      have hpos_lhs : 0 ≤ (n : ℝ) + 2 + (2 : ℝ) ^ (K + 1) := by positivity
      calc (n : ℝ) + 2 + (2 : ℝ) ^ (K + 1)
          ≤ (p * (M : ℝ)) * ((n : ℝ) + 2 + (2 : ℝ) ^ (K + 1)) := by
            nlinarith
        _ = p * ((M : ℝ) * ((n : ℝ) + 2 + (2 : ℝ) ^ (K + 1))) := by ring
        _ ≤ p * (2 : ℝ) ^ (n - 2) := mul_le_mul_of_nonneg_left hcast hp_pos.le
    have hterm1 : 1 / ((2 : ℝ) ^ n * p) ≤ 1 / 4 := by
      have hM_le_2n : (M : ℝ) ≤ (2 : ℝ) ^ n := by
        have hMn : M ≤ 2 ^ n := (by omega : M ≤ n).trans (Nat.le_of_lt n.lt_two_pow_self)
        exact_mod_cast hMn
      have h4_le : 4 ≤ (2 : ℝ) ^ n * p := by nlinarith
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hterm2 := two_pow_mul_exp_neg_le_third hexp_dom
    obtain ⟨A, hA_card, hA_hit⟩ :=
      exists_hitting_fin_of_threshold (n := n) (K := K) hε hKn (by linarith)
    refine ⟨A, hA_card, fun u B₀ B₁ hlo hhi hB₀ hB₁ ↦ ?_⟩
    have huK : u.card ≤ K := Nat.le_floor hhi
    have hucK : (uᶜ : Finset (Fin n)).card ≤ K := by
      refine Nat.le_floor ?_
      have hsum : (uᶜ : Finset (Fin n)).card + u.card = n := by simp
      have hsum_r : ((uᶜ : Finset (Fin n)).card : ℝ) + (u.card : ℝ) = (n : ℝ) := by
        exact_mod_cast hsum
      linarith
    exact hA_hit u B₀ B₁ huK hucK hB₀ hB₁

/-- For every `ε > 0` and sufficiently large `n`, there exists `A ⊆ 2^n` of relative measure
`|A| / 2^n < ε` intersecting every product `B₀ × B₁` across every balanced split `u ⊆ Fin n` with
`n / 4 ≤ |u| ≤ 3n / 4` and relative sizes `|B₀| / 2^{|u|} ≥ 1 / 2`,
`|B₁| / 2^{|(uᶜ)|} ≥ 1 / 2`. -/
theorem exists_hitting_finset_prob (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ A : Finset (Fin n → Bool),
      (A.card : ℝ) / (2 : ℝ) ^ n < ε ∧
      ∀ (u : Finset (Fin n)) (B₀ : Finset (∀ _ : u, Bool))
        (B₁ : Finset (∀ _ : ↥(uᶜ), Bool)),
        (n : ℝ) / 4 ≤ (u.card : ℝ) →
        (u.card : ℝ) ≤ 3 * (n : ℝ) / 4 →
        (1 : ℝ) / 2 ≤ (B₀.card : ℝ) / (2 : ℝ) ^ u.card →
        (1 : ℝ) / 2 ≤ (B₁.card : ℝ) / (2 : ℝ) ^ (uᶜ : Finset (Fin n)).card →
        ∃ s ∈ A, (fun i : u ↦ s i.1) ∈ B₀ ∧ (fun i : ↥(uᶜ) ↦ s i.1) ∈ B₁ := by
  obtain ⟨N, hN⟩ := exists_hitting_finset_prob_general_ratio (c := 1 / 4) (by norm_num) hε
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨A, hA_card, hA_hit⟩ := hN n hn
  refine ⟨A, hA_card, fun u B₀ B₁ hlo hhi hB₀ hB₁ ↦ ?_⟩
  exact hA_hit u B₀ B₁ (by linarith) (by linarith) hB₀ hB₁

/-- General-ratio probabilistic hitting lemma on finite coordinate blocks `S : Finset ℕ`: for
every `c > 0` and `ε > 0`, there exists `N : ℕ` such that every `S : Finset ℕ` with `N ≤ S.card`
admits `A : Finset (∀ _ : S, Bool)` with `(A.card : ℝ) / 2 ^ S.card < ε` and
`HitsSplitsInRatio c S A`. -/
theorem exists_hitting_finset_general_ratio {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ S : Finset ℕ, N ≤ S.card →
      ∃ A : Finset (∀ _ : S, Bool),
        (A.card : ℝ) / (2 : ℝ) ^ S.card < ε ∧
        HitsSplitsInRatio c S A := by
  by_cases hc_half : 1 / 2 < c
  · refine ⟨1, fun S hS ↦ ⟨∅, by simpa using hε, ?_⟩⟩
    intro u _ _ _ hlo hhi _ _
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have : c ≤ 1 - c := le_of_mul_le_mul_right (hlo.trans hhi) hS_pos
    linarith
  · push Not at hc_half
    obtain ⟨N, hN⟩ := exists_hitting_finset_prob_general_ratio hc hε
    refine ⟨N, fun S hS ↦ ?_⟩
    let K : ℕ := Nat.floor ((1 - c) * (S.card : ℝ))
    obtain ⟨A₀, hA₀_card, hA₀_hit⟩ := hN S.card hS
    refine exists_hitting_finset_of_fin (K := K) ?_ ⟨A₀, hA₀_card, ?_⟩
    · intro u hu hlo hhi
      refine ⟨Nat.le_floor hhi, Nat.le_floor ?_⟩
      have hsum : (S \ u).card + u.card = S.card :=
        Finset.card_sdiff_add_card_eq_card hu
      have hsum_r : ((S \ u).card : ℝ) + (u.card : ℝ) = (S.card : ℝ) := by
        exact_mod_cast hsum
      linarith
    · intro u B₀ B₁ huK hucK hB₀ hB₁
      have hnonneg : 0 ≤ (1 - c) * (S.card : ℝ) := by
        have : 0 ≤ 1 - c := by linarith
        positivity
      have hK_le : (K : ℝ) ≤ (1 - c) * (S.card : ℝ) := Nat.floor_le hnonneg
      have hhi : (u.card : ℝ) ≤ (1 - c) * (S.card : ℝ) :=
        (Nat.cast_le.mpr huK).trans hK_le
      have hlo : c * (S.card : ℝ) ≤ (u.card : ℝ) := by
        have huc_r : ((uᶜ : Finset (Fin S.card)).card : ℝ) ≤ (1 - c) * (S.card : ℝ) :=
          (Nat.cast_le.mpr hucK).trans hK_le
        have hsum : (uᶜ : Finset (Fin S.card)).card + u.card = S.card := by simp
        have hsum_r :
            ((uᶜ : Finset (Fin S.card)).card : ℝ) + (u.card : ℝ) = (S.card : ℝ) := by
          exact_mod_cast hsum
        linarith
      exact hA₀_hit u B₀ B₁ hlo hhi hB₀ hB₁

/-- Quantitative probabilistic hitting lemma for density `1 / m ^ 2`, split ratio `[1/5, 4/5]`,
and blocks `S : Finset ℕ` of size `2 * m + 1 ≤ S.card`, valid for all `m ≥ 140`. -/
theorem exists_hitting_finset_inv_sq_one_fifth_of_ge {m : ℕ} (hm : 140 ≤ m)
    (S : Finset ℕ) (hS : 2 * m + 1 ≤ S.card) :
    ∃ A : Finset (∀ _ : S, Bool),
      (A.card : ℝ) / (2 : ℝ) ^ S.card < 1 / (m : ℝ) ^ 2 ∧
      HitsSplitsInRatio (1 / 5) S A := by
  set n := S.card
  have hn : 281 ≤ n := by omega
  let K : ℕ := (4 * n) / 5
  have hKn : K < n := by omega
  let ε : ℝ := 1 / (m : ℝ) ^ 2
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε : 0 < ε := by positivity
  let p : ℝ := min (ε / 2) (1 / 2)
  have hp_eq : p = 1 / (2 * (m : ℝ) ^ 2) := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : 1 ≤ m ^ 2 := by nlinarith
      exact_mod_cast this
    have hle : ε / 2 ≤ 1 / 2 := by
      simp only [ε, one_div]
      have : ((m : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      linarith
    simp only [p, min_eq_left hle, ε]
    ring
  have hp_pos : 0 < p := by rw [hp_eq]; positivity
  let d : ℕ := n - 4 - K
  have hd_ge : 16 ≤ d := by omega
  have hd_add : (K + 1) + d = n - 3 := by omega
  have hn_le_d2 : n ≤ d ^ 2 := by
    have h5d : n - 20 ≤ 5 * d := by omega
    have h50 : 50 ≤ n - 20 := by omega
    have h2n : n ≤ 2 * (n - 20) := by omega
    have hsq : 25 * n ≤ (n - 20) ^ 2 := by nlinarith
    have h5d_sq : (n - 20) ^ 2 ≤ 25 * d ^ 2 := by nlinarith
    nlinarith
  have h2m_le_n2 : 2 * m ^ 2 ≤ n ^ 2 := by nlinarith
  have hnat_bound : 2 * m ^ 2 * (n + 2 + 2 ^ (K + 1)) ≤ 2 ^ (n - 2) := by
    have hpart1 : n ^ 2 * (n + 2) ≤ 2 ^ (n - 3) := sq_mul_add_two_le_two_pow hn
    have hpart2 : n ^ 2 * 2 ^ (K + 1) ≤ 2 ^ (n - 3) := by
      have hn2_le_d4 : n ^ 2 ≤ d ^ 4 := by nlinarith
      have hn2_le_2d : n ^ 2 ≤ 2 ^ d := hn2_le_d4.trans (pow_four_le_two_pow hd_ge)
      calc n ^ 2 * 2 ^ (K + 1)
          ≤ 2 ^ d * 2 ^ (K + 1) := Nat.mul_le_mul_right _ hn2_le_2d
        _ = 2 ^ ((K + 1) + d) := by rw [mul_comm, ← pow_add]
        _ = 2 ^ (n - 3) := by rw [hd_add]
    calc 2 * m ^ 2 * (n + 2 + 2 ^ (K + 1))
        ≤ n ^ 2 * (n + 2 + 2 ^ (K + 1)) := Nat.mul_le_mul_right _ h2m_le_n2
      _ = n ^ 2 * (n + 2) + n ^ 2 * 2 ^ (K + 1) := by ring
      _ ≤ 2 ^ (n - 3) + 2 ^ (n - 3) := add_le_add hpart1 hpart2
      _ = 2 ^ (n - 2) := by
          conv_rhs => rw [show n - 2 = (n - 3) + 1 by omega, pow_succ]
          omega
  have hexp_dom : (n : ℝ) + 2 + (2 : ℝ) ^ (K + 1) ≤ p * (2 : ℝ) ^ (n - 2) := by
    have hcast :
        2 * (m : ℝ) ^ 2 * ((n : ℝ) + 2 + (2 : ℝ) ^ (K + 1)) ≤ (2 : ℝ) ^ (n - 2) := by
      exact_mod_cast hnat_bound
    rw [hp_eq]
    have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) ^ 2 := by positivity
    have hdiv := (le_div_iff₀' h2m_pos).mpr hcast
    linarith [show (2 : ℝ) ^ (n - 2) / (2 * (m : ℝ) ^ 2) =
      1 / (2 * (m : ℝ) ^ 2) * (2 : ℝ) ^ (n - 2) by ring]
  have hterm1 : 1 / ((2 : ℝ) ^ n * p) ≤ 1 / 4 := by
    have h8m_le_2n : 8 * m ^ 2 ≤ 2 ^ n := by
      have h8m_le_n4 : 8 * m ^ 2 ≤ n ^ 4 := by
        calc 8 * m ^ 2
            = 4 * (2 * m ^ 2) := by ring
          _ ≤ n ^ 2 * n ^ 2 := Nat.mul_le_mul (by nlinarith) h2m_le_n2
          _ = n ^ 4 := by ring
      exact h8m_le_n4.trans (pow_four_le_two_pow (by omega : 16 ≤ n))
    have h8m_r : 8 * (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by exact_mod_cast h8m_le_2n
    rw [hp_eq]
    have hprod : (2 : ℝ) ^ n * (1 / (2 * (m : ℝ) ^ 2)) = (2 : ℝ) ^ n / (2 * (m : ℝ) ^ 2) := by
      ring
    have h4_le : 4 ≤ (2 : ℝ) ^ n * (1 / (2 * (m : ℝ) ^ 2)) := by
      rw [hprod, le_div_iff₀ (by positivity)]
      linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hterm2 := two_pow_mul_exp_neg_le_third hexp_dom
  have hfin := exists_hitting_fin_of_threshold (n := n) (K := K) (ε := ε) hε hKn (by
    change 1 / ((2 : ℝ) ^ n * p) +
      (2 : ℝ) ^ (n + 2 ^ (K + 1)) * Real.exp (-p * (2 : ℝ) ^ (n - 2)) < 1
    linarith)
  refine exists_hitting_finset_of_fin (S := S) (K := K) (c := 1 / 5) (ε := ε) ?_ hfin
  intro u hu hlo hhi
  have hsum : (S \ u).card + u.card = n := Finset.card_sdiff_add_card_eq_card hu
  have h5u : 5 * u.card ≤ 4 * n := by
    have hhi' : 5 * (u.card : ℝ) ≤ 4 * (n : ℝ) := by linarith
    exact_mod_cast hhi'
  have hn_le_5u : n ≤ 5 * u.card := by
    have hlo' : (n : ℝ) ≤ 5 * (u.card : ℝ) := by linarith
    exact_mod_cast hlo'
  exact ⟨by omega, by omega⟩

/-- Uniform asymptotic hitting theorem for density `1 / m ^ 2` and ratio `[1/5, 4/5]` on blocks
`S : Finset ℕ` of size `2 * m + 1 ≤ S.card`. -/
theorem exists_hitting_finset_inv_sq_one_fifth :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ m ≥ M₀, ∀ S : Finset ℕ, 2 * m + 1 ≤ S.card →
      ∃ A : Finset (∀ _ : S, Bool),
        (A.card : ℝ) / (2 : ℝ) ^ S.card < 1 / (m : ℝ) ^ 2 ∧
        HitsSplitsInRatio (1 / 5) S A :=
  ⟨140, by omega, fun _ hm S hS ↦ exists_hitting_finset_inv_sq_one_fifth_of_ge hm S hS⟩

/-- Uniform asymptotic hitting theorem for density `1 / m ^ 2` and ratio `[1/4, 3/4]` on blocks
`S : Finset ℕ` of size `2 * m + 1 ≤ S.card`. -/
theorem exists_hitting_finset_inv_sq_one_fourth :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ m ≥ M₀, ∀ S : Finset ℕ, 2 * m + 1 ≤ S.card →
      ∃ A : Finset (∀ _ : S, Bool),
        (A.card : ℝ) / (2 : ℝ) ^ S.card < 1 / (m : ℝ) ^ 2 ∧
        HitsSplitsInRatio (1 / 4) S A := by
  obtain ⟨M₀, hM₀, h⟩ := exists_hitting_finset_inv_sq_one_fifth
  refine ⟨M₀, hM₀, fun m hm S hS ↦ ?_⟩
  obtain ⟨A, hA_card, hA_hit⟩ := h m hm S hS
  exact ⟨A, hA_card, hA_hit.mono_ratio (by norm_num)⟩

/-! ### Concrete positive and negative witnesses -/

/-- The full cube `Finset.univ` on any finite block `S` satisfies `HitsSplitsInRatio c S` for
every ratio `c : ℝ`. -/
theorem univ_hitsSplitsInRatio (c : ℝ) (S : Finset ℕ) :
    HitsSplitsInRatio c S Finset.univ := by
  intro u hu B₀ B₁ _ _ hB₀ hB₁
  have hB₀_pos : 0 < B₀.card := by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ u.card := by positivity
    have : (0 : ℝ) < (B₀.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hB₀ hpow.le
      rw [div_mul_cancel₀ _ hpow.ne'] at hmul
      linarith
    exact Nat.cast_pos.mp this
  have hB₁_pos : 0 < B₁.card := by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (S \ u).card := by positivity
    have : (0 : ℝ) < (B₁.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hB₁ hpow.le
      rw [div_mul_cancel₀ _ hpow.ne'] at hmul
      linarith
    exact Nat.cast_pos.mp this
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp hB₀_pos
  obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp hB₁_pos
  let s : ∀ _ : S, Bool := fun i ↦
    if hi : i.1 ∈ u then b₀ ⟨i.1, hi⟩ else b₁ ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩
  refine ⟨s, Finset.mem_univ _, ?_, ?_⟩
  · convert hb₀ using 1
    funext i
    simp [s, restrictBlock_apply, i.2]
  · convert hb₁ using 1
    funext i
    simp [s, restrictBlock_apply, (Finset.mem_sdiff.mp i.2).2]

/-- The empty family on `{0, 1, 2, 3}` does not satisfy `HitsSplitsInRatio (1 / 4)`, confirming
that `HitsSplitsInRatio (1 / 4)` is non-vacuous on 4-element coordinate blocks. -/
theorem not_hitsSplitsInRatio_empty :
    ¬ HitsSplitsInRatio (1 / 4) ({0, 1, 2, 3} : Finset ℕ) ∅ := by
  intro h
  let S : Finset ℕ := {0, 1, 2, 3}
  let u : Finset ℕ := {0, 1}
  have hu : u ⊆ S := by decide
  have hScard : S.card = 4 := by decide
  have hucard : u.card = 2 := by decide
  obtain ⟨s, hs, _, _⟩ := h u hu Finset.univ Finset.univ
    (by rw [hScard, hucard]; norm_num)
    (by rw [hScard, hucard]; norm_num)
    (by simp [Finset.card_univ, Fintype.card_pi, hucard]; norm_num)
    (by simp [Finset.card_univ, Fintype.card_pi]; norm_num)
  exact Finset.notMem_empty s hs

end Papers.arxiv_1805_02703

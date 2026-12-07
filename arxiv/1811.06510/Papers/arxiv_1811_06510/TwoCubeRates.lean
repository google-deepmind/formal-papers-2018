module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Rao, Amir Yehudayoff,
   "Anti-concentration in most directions", arXiv:1811.06510v4 (v2, 2019-03-04),
   https://arxiv.org/abs/1811.06510. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.Sidon
public import Papers.arxiv_1811_06510.EntropyCounting

/-!
# Halász Collision Counts, Weak Sidon Sets, and Two-Cube Thresholds

This module formalizes the additive-structure parameters and rate/threshold quantities for
general two-cubes from Sections 1 and 4 of Rao and Yehudayoff, *"Anti-concentration in most
directions"* (`arXiv:1811.06510v4`, `CC BY 4.0`):

1. **Additive collision counts (`twoCubeCollisionCount`)**: formalizes `r_ℓ(A)` (line 1022),
   together with `r_1(A) ≤ 4 n^2` (general two-cubes), `r_1(A) ≤ 4 n` (distinct differences),
   and `r_2(A) ≤ 100 n^2` (weak Sidon sets).
2. **Weak Sidon sets (`IsWeakSidon`) and Sidon implication (`isWeakSidon_of_isAddSidon`)**:
   formalizes weak Sidon sets (lines 252–258) and proves that every finite additive Sidon set
   (`Set.IsAddSidon`) is weak Sidon (with `≤ 32 n^2 ≤ 100 n^2`).
3. **Rates and threshold (`twoCubeTerm`, `twoCubeRate`, `twoCubeMu`)**: formalizes `R_{C, ℓ}(A)`,
   `R_C(A)`, and `μ_C(A)` (lines 1027–1044), with `inf ∅ = 1` modeled via `sInf (insert 1 ...)`.

## Main declarations

* `Papers.arxiv_1811_06510.twoCubeCollisionCount`:
  Halász collision count `r_ℓ(A)`.
* `Papers.arxiv_1811_06510.IsWeakSidon`,
  `Papers.arxiv_1811_06510.isWeakSidon_of_isAddSidon`:
  weak Sidon sets and proof that every `Set.IsAddSidon` finite set is weak Sidon.
* `Papers.arxiv_1811_06510.twoCubeTerm`, `Papers.arxiv_1811_06510.twoCubeRate`,
  `Papers.arxiv_1811_06510.twoCubeMu`:
  two-cube rate terms `R_{C,ℓ}(A)`, infimum rate `R_C(A)`, and threshold `μ_C(A)`.

## Source correspondence

* `main.tex` (`arXiv:1811.06510v4`):
  * Weak Sidon definition (lines 252–258): `IsWeakSidon`.
  * Collision count `r_ℓ(A)` and rates `R_{C,ℓ}(A)`, `R_C(A)`, `μ_C(A)` (lines 1022–1044):
    `twoCubeCollisionCount`, `twoCubeTerm`, `twoCubeRate`, `twoCubeMu`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_1811_06510

section CollisionCountAndSidon

/-- Halász collision count `r_ℓ(A)`: number of pairs `(ε, z) ∈ {±1}^{2ℓ} × [n]^{2ℓ}` solving
`∑ k, ε_k d_{z_k} = 0` for differences `d_j = u_j - v_j`. -/
def twoCubeCollisionCount {n : ℕ} (u v : Fin n → ℤ) (ℓ : ℕ) : ℕ :=
  Finset.card (((Fintype.piFinset fun _ : Fin (2 * ℓ) ↦ ({1, -1} : Finset ℤ)) ×ˢ
    (Finset.univ : Finset (Fin (2 * ℓ) → Fin n))).filter
    (fun p : (Fin (2 * ℓ) → ℤ) × (Fin (2 * ℓ) → Fin n) ↦
      ∑ k : Fin (2 * ℓ), p.1 k * twoCubeDiff u v (p.2 k) = 0))

/-- Definitional unfolding of `twoCubeCollisionCount`. -/
theorem twoCubeCollisionCount_def {n : ℕ} (u v : Fin n → ℤ) (ℓ : ℕ) :
    twoCubeCollisionCount u v ℓ =
      Finset.card (((Fintype.piFinset fun _ : Fin (2 * ℓ) ↦ ({1, -1} : Finset ℤ)) ×ˢ
        (Finset.univ : Finset (Fin (2 * ℓ) → Fin n))).filter
        (fun p : (Fin (2 * ℓ) → ℤ) × (Fin (2 * ℓ) → Fin n) ↦
          ∑ k : Fin (2 * ℓ), p.1 k * twoCubeDiff u v (p.2 k) = 0)) :=
  rfl

/-- Trivial upper bound `r_ℓ(A) ≤ (2 n) ^ (2 ℓ)`. -/
theorem twoCubeCollisionCount_le {n : ℕ} (u v : Fin n → ℤ) (ℓ : ℕ) :
    twoCubeCollisionCount u v ℓ ≤ (2 * n) ^ (2 * ℓ) := by
  rw [twoCubeCollisionCount_def]
  refine (Finset.card_filter_le _ _).trans_eq ?_
  rw [Finset.card_product, Fintype.card_piFinset, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin]
  simp only [Finset.card_pair (by decide : (1 : ℤ) ≠ -1), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← mul_pow]

/-- General `ℓ = 1` bound `r_1(A) ≤ 4 n^2` for any two-cube. -/
theorem twoCubeCollisionCount_one_le {n : ℕ} (u v : Fin n → ℤ) :
    twoCubeCollisionCount u v 1 ≤ 4 * n ^ 2 := by
  refine (twoCubeCollisionCount_le u v 1).trans_eq ?_
  ring

/-- Distinct-difference `ℓ = 1` bound: when `d_j = u_j - v_j` are pairwise distinct,
`r_1(A) ≤ 4 n`. -/
theorem twoCubeCollisionCount_one_le_of_injective {n : ℕ} {u v : Fin n → ℤ}
    (hdiff : Function.Injective (twoCubeDiff u v)) :
    twoCubeCollisionCount u v 1 ≤ 4 * n := by
  rw [twoCubeCollisionCount_def]
  let S := ((Fintype.piFinset fun _ : Fin (2 * 1) ↦ ({1, -1} : Finset ℤ)) ×ˢ
    (Finset.univ : Finset (Fin (2 * 1) → Fin n))).filter
    (fun p : (Fin (2 * 1) → ℤ) × (Fin (2 * 1) → Fin n) ↦
      ∑ k : Fin (2 * 1), p.1 k * twoCubeDiff u v (p.2 k) = 0)
  let T := (({1, -1} : Finset ℤ) ×ˢ ({1, -1} : Finset ℤ) ×ˢ (Finset.univ : Finset (Fin n)))
  have hle : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ (p.1 0, p.1 1, p.2 0)) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hp
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product]
      exact ⟨hp.1.1 0, hp.1.1 1, Finset.mem_univ _⟩
    · intro p hp q hq hpq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hp hq
      have h0 : p.1 0 = q.1 0 := congrArg Prod.fst hpq
      have h1 : p.1 1 = q.1 1 := congrArg (fun x ↦ x.2.1) hpq
      have hz0 : p.2 0 = q.2 0 := congrArg (fun x ↦ x.2.2) hpq
      have hp_eq : p.1 0 * twoCubeDiff u v (p.2 0) + p.1 1 * twoCubeDiff u v (p.2 1) = 0 := by
        simpa [Fin.sum_univ_two] using hp.2
      have hq_eq : q.1 0 * twoCubeDiff u v (q.2 0) + q.1 1 * twoCubeDiff u v (q.2 1) = 0 := by
        simpa [Fin.sum_univ_two] using hq.2
      have hp1_ne : p.1 1 ≠ 0 := by
        have hm := hp.1.1 1
        rcases Finset.mem_insert.mp hm with h | h
        · rw [h]; decide
        · rw [Finset.mem_singleton.mp h]; decide
      have hd_eq : p.1 1 * twoCubeDiff u v (p.2 1) = p.1 1 * twoCubeDiff u v (q.2 1) := by
        rw [h0, h1, hz0] at hp_eq
        rw [h1]
        linarith
      have hz1 : p.2 1 = q.2 1 := hdiff (mul_left_cancel₀ hp1_ne hd_eq)
      refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
      · fin_cases k <;> dsimp
        · exact h0
        · exact h1
      · fin_cases k <;> dsimp
        · exact hz0
        · exact hz1
  refine hle.trans_eq ?_
  simp only [T, Finset.card_product, Finset.card_pair (by decide : (1 : ℤ) ≠ -1),
    Finset.card_univ, Fintype.card_fin]
  ring

/-- Weak Sidon set (Section 1, lines 252–258): finite `S ⊆ ℤ` such that the equation
`ε₁ s₁ + ε₂ s₂ = ε₃ s₃ + ε₄ s₄` with `ε_i ∈ {±1}` and `s_i ∈ S` has at most `100 |S|^2`
solutions. -/
def IsWeakSidon (S : Finset ℤ) : Prop :=
  Finset.card (((Fintype.piFinset fun _ : Fin 4 ↦ ({1, -1} : Finset ℤ)) ×ˢ
    (Fintype.piFinset fun _ : Fin 4 ↦ S)).filter
    (fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) ↦
      p.1 0 * p.2 0 + p.1 1 * p.2 1 = p.1 2 * p.2 2 + p.1 3 * p.2 3)) ≤
    100 * S.card ^ 2

/-- Definitional unfolding of `IsWeakSidon`. -/
theorem isWeakSidon_def (S : Finset ℤ) :
    IsWeakSidon S =
      (Finset.card (((Fintype.piFinset fun _ : Fin 4 ↦ ({1, -1} : Finset ℤ)) ×ˢ
        (Fintype.piFinset fun _ : Fin 4 ↦ S)).filter
        (fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) ↦
          p.1 0 * p.2 0 + p.1 1 * p.2 1 = p.1 2 * p.2 2 + p.1 3 * p.2 3)) ≤
        100 * S.card ^ 2) :=
  rfl

private lemma card_weakSidon_fiber_le {S : Finset ℤ} (hS : Set.IsAddSidon (S : Set ℤ))
    {ε : Fin 4 → ℤ} (hε : ∀ i : Fin 4, ε i = 1 ∨ ε i = -1) :
    ((Fintype.piFinset fun _ : Fin 4 ↦ S).filter
      (fun s : Fin 4 → ℤ ↦ ε 0 * s 0 + ε 1 * s 1 = ε 2 * s 2 + ε 3 * s 3)).card ≤
      2 * S.card ^ 2 := by
  let σ : Fin 4 → ℤ := fun i ↦
    if i = 0 then ε 0 else if i = 1 then ε 1 else if i = 2 then -ε 2 else -ε 3
  have hσ0 : σ 0 = ε 0 := by simp [σ]
  have hσ1 : σ 1 = ε 1 := by simp [σ]
  have hσ2 : σ 2 = -ε 2 := by simp [σ]
  have hσ3 : σ 3 = -ε 3 := by simp [σ]
  have hσ : ∀ i : Fin 4, σ i = 1 ∨ σ i = -1 := by
    intro i
    fin_cases i <;> dsimp
    · rw [hσ0]; exact hε 0
    · rw [hσ1]; exact hε 1
    · rcases hε 2 with h | h <;>
        [exact Or.inr (by rw [hσ2, h]); exact Or.inl (by rw [hσ2, h]; ring)]
    · rcases hε 3 with h | h <;>
        [exact Or.inr (by rw [hσ3, h]); exact Or.inl (by rw [hσ3, h]; ring)]
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin 4), σ (π 0) = σ (π 1) := by
    rcases eq_or_ne (σ 0) (σ 1) with h01 | h01
    · exact ⟨Equiv.refl _, h01⟩
    · rcases eq_or_ne (σ 0) (σ 2) with h02 | h02
      · refine ⟨Equiv.swap 1 2, ?_⟩
        rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), Equiv.swap_apply_left]
        exact h02
      · refine ⟨Equiv.swap 0 2, ?_⟩
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
        rcases hσ 0 with h0 | h0 <;> rcases hσ 1 with h1 | h1 <;> rcases hσ 2 with h2 | h2
        all_goals simp_all
  let a := π 0
  let b := π 1
  let c := π 2
  let d := π 3
  have habcd_sum : ∀ s : Fin 4 → ℤ,
      ∑ i : Fin 4, σ i * s i = σ a * (s a + s b) + σ c * s c + σ d * s d := by
    intro s
    calc
      ∑ i : Fin 4, σ i * s i
        = ∑ k : Fin 4, σ (π k) * s (π k) := (Equiv.sum_comp π (fun i ↦ σ i * s i)).symm
      _ = σ a * s a + σ b * s b + σ c * s c + σ d * s d := by
          simp [Fin.sum_univ_four, a, b, c, d, add_assoc]
      _ = σ a * (s a + s b) + σ c * s c + σ d * s d := by
          rw [show σ b = σ a from hπ.symm]; ring
  have hσa_sq : σ a * σ a = 1 := by
    rcases hσ a with h | h <;> simp [h]
  have hsum_fixed : ∀ s : Fin 4 → ℤ,
      ε 0 * s 0 + ε 1 * s 1 = ε 2 * s 2 + ε 3 * s 3 →
        s a + s b = -(σ a * (σ c * s c + σ d * s d)) := by
    intro s hs
    have h0 : ∑ i : Fin 4, σ i * s i = 0 := by
      rw [Fin.sum_univ_four, hσ0, hσ1, hσ2, hσ3]
      linarith
    rw [habcd_sum] at h0
    have h1 : σ a * (s a + s b) = -(σ c * s c + σ d * s d) := by linarith
    calc
      s a + s b = (σ a * σ a) * (s a + s b) := by rw [hσa_sq, one_mul]
      _ = σ a * (σ a * (s a + s b)) := by ring
      _ = -(σ a * (σ c * s c + σ d * s d)) := by rw [h1]; ring
  have hle : ((Fintype.piFinset fun _ : Fin 4 ↦ S).filter
        (fun s : Fin 4 → ℤ ↦ ε 0 * s 0 + ε 1 * s 1 = ε 2 * s 2 + ε 3 * s 3)).card ≤
      ((Finset.univ : Finset Bool) ×ˢ (S ×ˢ S)).card := by
    refine Finset.card_le_card_of_injOn (fun s ↦ (decide (s a ≤ s b), s c, s d)) ?_ ?_
    · intro s hs
      rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hs
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product]
      exact ⟨Finset.mem_univ _, hs.1 c, hs.1 d⟩
    · intro s hs t ht hst
      rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hs ht
      have hb_eq : decide (s a ≤ s b) = decide (t a ≤ t b) := congrArg Prod.fst hst
      have hc_eq : s c = t c := congrArg (fun x ↦ x.2.1) hst
      have hd_eq : s d = t d := congrArg (fun x ↦ x.2.2) hst
      have hadd_eq : s a + s b = t a + t b := by
        rw [hsum_fixed s hs.2, hsum_fixed t ht.2, hc_eq, hd_eq]
      have hsa : s a ∈ (S : Set ℤ) := Finset.mem_coe.mpr (hs.1 a)
      have hsb : s b ∈ (S : Set ℤ) := Finset.mem_coe.mpr (hs.1 b)
      have hta : t a ∈ (S : Set ℤ) := Finset.mem_coe.mpr (ht.1 a)
      have htb : t b ∈ (S : Set ℤ) := Finset.mem_coe.mpr (ht.1 b)
      rcases Set.isAddSidon_iff.mp hS hsa hsb hta htb hadd_eq with ⟨ha_eq, hbb_eq⟩ | ⟨hab, hba⟩
      · ext i
        have hi : i = a ∨ i = b ∨ i = c ∨ i = d := by
          obtain ⟨k, rfl⟩ := π.surjective i
          fin_cases k <;> simp [a, b, c, d]
        rcases hi with rfl | rfl | rfl | rfl <;> assumption
      · have htab : t a = t b := by
          rw [hab, hba, decide_eq_decide] at hb_eq
          rcases le_total (t a) (t b) with hle | hle
          · exact le_antisymm hle (hb_eq.mpr hle)
          · exact le_antisymm (hb_eq.mp hle) hle
        have ha_eq : s a = t a := hab.trans htab.symm
        have hbb_eq : s b = t b := hba.trans htab
        ext i
        have hi : i = a ∨ i = b ∨ i = c ∨ i = d := by
          obtain ⟨k, rfl⟩ := π.surjective i
          fin_cases k <;> simp [a, b, c, d]
        rcases hi with rfl | rfl | rfl | rfl <;> assumption
  refine hle.trans_eq ?_
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool]
  ring

/-- Every finite additive Sidon set (`Set.IsAddSidon`) is weak Sidon. -/
theorem isWeakSidon_of_isAddSidon {S : Finset ℤ} (hS : Set.IsAddSidon (S : Set ℤ)) :
    IsWeakSidon S := by
  classical
  rw [isWeakSidon_def]
  let E : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 ↦ ({1, -1} : Finset ℤ)
  let B : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 ↦ S
  have hsub : (E ×ˢ B).filter
        (fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) ↦
          p.1 0 * p.2 0 + p.1 1 * p.2 1 = p.1 2 * p.2 2 + p.1 3 * p.2 3) ⊆
      E.biUnion fun ε ↦ (B.filter (fun s : Fin 4 → ℤ ↦
          ε 0 * s 0 + ε 1 * s 1 = ε 2 * s 2 + ε 3 * s 3)).image
        fun s ↦ (ε, s) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact Finset.mem_biUnion.mpr ⟨p.1, hp.1.1,
      Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr ⟨hp.1.2, hp.2⟩, rfl⟩⟩
  have hcard :
      ((E ×ˢ B).filter
        (fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) ↦
          p.1 0 * p.2 0 + p.1 1 * p.2 1 = p.1 2 * p.2 2 + p.1 3 * p.2 3)).card ≤
      16 * (2 * S.card ^ 2) := by
    calc
      ((E ×ˢ B).filter
          (fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) ↦
            p.1 0 * p.2 0 + p.1 1 * p.2 1 = p.1 2 * p.2 2 + p.1 3 * p.2 3)).card
        ≤ (E.biUnion fun ε ↦ (B.filter
            (fun s : Fin 4 → ℤ ↦ ε 0 * s 0 + ε 1 * s 1 = ε 2 * s 2 + ε 3 * s 3)).image
            fun s ↦ (ε, s)).card := Finset.card_le_card hsub
      _ ≤ ∑ ε ∈ E, ((B.filter
            (fun s : Fin 4 → ℤ ↦ ε 0 * s 0 + ε 1 * s 1 = ε 2 * s 2 + ε 3 * s 3)).image
            fun s ↦ (ε, s)).card := Finset.card_biUnion_le
      _ ≤ ∑ ε ∈ E, (B.filter
            (fun s : Fin 4 → ℤ ↦ ε 0 * s 0 + ε 1 * s 1 = ε 2 * s 2 + ε 3 * s 3)).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ ≤ ∑ _ε ∈ E, 2 * S.card ^ 2 := by
            refine Finset.sum_le_sum fun ε hε ↦ card_weakSidon_fiber_le hS ?_
            intro i
            have hm := Fintype.mem_piFinset.mp hε i
            rcases Finset.mem_insert.mp hm with h | h
            · exact Or.inl h
            · exact Or.inr (Finset.mem_singleton.mp h)
      _ = E.card * (2 * S.card ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ = 16 * (2 * S.card ^ 2) := by
            have hE : E.card = 16 := by
              simp [E, Fintype.card_piFinset, Finset.card_pair (by decide : (1 : ℤ) ≠ -1)]
            rw [hE]
  dsimp only [E, B] at hcard
  omega

/-- Weak Sidon `ℓ = 2` bound: when `d = twoCubeDiff u v` is injective and its range `S` is a
weak Sidon set, `r_2(A) ≤ 100 n^2`. -/
theorem twoCubeCollisionCount_two_le_of_isWeakSidon {n : ℕ} {u v : Fin n → ℤ}
    (hdiff : Function.Injective (twoCubeDiff u v))
    (hW : IsWeakSidon (Finset.univ.image (twoCubeDiff u v))) :
    twoCubeCollisionCount u v 2 ≤ 100 * n ^ 2 := by
  let S := Finset.univ.image (twoCubeDiff u v)
  have hS_card : S.card = n := by
    simpa [S] using Finset.card_image_of_injective Finset.univ hdiff
  rw [twoCubeCollisionCount_def]
  rw [isWeakSidon_def] at hW
  have hle :
      Finset.card (((Fintype.piFinset fun _ : Fin (2 * 2) ↦ ({1, -1} : Finset ℤ)) ×ˢ
        (Finset.univ : Finset (Fin (2 * 2) → Fin n))).filter
        (fun p : (Fin (2 * 2) → ℤ) × (Fin (2 * 2) → Fin n) ↦
          ∑ k : Fin (2 * 2), p.1 k * twoCubeDiff u v (p.2 k) = 0)) ≤
      Finset.card (((Fintype.piFinset fun _ : Fin 4 ↦ ({1, -1} : Finset ℤ)) ×ˢ
        (Fintype.piFinset fun _ : Fin 4 ↦ S)).filter
        (fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) ↦
          p.1 0 * p.2 0 + p.1 1 * p.2 1 = p.1 2 * p.2 2 + p.1 3 * p.2 3)) := by
    refine Finset.card_le_card_of_injOn
      (fun p ↦ (fun k : Fin 4 ↦ if k.1 < 2 then p.1 k else -(p.1 k),
        fun k : Fin 4 ↦ twoCubeDiff u v (p.2 k))) ?_ ?_
    · intro p hp
      simp_rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Fintype.mem_piFinset] at hp ⊢
      refine ⟨⟨fun k ↦ ?_, fun k ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, ?_⟩
      · have hk := hp.1.1 k
        split_ifs
        · exact hk
        · rcases Finset.mem_insert.mp hk with h | h
          · rw [h]; simp
          · rw [Finset.mem_singleton.mp h]; simp
      · have hsum : p.1 0 * twoCubeDiff u v (p.2 0) + p.1 1 * twoCubeDiff u v (p.2 1) +
            p.1 2 * twoCubeDiff u v (p.2 2) + p.1 3 * twoCubeDiff u v (p.2 3) = 0 := by
          simpa [Fin.sum_univ_four, add_assoc] using hp.2
        simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Fin.val_one, Nat.one_lt_ofNat,
          Fin.val_two, lt_self_iff_false, neg_mul, show (3 : Fin 4).1 = 3 from rfl,
          show ¬(3 < 2) from by decide]
        linarith
    · intro p _ q _ hpq
      have h1 : ∀ k : Fin 4, p.1 k = q.1 k := fun k ↦ by
        have hk := congrFun (congrArg Prod.fst hpq) k
        dsimp only at hk
        split_ifs at hk
        · exact hk
        · exact neg_inj.mp hk
      have h2 : ∀ k : Fin 4, p.2 k = q.2 k := fun k ↦
        hdiff (congrFun (congrArg Prod.snd hpq) k)
      exact Prod.ext (funext h1) (funext h2)
  exact hle.trans (hS_card ▸ hW)

end CollisionCountAndSidon

section TwoCubeRatesAndThreshold

/-- Level-`ℓ` rate term `R_{C, ℓ}(A) = C^ℓ r_ℓ(A) / n^{2ℓ + 1/2} + exp(-n / C)` (`ℓ : ℕ+`). -/
noncomputable def twoCubeTerm {n : ℕ} (u v : Fin n → ℤ) (C : ℝ) (ℓ : ℕ+) : ℝ :=
  C ^ (ℓ : ℕ) * (twoCubeCollisionCount u v ℓ : ℝ) / (n : ℝ) ^ ((2 * (ℓ : ℕ) : ℝ) + 1 / 2) +
    Real.exp (-(n : ℝ) / C)

/-- Definitional unfolding of `twoCubeTerm`. -/
theorem twoCubeTerm_def {n : ℕ} (u v : Fin n → ℤ) (C : ℝ) (ℓ : ℕ+) :
    twoCubeTerm u v C ℓ =
      C ^ (ℓ : ℕ) * (twoCubeCollisionCount u v ℓ : ℝ) / (n : ℝ) ^ ((2 * (ℓ : ℕ) : ℝ) + 1 / 2) +
        Real.exp (-(n : ℝ) / C) :=
  rfl

/-- Rate `R_C(A) = inf_{ℓ ≥ 1} R_{C, ℓ}(A)`. -/
noncomputable def twoCubeRate {n : ℕ} (u v : Fin n → ℤ) (C : ℝ) : ℝ :=
  sInf (Set.range fun ℓ : ℕ+ ↦ twoCubeTerm u v C ℓ)

/-- Definitional unfolding of `twoCubeRate`. -/
theorem twoCubeRate_def {n : ℕ} (u v : Fin n → ℤ) (C : ℝ) :
    twoCubeRate u v C = sInf (Set.range fun ℓ : ℕ+ ↦ twoCubeTerm u v C ℓ) :=
  rfl

/-- `twoCubeTerm` is nonnegative when `0 < C`. -/
theorem twoCubeTerm_nonneg {n : ℕ} (u v : Fin n → ℤ) {C : ℝ} (hC : 0 < C) (ℓ : ℕ+) :
    0 ≤ twoCubeTerm u v C ℓ := by
  dsimp [twoCubeTerm]
  positivity

/-- `twoCubeRate u v C ≤ twoCubeTerm u v C ℓ` for every `ℓ : ℕ+` when `0 < C`. -/
theorem twoCubeRate_le {n : ℕ} (u v : Fin n → ℤ) {C : ℝ} (hC : 0 < C) (ℓ : ℕ+) :
    twoCubeRate u v C ≤ twoCubeTerm u v C ℓ := by
  refine csInf_le ⟨0, ?_⟩ ⟨ℓ, rfl⟩
  rintro _ ⟨k, rfl⟩
  exact twoCubeTerm_nonneg u v hC k

/-- `twoCubeRate` is nonnegative when `0 < C`. -/
theorem twoCubeRate_nonneg {n : ℕ} (u v : Fin n → ℤ) {C : ℝ} (hC : 0 < C) :
    0 ≤ twoCubeRate u v C := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨ℓ, rfl⟩
  exact twoCubeTerm_nonneg u v hC ℓ

/-- Admissibility condition defining `μ_C(A)` in `main.tex` lines 1037–1043. -/
def twoCubeMuCond {n : ℕ} (u v : Fin n → ℤ) (C μ ν : ℝ) : Prop :=
  3 * Real.exp (-ν * (n : ℝ) / C) + twoCubeRate u v C / (50 * Real.sqrt ν) ≤ μ ^ ((1 + ν) ^ 2)

/-- Definitional unfolding of `twoCubeMuCond`. -/
theorem twoCubeMuCond_def {n : ℕ} (u v : Fin n → ℤ) (C μ ν : ℝ) :
    twoCubeMuCond u v C μ ν =
      (3 * Real.exp (-ν * (n : ℝ) / C) + twoCubeRate u v C / (50 * Real.sqrt ν) ≤
        μ ^ ((1 + ν) ^ 2)) :=
  rfl

/-- Threshold `μ_C(A) = inf { μ ∈ [0, 1] : ∃ ν ∈ (0, 1], ... }`, adopting the convention `inf ∅ = 1`
(line 1044) by taking `sInf` after inserting `1`. -/
noncomputable def twoCubeMu {n : ℕ} (u v : Fin n → ℤ) (C : ℝ) : ℝ :=
  sInf (insert (1 : ℝ) {μ ∈ Set.Icc (0 : ℝ) 1 | ∃ ν ∈ Set.Ioc (0 : ℝ) 1,
    twoCubeMuCond u v C μ ν})

/-- Definitional unfolding of `twoCubeMu`. -/
theorem twoCubeMu_def {n : ℕ} (u v : Fin n → ℤ) (C : ℝ) :
    twoCubeMu u v C =
      sInf (insert (1 : ℝ) {μ ∈ Set.Icc (0 : ℝ) 1 | ∃ ν ∈ Set.Ioc (0 : ℝ) 1,
        twoCubeMuCond u v C μ ν}) :=
  rfl

/-- `twoCubeMu u v C` is nonnegative. -/
theorem twoCubeMu_nonneg {n : ℕ} (u v : Fin n → ℤ) (C : ℝ) : 0 ≤ twoCubeMu u v C := by
  refine le_csInf (Set.insert_nonempty _ _) ?_
  intro μ hμ
  rcases Set.mem_insert_iff.mp hμ with rfl | hmem
  · exact zero_le_one
  · exact hmem.1.1

/-- `twoCubeMu u v C ≤ 1`. -/
theorem twoCubeMu_le_one {n : ℕ} (u v : Fin n → ℤ) (C : ℝ) : twoCubeMu u v C ≤ 1 :=
  csInf_le ⟨0, fun _ h ↦ by
    rcases Set.mem_insert_iff.mp h with rfl | hmem
    · exact zero_le_one
    · exact hmem.1.1⟩ (Set.mem_insert 1 _)

/-- Any `μ ∈ [0, 1]` satisfying `twoCubeMuCond u v C μ ν` for some `ν ∈ (0, 1]` upper-bounds
`twoCubeMu u v C`. -/
theorem twoCubeMu_le_of_cond {n : ℕ} (u v : Fin n → ℤ) (C : ℝ) {μ ν : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hcond : twoCubeMuCond u v C μ ν) :
    twoCubeMu u v C ≤ μ := by
  refine csInf_le ⟨0, fun _ h ↦ by
    rcases Set.mem_insert_iff.mp h with rfl | hmem
    · exact zero_le_one
    · exact hmem.1.1⟩ ?_
  exact Set.mem_insert_of_mem _ ⟨⟨hμ0, hμ1⟩, ν, ⟨hν0, hν1⟩, hcond⟩

/-- If `twoCubeMu u v C < α ≤ 1`, there exist `μ ∈ [0, 1]` and `ν ∈ (0, 1]` with `μ < α`
satisfying `twoCubeMuCond u v C μ ν`. -/
theorem exists_cond_of_twoCubeMu_lt {n : ℕ} {u v : Fin n → ℤ} {C α : ℝ}
    (hlt : twoCubeMu u v C < α) (hα1 : α ≤ 1) :
    ∃ μ ∈ Set.Icc (0 : ℝ) 1, μ < α ∧ ∃ ν ∈ Set.Ioc (0 : ℝ) 1, twoCubeMuCond u v C μ ν := by
  obtain ⟨μ, hμ_mem, hμ_lt⟩ := (csInf_lt_iff ⟨0, fun _ h ↦ by
    rcases Set.mem_insert_iff.mp h with rfl | hmem
    · exact zero_le_one
    · exact hmem.1.1⟩ (Set.insert_nonempty _ _)).mp hlt
  rcases Set.mem_insert_iff.mp hμ_mem with rfl | hmem
  · exact absurd (hμ_lt.trans_le hα1) (lt_irrefl _)
  · exact ⟨μ, hmem.1, hμ_lt, hmem.2⟩

end TwoCubeRatesAndThreshold

end Papers.arxiv_1811_06510

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Skutin, "Proof of a Conjecture of
   Wiegold", arXiv:1804.01745v1, https://arxiv.org/abs/1804.01745. Original paper copyright (c)
   2018 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_01745.Breadth
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Data.Fin.VecNotation

/-!
# Proof of Wiegold's Conjecture and Subgroup-Covering Generalizations

This module formalizes the main theorems of Alexander Skutin's proof of Wiegold's conjecture
(`arXiv:1804.01745v1`) under standard Lean axioms, building on the breadth, covering, and
modular-centralizer infrastructure of `Papers.arxiv_1804_01745.Breadth`.

Specifically, for a prime $p$ and a finite $p$-group $G$ with commutator subgroup $G'$:
* If $n \le k + 1$ are integers, the elements of breadth at least $n$ are covered by two (or more
  generally $p$) proper subgroups of $G$, and the elements of breadth at most $k$ generate $G$, then
  $\log_p |G'| \le \frac{(n - 1)(n - 2)}{2} + k$.
* If $|G'| > p^{n(n-1)/2}$ ($n \in \mathbb{N}$), then $\{x \in G \mid b(x) \ge n\}$ cannot be
  covered by $p - 1$ proper subgroups, nor by $p$ proper subgroups at least one of which has index
  at least $p^2$ in $G$. In particular, it cannot be covered by two proper subgroups when $p \ne 2$,
  nor when $p = 2$ with one subgroup of index at least $4$.
* Consequently, $|G'| > p^{n(n-1)/2}$ implies that the elements of breadth at least $n$ generate
  $G$ (Wiegold's conjecture) and in particular that such an element exists (Vaughan-Lee's theorem).

## Main declarations

* `Papers.arxiv_1804_01745.log_card_commutator_le_of_prime_subgroup_cover`: inductive bound
  $\log_p |G'| \le \frac{(n-1)(n-2)}{2} + k$ for coverings by $p$ proper subgroups.
* `Papers.arxiv_1804_01745.log_card_commutator_le_of_two_subgroup_cover`: inductive bound
  $\log_p |G'| \le \frac{(n-1)(n-2)}{2} + k$ for coverings by two proper subgroups.
* `Papers.arxiv_1804_01745.not_covered_by_prime_proper_subgroups_with_sq_index`: no covering by
  $p$ proper subgroups when one has index at least $p^2$ and $|G'| > p^{n(n-1)/2}$.
* `Papers.arxiv_1804_01745.not_covered_by_pred_prime_proper_subgroups`: no covering by $p - 1$
  proper subgroups when $|G'| > p^{n(n-1)/2}$.
* `Papers.arxiv_1804_01745.not_covered_by_two_proper_subgroups_of_ne_two`: odd-prime
  two-subgroup non-covering theorem.
* `Papers.arxiv_1804_01745.not_covered_by_two_proper_subgroups_of_two_group`: $2$-group
  two-subgroup non-covering theorem when one subgroup has index at least $4$.
* `Papers.arxiv_1804_01745.closure_breadth_ge_eq_top` and
  `Papers.arxiv_1804_01745.exists_breadth_ge`: Wiegold's conjecture and Vaughan-Lee's existence
  corollary.
* `Papers.arxiv_1804_01745.isPGroup_heisenberg_prod`,
  `Papers.arxiv_1804_01745.natCard_commutator_heisenberg_prod`,
  `Papers.arxiv_1804_01745.closure_breadth_two_heisenberg_prod`,
  `Papers.arxiv_1804_01745.not_covered_by_two_proper_subgroups_heisenberg_prod`,
  `Papers.arxiv_1804_01745.natCard_commutator_dihedralGroup_eight`,
  `Papers.arxiv_1804_01745.exists_two_index_two_subgroups_cover_breadth_two_dihedralGroup_eight`:
  concrete non-vacuity and sharpness witnesses on `HeisenbergGroup (ZMod p) ×
  HeisenbergGroup (ZMod p)` and `DihedralGroup 8`.

## Source correspondence

* `main.tex` (`arXiv:1804.01745v1`):
  * Lines 38–44 (Theorem 1.1 and Vaughan-Lee's theorem): `closure_breadth_ge_eq_top` and
    `exists_breadth_ge`.
  * Lines 48–52, 103–105, 137–141 (Theorem 1.2 and Remark 2.1):
    `not_covered_by_two_proper_subgroups_of_ne_two`.
  * Lines 56–60, 133–135 (Theorem 1.3): `not_covered_by_two_proper_subgroups_of_two_group`.
  * Lines 107–131 (Theorem 2.1): `log_card_commutator_le_of_two_subgroup_cover` and its $p$-subgroup
    generalization `log_card_commutator_le_of_prime_subgroup_cover`.
  * Lines 145–149 (Theorem 2.2): `not_covered_by_pred_prime_proper_subgroups`.
  * Lines 151–155 (Theorem 2.3): `not_covered_by_prime_proper_subgroups_with_sq_index`.
-/

public section

namespace Papers.arxiv_1804_01745

/-! ### 1. Arithmetic and Inductive Helpers -/

private lemma int_mul_pred_nonneg (n : ℤ) : 0 ≤ (n - 1) * (n - 2) := by
  by_cases hn : n ≤ 1
  · have h1 : 0 ≤ 1 - n := by omega
    have h2 : 0 ≤ 2 - n := by omega
    have hmul : 0 ≤ (1 - n) * (2 - n) := mul_nonneg h1 h2
    have heq : (1 - n) * (2 - n) = (n - 1) * (n - 2) := by ring
    exact heq ▸ hmul
  · have h1 : 0 ≤ n - 1 := by omega
    have h2 : 0 ≤ n - 2 := by omega
    exact mul_nonneg h1 h2

private lemma int_ediv_two_nonneg (n : ℤ) : 0 ≤ ((n - 1) * (n - 2)) / 2 :=
  Int.ediv_nonneg (int_mul_pred_nonneg n) (by decide)

private lemma int_ediv_step (n : ℤ) :
    ((n - 2) * (n - 3)) / 2 + (n - 2) = ((n - 1) * (n - 2)) / 2 := by
  have hmul : (n - 2) * (n - 3) + 2 * (n - 2) = (n - 1) * (n - 2) := by ring
  rw [← hmul, Int.add_mul_ediv_left _ _ (by decide : (2 : ℤ) ≠ 0)]

private lemma int_ediv_nat_eq {n : ℕ} (hn : 1 ≤ n) :
    (((n : ℤ) - 1) * ((n : ℤ) - 2)) / 2 + ((n : ℤ) - 1) = ((n * (n - 1) / 2 : ℕ) : ℤ) := by
  have hmul : ((n : ℤ) - 1) * ((n : ℤ) - 2) + 2 * ((n : ℤ) - 1) = (n : ℤ) * ((n : ℤ) - 1) := by
    ring
  have h1 : (((n : ℤ) - 1) * ((n : ℤ) - 2)) / 2 + ((n : ℤ) - 1) =
      ((n : ℤ) * ((n : ℤ) - 1)) / 2 := by
    rw [← hmul, Int.add_mul_ediv_left _ _ (by decide : (2 : ℤ) ≠ 0)]
  rw [h1]
  have hsub : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  rw [hsub]
  norm_cast

private lemma index_eq_prime_or_sq_le_of_ne_top
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {H : Subgroup G} (hH : H ≠ ⊤) :
    H.index = p ∨ p ^ 2 ≤ H.index := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hG
  obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow hp).mp (hm ▸ H.index_dvd_card)
  have he_ne : e ≠ 0 := fun h0 ↦ hH (Subgroup.index_eq_one.mp (by rw [he, h0, pow_zero]))
  rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero he_ne) with h1 | h2
  · exact Or.inl (he.trans (by rw [← h1, pow_one]))
  · exact Or.inr (he ▸ Nat.pow_le_pow_right hp.pos h2)

private lemma nonneg_k_of_closure_breadth_le_eq_top
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    {H : Fin p → Subgroup G} (hH : ∀ i, H i ≠ ⊤)
    {k : ℤ} (hgen : Subgroup.closure {x : G | (breadth p x : ℤ) ≤ k} = ⊤) :
    0 ≤ k := by
  have hp : p.Prime := Fact.out
  by_contra hk
  have hk_neg : k < 0 := lt_of_not_ge hk
  have hempty : {x : G | (breadth p x : ℤ) ≤ k} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    omega
  rw [hempty, Subgroup.closure_empty] at hgen
  have htop : H ⟨0, hp.pos⟩ = ⊤ := le_antisymm le_top (hgen ▸ bot_le)
  exact hH ⟨0, hp.pos⟩ htop

private lemma log_card_commutator_eq_zero_of_prime_subgroup_cover_le_one
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {n : ℤ} (hn : n ≤ 1)
    {H : Fin p → Subgroup G} (hH : ∀ i, H i ≠ ⊤)
    (hcov : {x : G | n ≤ (breadth p x : ℤ)} ⊆ ⋃ i, (H i : Set G)) :
    Nat.log p (Nat.card (commutator G)) = 0 := by
  by_cases hn0 : n ≤ 0
  · exfalso
    apply iUnion_proper_subgroup_ne_univ_of_card_le hG
      (by rw [Fintype.card_fin] : Fintype.card (Fin p) ≤ p) hH
    refine Set.eq_univ_of_univ_subset fun x _ ↦ ?_
    exact hcov (by simp only [Set.mem_ofPred_eq]; omega)
  · have hn_eq1 : n = 1 := by omega
    subst hn_eq1
    by_cases hZ : Subgroup.center G = ⊤
    · have hcommG : IsMulCommutative G := ⟨⟨fun a b ↦
        (Subgroup.mem_center_iff.mp (hZ ▸ Subgroup.mem_top a) b).symm⟩⟩
      exact log_card_commutator_eq_zero_of_isMulCommutative p
    · have hcovZ : (Subgroup.center G : Set G) ∪ (⋃ i, (H i : Set G)) = Set.univ := by
        refine Set.eq_univ_of_univ_subset fun x _ ↦ ?_
        by_cases hx : x ∈ Subgroup.center G
        · exact Or.inl hx
        · refine Or.inr (hcov ?_)
          have hne0 : breadth p x ≠ 0 := fun h0 ↦
            hx ((breadth_eq_zero_iff_mem_center hG x).mp h0)
          simp only [Set.mem_ofPred_eq]
          omega
      have hZ_idx : (Subgroup.center G).index = p :=
        index_eq_prime_of_prime_proper_subgroup_cover hG hZ hH hcovZ
      exact log_card_commutator_eq_zero_of_index_center_le_prime hG (le_of_eq hZ_idx)

private lemma exists_index_eq_prime_cover_and_ne_of_not_isCyclic
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) (hcyc : ¬ IsCyclic G) {S : Set G}
    {H : Fin p → Subgroup G} (hH : ∀ i, H i ≠ ⊤)
    (hcov : S ⊆ ⋃ i, (H i : Set G)) :
    ∃ M : Fin p → Subgroup G,
      S ⊆ (⋃ i, (M i : Set G)) ∧
      (∀ i, (M i).index = p) ∧
      M ⟨0, (Fact.out : p.Prime).pos⟩ ≠ M ⟨1, (Fact.out : p.Prime).one_lt⟩ := by
  have hp : p.Prime := Fact.out
  let i₀ : Fin p := ⟨0, hp.pos⟩
  let i₁ : Fin p := ⟨1, hp.one_lt⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  choose M₀ hHM₀ hM₀ using fun i ↦ exists_le_and_index_eq_prime_of_ne_top hG (hH i)
  have hcovM₀ : S ⊆ ⋃ i, (M₀ i : Set G) :=
    hcov.trans (Set.iUnion_mono fun i ↦ hHM₀ i)
  by_cases hne : M₀ i₀ ≠ M₀ i₁
  · exact ⟨M₀, hcovM₀, fun i ↦ (hM₀ i).2, hne⟩
  · have hcoatom₀ : IsCoatom (M₀ i₀) := Subgroup.isCoatom_of_index_prime ((hM₀ i₀).2 ▸ hp)
    obtain ⟨M₂, hM₂_coatom, hM₂_ne⟩ := exists_ne_isCoatom_of_not_isCyclic hG hcyc hcoatom₀
    obtain ⟨M₂', hM₂_le, -, hM₂'_idx⟩ :=
      exists_le_and_index_eq_prime_of_ne_top hG hM₂_coatom.ne_top
    have hM₂'_ne : M₂' ≠ ⊤ := fun htop ↦
      hp.ne_one (by rw [← hM₂'_idx, htop, Subgroup.index_top])
    have hM₂_eq : M₂' = M₂ := (hM₂_coatom.le_iff.mp hM₂_le).resolve_left hM₂'_ne
    have hM₂_idx : M₂.index = p := hM₂_eq ▸ hM₂'_idx
    let M : Fin p → Subgroup G := fun i ↦ if i = i₁ then M₂ else M₀ i
    refine ⟨M, hcovM₀.trans fun x hx ↦ ?_, fun i ↦ ?_, ?_⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      by_cases hi1 : i = i₁
      · refine Set.mem_iUnion.mpr ⟨i₀, ?_⟩
        have heq01 : M₀ i₀ = M₀ i₁ := not_not.mp hne
        have hx0 : x ∈ M₀ i₀ := heq01 ▸ (hi1 ▸ hi)
        change x ∈ (if i₀ = i₁ then M₂ else M₀ i₀)
        split_ifs with h
        · exact absurd h hi₀₁
        · exact hx0
      · refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        change x ∈ (if i = i₁ then M₂ else M₀ i)
        split_ifs
        exact hi
    · dsimp [M]
      split_ifs
      · exact hM₂_idx
      · exact (hM₀ i).2
    · have hM0 : M i₀ = M₀ i₀ := by
        dsimp [M]
        split_ifs with h
        · exact absurd h hi₀₁
        · rfl
      have hM1 : M i₁ = M₂ := by simp [M]
      change M i₀ ≠ M i₁
      rw [hM0, hM1]
      exact hM₂_ne.symm

private lemma closure_compl_iUnion_eq_top_of_eq_zero_one
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {K : Fin p → Subgroup G} (hK_ne : ∀ i, K i ≠ ⊤)
    (hK_eq : K ⟨0, (Fact.out : p.Prime).pos⟩ = K ⟨1, (Fact.out : p.Prime).one_lt⟩) :
    Subgroup.closure ((⋃ i : Fin p, (K i : Set G))ᶜ) = ⊤ := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  let i₀ : Fin p := ⟨0, hp.pos⟩
  let i₁ : Fin p := ⟨1, hp.one_lt⟩
  have hK01 : K i₀ = K i₁ := hK_eq
  let K' : Fin (p - 1) → Subgroup G := fun j ↦ K ⟨j.1 + 1, by omega⟩
  have hK'_ne : ∀ j, K' j ≠ ⊤ := fun j ↦ hK_ne ⟨j.1 + 1, by omega⟩
  have hK'_iUnion : (⋃ j : Fin (p - 1), (K' j : Set G)) = ⋃ i : Fin p, (K i : Set G) := by
    ext c
    simp only [Set.mem_iUnion, SetLike.mem_coe]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨⟨j.1 + 1, by omega⟩, hj⟩
    · rintro ⟨i, hi⟩
      by_cases hi0 : i.1 = 0
      · have hieq : i = i₀ := Fin.ext hi0
        have hi₁ : c ∈ K i₁ := hK01 ▸ (hieq ▸ hi)
        exact ⟨⟨0, Nat.sub_pos_of_lt hp.one_lt⟩, hi₁⟩
      · exact ⟨⟨i.1 - 1, by omega⟩, by simpa [K', Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]⟩
  rw [← hK'_iUnion]
  exact closure_compl_iUnion_eq_top_of_card_lt hG
    (by rw [Fintype.card_fin]; omega : Fintype.card (Fin (p - 1)) < p) hK'_ne

private lemma exists_index_eq_prime_and_subgroupOf_cover_of_not_isCyclic
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) (hcyc : ¬ IsCyclic G) {n : ℤ}
    {H : Fin p → Subgroup G} (hH : ∀ i, H i ≠ ⊤)
    (hcov : {x : G | n ≤ (breadth p x : ℤ)} ⊆ ⋃ i, (H i : Set G)) :
    ∃ (M : Fin p → Subgroup G) (C : Subgroup G),
      ({x : G | n ≤ (breadth p x : ℤ)} ⊆ ⋃ i, (M i : Set G)) ∧
      C.index = p ∧
      (∀ i, (M i).subgroupOf C ≠ ⊤) ∧
      (M ⟨0, (Fact.out : p.Prime).pos⟩).subgroupOf C =
        (M ⟨1, (Fact.out : p.Prime).one_lt⟩).subgroupOf C ∧
      ({c : C | n ≤ (breadth p c : ℤ)} ⊆ ⋃ i, ((M i).subgroupOf C : Set C)) ∧
      Subgroup.closure {c : C | (breadth p c : ℤ) ≤ n - 1} = ⊤ := by
  have hp : p.Prime := Fact.out
  let i₀ : Fin p := ⟨0, hp.pos⟩
  let i₁ : Fin p := ⟨1, hp.one_lt⟩
  obtain ⟨M, hM_cov, hM_idx, hM_ne⟩ :=
    exists_index_eq_prime_cover_and_ne_of_not_isCyclic hG hcyc hH hcov
  obtain ⟨C, hC_idx, -, hinf₀, hinf₁, hproper⟩ :=
    exists_index_eq_prime_inf_eq_of_mem_range hG
      (by rw [Fintype.card_fin] : Fintype.card (Fin p) ≤ p)
      (hM_idx i₀) (hM_idx i₁) hM_ne
  let K : Fin p → Subgroup C := fun i ↦ (M i).subgroupOf C
  have hK_ne : ∀ i, K i ≠ ⊤ := fun i ↦ hproper i (hM_idx i)
  have hK_eq : K i₀ = K i₁ := by
    ext c
    change (c : G) ∈ M i₀ ↔ (c : G) ∈ M i₁
    have h0 : (c : G) ∈ M i₀ ↔ (c : G) ∈ C ⊓ M i₀ := ⟨fun h ↦ ⟨c.2, h⟩, fun h ↦ h.2⟩
    have h1 : (c : G) ∈ M i₁ ↔ (c : G) ∈ C ⊓ M i₁ := ⟨fun h ↦ ⟨c.2, h⟩, fun h ↦ h.2⟩
    rw [h0, h1, hinf₀, hinf₁]
  have hcompl_K_gen : Subgroup.closure ((⋃ i : Fin p, (K i : Set C))ᶜ) = ⊤ :=
    closure_compl_iUnion_eq_top_of_eq_zero_one (hG.to_subgroup C) hK_ne hK_eq
  have hC_cov_n : {c : C | n ≤ (breadth p c : ℤ)} ⊆ ⋃ i, (K i : Set C) := by
    intro c hc
    have hc' : n ≤ (breadth p c : ℤ) := hc
    have hle := Int.ofNat_le.mpr (breadth_coe_le hG C c)
    have hc_ge : n ≤ (breadth p (c : G) : ℤ) := by omega
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hM_cov hc_ge)
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hC_gen_n1 : Subgroup.closure {c : C | (breadth p c : ℤ) ≤ n - 1} = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← hcompl_K_gen]
    refine Subgroup.closure_mono fun c hc ↦ ?_
    have hcM : (c : G) ∉ ⋃ i, (M i : Set G) := fun hmem ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
      exact hc (Set.mem_iUnion.mpr ⟨i, hi⟩)
    have hc_lt : ¬ (n ≤ (breadth p (c : G) : ℤ)) := fun hge ↦ hcM (hM_cov hge)
    have hle := Int.ofNat_le.mpr (breadth_coe_le hG C c)
    simp only [Set.mem_ofPred_eq]
    omega
  exact ⟨M, C, hM_cov, hC_idx, hK_ne, hK_eq, hC_cov_n, hC_gen_n1⟩

private lemma exists_relCommCentralizer_cover_of_ne_top
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {n : ℤ} {M : Fin p → Subgroup G}
    (hM_cov : {x : G | n ≤ (breadth p x : ℤ)} ⊆ ⋃ i, (M i : Set G))
    {C : Subgroup G} [⁅C, C⁆.Normal] (hC_idx : C.index = p)
    (hK_ne : ∀ i, (M i).subgroupOf C ≠ ⊤)
    (hK_eq : (M ⟨0, (Fact.out : p.Prime).pos⟩).subgroupOf C =
      (M ⟨1, (Fact.out : p.Prime).one_lt⟩).subgroupOf C)
    (hY_top : relCommCentralizer C ≠ ⊤) :
    ∃ L : Fin p → Subgroup C,
      L ⟨0, (Fact.out : p.Prime).pos⟩ = relCommCentralizer C ∧
      (∀ i, L i ≠ ⊤) ∧
      ({c : C | n - 1 ≤ (breadth p c : ℤ)} ⊆ ⋃ i, (L i : Set C)) ∧
      (∀ c : C, c ∉ ⋃ i, (L i : Set C) → (breadth p c : ℤ) ≤ n - 2) := by
  have hp : p.Prime := Fact.out
  let i₀ : Fin p := ⟨0, hp.pos⟩
  let i₁ : Fin p := ⟨1, hp.one_lt⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  let K : Fin p → Subgroup C := fun i ↦ (M i).subgroupOf C
  have hK01 : K i₀ = K i₁ := hK_eq
  let Y : Subgroup C := relCommCentralizer C
  let L : Fin p → Subgroup C := fun i ↦ if i = i₀ then Y else K i
  have hL_ne : ∀ i, L i ≠ ⊤ := fun i ↦ by
    dsimp [L]
    split_ifs
    · exact hY_top
    · exact hK_ne i
  have hL_iUnion : (⋃ i, (L i : Set C)) = (Y : Set C) ∪ ⋃ i, (K i : Set C) := by
    ext c
    simp only [Set.mem_iUnion, Set.mem_union, SetLike.mem_coe]
    constructor
    · rintro ⟨i, hi⟩
      dsimp [L] at hi
      split_ifs at hi
      · exact Or.inl hi
      · exact Or.inr ⟨i, hi⟩
    · rintro (hcY | ⟨i, hi⟩)
      · exact ⟨i₀, by dsimp [L]; exact hcY⟩
      · by_cases hi0 : i = i₀
        · refine ⟨i₁, ?_⟩
          dsimp [L]
          split_ifs with h
          · exact absurd h hi₀₁.symm
          · exact hK01 ▸ (hi0 ▸ hi)
        · refine ⟨i, ?_⟩
          dsimp [L]
          split_ifs
          exact hi
  have hC_cov_n1 : {c : C | n - 1 ≤ (breadth p c : ℤ)} ⊆ ⋃ i, (L i : Set C) := by
    intro c hc
    rw [hL_iUnion]
    by_cases hcY : c ∈ Y
    · exact Or.inl hcY
    · apply Or.inr
      have hlt := breadth_lt_of_notMem_relCommCentralizer hG hC_idx hcY
      have hge : n ≤ (breadth p (c : G) : ℤ) := by
        simp only [Set.mem_ofPred_eq] at hc
        omega
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hM_cov hge)
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hL_compl_le : ∀ c : C, c ∉ ⋃ i, (L i : Set C) → (breadth p c : ℤ) ≤ n - 2 := by
    intro c hc
    rw [hL_iUnion] at hc
    have hcY : c ∉ Y := fun h ↦ hc (Or.inl h)
    have hcK : c ∉ ⋃ i, (K i : Set C) := fun h ↦ hc (Or.inr h)
    have hlt := Int.ofNat_lt.mpr (breadth_lt_of_notMem_relCommCentralizer hG hC_idx hcY)
    have hcM : (c : G) ∉ ⋃ i, (M i : Set G) := fun hmem ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
      exact hcK (Set.mem_iUnion.mpr ⟨i, hi⟩)
    have hc_lt : ¬ (n ≤ (breadth p (c : G) : ℤ)) := fun hge ↦ hcM (hM_cov hge)
    omega
  exact ⟨L, by simp [L, i₀, Y], hL_ne, hC_cov_n1, hL_compl_le⟩

private lemma exists_notMem_and_breadth_le_of_closure_eq_top
    {p : ℕ} {G : Type*} [Group G]
    {C : Subgroup G} (hC : C ≠ ⊤) {k : ℤ}
    (hgen : Subgroup.closure {x : G | (breadth p x : ℤ) ≤ k} = ⊤) :
    ∃ a : G, a ∉ C ∧ (breadth p a : ℤ) ≤ k := by
  by_contra! hall
  have hsub : {x : G | (breadth p x : ℤ) ≤ k} ⊆ C :=
    fun x hx ↦ not_not.mp fun hC' ↦ absurd (hall x hC') (not_lt.mpr hx)
  have htop_le : (⊤ : Subgroup G) ≤ C := by
    rw [← hgen, Subgroup.closure_le]
    exact hsub
  exact hC (le_antisymm le_top htop_le)

private lemma log_card_commutator_le_of_prime_subgroup_cover_aux
    {p : ℕ} [Fact p.Prime] :
    ∀ (m : ℕ) {G : Type*} [Group G] [Finite G],
      Nat.card G = m → IsPGroup p G → ∀ {n k : ℤ}, n ≤ k + 1 →
      ∀ {H : Fin p → Subgroup G}, (∀ i, H i ≠ ⊤) →
      {x : G | n ≤ (breadth p x : ℤ)} ⊆ ⋃ i, (H i : Set G) →
      Subgroup.closure {x : G | (breadth p x : ℤ) ≤ k} = ⊤ →
      (Nat.log p (Nat.card (commutator G)) : ℤ) ≤ ((n - 1) * (n - 2)) / 2 + k := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro G _ _ hcard hG n k hnk H hH hcov hgen
    have hp : p.Prime := Fact.out
    have hk0 : 0 ≤ k := nonneg_k_of_closure_breadth_le_eq_top hH hgen
    have hquad0 : 0 ≤ ((n - 1) * (n - 2)) / 2 := int_ediv_two_nonneg n
    by_cases hcyc : IsCyclic G
    · rw [log_card_commutator_eq_zero_of_isCyclic p]
      omega
    by_cases hn1 : n ≤ 1
    · rw [log_card_commutator_eq_zero_of_prime_subgroup_cover_le_one hG hn1 hH hcov]
      omega
    have hn2 : 2 ≤ n := by omega
    obtain ⟨M, C, hM_cov, hC_idx, hK_ne, hK_eq, hC_cov_n, hC_gen_n1⟩ :=
      exists_index_eq_prime_and_subgroupOf_cover_of_not_isCyclic hG hcyc hH hcov
    have hC_lt_m : Nat.card ↥C < m := by
      have hmul : Nat.card ↥C * p = m := by rw [← hC_idx, C.card_mul_index, hcard]
      have hpos : 0 < Nat.card ↥C := Nat.card_pos
      have hp2 := hp.two_le
      nlinarith
    have hGC : IsPGroup p ↥C := hG.to_subgroup C
    have hCC_norm : ⁅C, C⁆.Normal := commutator_normal_of_index_eq_prime hG hC_idx
    have hC_gen_k : Subgroup.closure {c : C | (breadth p c : ℤ) ≤ k} = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← hC_gen_n1]
      refine Subgroup.closure_mono fun c hc ↦ ?_
      simp only [Set.mem_ofPred_eq] at hc ⊢
      omega
    by_cases hY_top : relCommCentralizer C = ⊤
    · rw [natCard_commutator_eq_of_relCommCentralizer_eq_top hG hC_idx hY_top]
      exact ih (Nat.card ↥C) hC_lt_m rfl hGC hnk hK_ne hC_cov_n hC_gen_k
    · obtain ⟨L, hL₀, hL_ne, hC_cov_n1, hL_compl_le⟩ :=
        exists_relCommCentralizer_cover_of_ne_top hG hM_cov hC_idx hK_ne hK_eq hY_top
      have hC_ne_top : C ≠ ⊤ := fun htop ↦ hp.ne_one (by rw [← hC_idx, htop, Subgroup.index_top])
      obtain ⟨a, ha_notC, ha_breadth⟩ :=
        exists_notMem_and_breadth_le_of_closure_eq_top hC_ne_top hgen
      rcases index_eq_prime_or_sq_le_of_ne_top hGC hY_top with hY_idx | hp2_le
      · by_cases hk2 : 2 ≤ k
        · have hIH := ih (Nat.card ↥C) hC_lt_m rfl hGC
            (by omega : n - 1 ≤ (n - 1) + 1) hL_ne hC_cov_n1 hC_gen_n1
          have hsucc := Int.ofNat_le.mpr
            (log_card_commutator_le_succ_of_relCommCentralizer_index_eq_prime hG hC_idx hY_idx)
          have hstep := int_ediv_step n
          have hlin : (n - 1 - 1) * (n - 1 - 2) = (n - 2) * (n - 3) := by ring
          rw [hlin] at hIH
          omega
        · have hlogC : Nat.log p (Nat.card (commutator C)) = 0 :=
            log_card_commutator_eq_zero_of_prime_subgroup_cover_le_one hGC (by omega) hL_ne
              hC_cov_n1
          have hlemma1 := Int.ofNat_le.mpr
            (log_card_commutator_le_breadth_add_of_index_eq_prime hG hC_idx ha_notC)
          rw [hlogC] at hlemma1
          omega
      · have hL₀_idx : p ^ 2 ≤ (L ⟨0, hp.pos⟩).index := hL₀ ▸ hp2_le
        have hcompl_L_gen : Subgroup.closure ((⋃ i, (L i : Set C))ᶜ) = ⊤ :=
          closure_compl_iUnion_eq_top_of_exists_sq_le_index hGC hL_ne hL₀_idx
        have hC_gen_n2 : Subgroup.closure {c : C | (breadth p c : ℤ) ≤ n - 2} = ⊤ := by
          refine le_antisymm le_top ?_
          rw [← hcompl_L_gen]
          exact Subgroup.closure_mono fun c hc ↦ hL_compl_le c hc
        have hIH := ih (Nat.card ↥C) hC_lt_m rfl hGC
          (by omega : n - 1 ≤ (n - 2) + 1) hL_ne hC_cov_n1 hC_gen_n2
        have hlin : (n - 1 - 1) * (n - 1 - 2) = (n - 2) * (n - 3) := by ring
        rw [hlin] at hIH
        have hstep := int_ediv_step n
        have hlemma1 := Int.ofNat_le.mpr
          (log_card_commutator_le_breadth_add_of_index_eq_prime hG hC_idx ha_notC)
        omega

/-! ### 2. Main Subgroup-Covering Bounds and Wiegold's Conjecture -/

/-- If a finite $p$-group $G$ satisfies $n \le k + 1$ for integers $n, k$, the elements of breadth
at least $n$ are covered by $p$ proper subgroups of $G$, and the elements of breadth at most $k$
generate $G$, then $\log_p |G'| \le \frac{(n - 1)(n - 2)}{2} + k$. -/
theorem log_card_commutator_le_of_prime_subgroup_cover
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {n k : ℤ} (hnk : n ≤ k + 1)
    {H : Fin p → Subgroup G} (hH : ∀ i, H i ≠ ⊤)
    (hcov : {x : G | n ≤ (breadth p x : ℤ)} ⊆ ⋃ i, (H i : Set G))
    (hgen : Subgroup.closure {x : G | (breadth p x : ℤ) ≤ k} = ⊤) :
    (Nat.log p (Nat.card (commutator G)) : ℤ) ≤ ((n - 1) * (n - 2)) / 2 + k :=
  log_card_commutator_le_of_prime_subgroup_cover_aux (Nat.card G) rfl hG hnk hH hcov hgen

/-- If a finite $p$-group $G$ satisfies $n \le k + 1$ for integers $n, k$, the elements of breadth
at least $n$ are covered by two proper subgroups $H_1, H_2 < G$, and the elements of breadth at most
$k$ generate $G$, then $\log_p |G'| \le \frac{(n - 1)(n - 2)}{2} + k$. -/
theorem log_card_commutator_le_of_two_subgroup_cover
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {n k : ℤ} (hnk : n ≤ k + 1)
    {H₁ H₂ : Subgroup G} (hH₁ : H₁ ≠ ⊤) (hH₂ : H₂ ≠ ⊤)
    (hcov : {x : G | n ≤ (breadth p x : ℤ)} ⊆ (H₁ : Set G) ∪ H₂)
    (hgen : Subgroup.closure {x : G | (breadth p x : ℤ) ≤ k} = ⊤) :
    (Nat.log p (Nat.card (commutator G)) : ℤ) ≤ ((n - 1) * (n - 2)) / 2 + k := by
  have hp : p.Prime := Fact.out
  let H : Fin p → Subgroup G := fun i ↦ if i.1 = 0 then H₁ else H₂
  have hH : ∀ i, H i ≠ ⊤ := fun i ↦ by
    dsimp [H]
    split_ifs
    · exact hH₁
    · exact hH₂
  have hcov' : {x : G | n ≤ (breadth p x : ℤ)} ⊆ ⋃ i, (H i : Set G) := by
    refine hcov.trans ?_
    rintro x (hx₁ | hx₂)
    · exact Set.mem_iUnion.mpr ⟨⟨0, hp.pos⟩, by simpa [H]⟩
    · exact Set.mem_iUnion.mpr ⟨⟨1, hp.one_lt⟩, by simpa [H]⟩
  exact log_card_commutator_le_of_prime_subgroup_cover hG hnk hH hcov' hgen

/-- If $G$ is a finite $p$-group with $|G'| > p^{n(n-1)/2}$ ($n \in \mathbb{N}$), then the set of
elements of breadth at least $n$ cannot be covered by $p$ proper subgroups of $G$, one of which has
index at least $p^2$ in $G$. -/
theorem not_covered_by_prime_proper_subgroups_with_sq_index
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {n : ℕ}
    (hcomm : p ^ (n * (n - 1) / 2) < Nat.card (commutator G)) :
    ¬ ∃ (H : Fin p → Subgroup G) (i₀ : Fin p),
        (∀ i, H i ≠ ⊤) ∧ p ^ 2 ≤ (H i₀).index ∧
        {x : G | n ≤ breadth p x} ⊆ ⋃ i, (H i : Set G) := by
  rintro ⟨H, i₀, hH, hi₀, hcov⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · apply iUnion_proper_subgroup_ne_univ_of_card_le hG
      (by rw [Fintype.card_fin] : Fintype.card (Fin p) ≤ p) hH
    refine Set.eq_univ_of_univ_subset fun x _ ↦ hcov (Nat.zero_le (breadth p x))
  · have hcompl_gen : Subgroup.closure ((⋃ i, (H i : Set G))ᶜ) = ⊤ :=
      closure_compl_iUnion_eq_top_of_exists_sq_le_index hG hH hi₀
    have hgen : Subgroup.closure {x : G | (breadth p x : ℤ) ≤ (n : ℤ) - 1} = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← hcompl_gen]
      refine Subgroup.closure_mono fun x hx ↦ ?_
      have hnot : ¬ (n ≤ breadth p x) := fun hge ↦ hx (hcov hge)
      simp only [Set.mem_ofPred_eq]
      omega
    have hcovZ : {x : G | (n : ℤ) ≤ (breadth p x : ℤ)} ⊆ ⋃ i, (H i : Set G) := fun x hx ↦
      hcov (Int.ofNat_le.mp hx)
    have hbound := log_card_commutator_le_of_prime_subgroup_cover hG (n := (n : ℤ))
      (k := (n : ℤ) - 1) (by omega) hH hcovZ hgen
    rw [int_ediv_nat_eq hn] at hbound
    have hlog_lt : n * (n - 1) / 2 < Nat.log p (Nat.card (commutator G)) :=
      (pow_lt_natCard_commutator_iff hG _).mp hcomm
    omega

/-- If $G$ is a finite $p$-group with $|G'| > p^{n(n-1)/2}$ ($n \in \mathbb{N}$), then the set of
elements of breadth at least $n$ cannot be covered by $p - 1$ proper subgroups of $G$. -/
theorem not_covered_by_pred_prime_proper_subgroups
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {n : ℕ}
    (hcomm : p ^ (n * (n - 1) / 2) < Nat.card (commutator G)) :
    ¬ ∃ H : Fin (p - 1) → Subgroup G,
        (∀ i, H i ≠ ⊤) ∧ {x : G | n ≤ breadth p x} ⊆ ⋃ i, (H i : Set G) := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  rintro ⟨H, hH, hcov⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · apply iUnion_proper_subgroup_ne_univ_of_card_le hG
      (by rw [Fintype.card_fin]; omega : Fintype.card (Fin (p - 1)) ≤ p) hH
    refine Set.eq_univ_of_univ_subset fun x _ ↦ hcov (Nat.zero_le (breadth p x))
  · have hcompl_gen : Subgroup.closure ((⋃ i, (H i : Set G))ᶜ) = ⊤ :=
      closure_compl_iUnion_eq_top_of_card_lt hG
        (by rw [Fintype.card_fin]; omega : Fintype.card (Fin (p - 1)) < p) hH
    have hgen : Subgroup.closure {x : G | (breadth p x : ℤ) ≤ (n : ℤ) - 1} = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← hcompl_gen]
      refine Subgroup.closure_mono fun x hx ↦ ?_
      have hnot : ¬ (n ≤ breadth p x) := fun hge ↦ hx (hcov hge)
      simp only [Set.mem_ofPred_eq]
      omega
    let j₀ : Fin (p - 1) := ⟨0, Nat.sub_pos_of_lt hp.one_lt⟩
    let H' : Fin p → Subgroup G := fun i ↦ if h : i.1 < p - 1 then H ⟨i.1, h⟩ else H j₀
    have hH' : ∀ i, H' i ≠ ⊤ := fun i ↦ by
      dsimp [H']
      split_ifs
      · exact hH _
      · exact hH j₀
    have hcovZ : {x : G | (n : ℤ) ≤ (breadth p x : ℤ)} ⊆ ⋃ i, (H' i : Set G) := by
      intro x hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov (Int.ofNat_le.mp hx))
      refine Set.mem_iUnion.mpr ⟨⟨j.1, by omega⟩, ?_⟩
      dsimp [H']
      split_ifs with hlt
      · exact hj
      · exact absurd j.isLt hlt
    have hbound := log_card_commutator_le_of_prime_subgroup_cover hG (n := (n : ℤ))
      (k := (n : ℤ) - 1) (by omega) hH' hcovZ hgen
    rw [int_ediv_nat_eq hn] at hbound
    have hlog_lt : n * (n - 1) / 2 < Nat.log p (Nat.card (commutator G)) :=
      (pow_lt_natCard_commutator_iff hG _).mp hcomm
    omega

/-- If $p \ne 2$ is prime and $G$ is a finite $p$-group with $|G'| > p^{n(n-1)/2}$
($n \in \mathbb{N}$), then the set of elements of breadth at least $n$ cannot be covered by two
proper subgroups of $G$. -/
theorem not_covered_by_two_proper_subgroups_of_ne_two
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {n : ℕ}
    (hcomm : p ^ (n * (n - 1) / 2) < Nat.card (commutator G))
    {H₁ H₂ : Subgroup G} (hH₁ : H₁ ≠ ⊤) (hH₂ : H₂ ≠ ⊤) :
    ¬ ({x : G | n ≤ breadth p x} ⊆ (H₁ : Set G) ∪ H₂) := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have hp2 := hp_prime.two_le
    omega
  intro hcov
  apply not_covered_by_pred_prime_proper_subgroups hG hcomm
  let H : Fin (p - 1) → Subgroup G := fun i ↦ if i.1 = 0 then H₁ else H₂
  refine ⟨H, fun i ↦ ?_, ?_⟩
  · dsimp [H]
    split_ifs
    · exact hH₁
    · exact hH₂
  · refine hcov.trans ?_
    rintro x (hx₁ | hx₂)
    · exact Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, by simpa [H]⟩
    · exact Set.mem_iUnion.mpr ⟨⟨1, by omega⟩, by simpa [H]⟩

/-- If $G$ is a finite $2$-group with $|G'| > 2^{n(n-1)/2}$ ($n \in \mathbb{N}$), then the set of
elements of breadth at least $n$ cannot be covered by two proper subgroups of $G$, at least one of
which has index at least $4$ in $G$. -/
theorem not_covered_by_two_proper_subgroups_of_two_group
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup 2 G) {n : ℕ}
    (hcomm : 2 ^ (n * (n - 1) / 2) < Nat.card (commutator G))
    {H₁ H₂ : Subgroup G} (hH₁ : H₁ ≠ ⊤) (hH₂ : H₂ ≠ ⊤)
    (hind : 4 ≤ H₁.index ∨ 4 ≤ H₂.index) :
    ¬ ({x : G | n ≤ breadth 2 x} ⊆ (H₁ : Set G) ∪ H₂) := by
  intro hcov
  apply not_covered_by_prime_proper_subgroups_with_sq_index hG hcomm
  let H : Fin 2 → Subgroup G := ![H₁, H₂]
  have hH : ∀ i, H i ≠ ⊤ := Fin.forall_fin_two.mpr ⟨hH₁, hH₂⟩
  have hcov' : {x : G | n ≤ breadth 2 x} ⊆ ⋃ i, (H i : Set G) := by
    refine hcov.trans ?_
    rintro x (hx₁ | hx₂)
    · exact Set.mem_iUnion.mpr ⟨0, hx₁⟩
    · exact Set.mem_iUnion.mpr ⟨1, hx₂⟩
  rcases hind with h4₁ | h4₂
  · exact ⟨H, 0, hH, h4₁, hcov'⟩
  · exact ⟨H, 1, hH, h4₂, hcov'⟩

/-- **Wiegold's conjecture**: if $G$ is a finite $p$-group ($p$ prime) with
$|G'| > p^{n(n-1)/2}$ ($n \in \mathbb{N}$), then $G$ is generated by its elements of breadth at
least $n$. -/
theorem closure_breadth_ge_eq_top
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {n : ℕ}
    (hcomm : p ^ (n * (n - 1) / 2) < Nat.card (commutator G)) :
    Subgroup.closure {x : G | n ≤ breadth p x} = ⊤ := by
  by_contra hne
  let K : Subgroup G := Subgroup.closure {x : G | n ≤ breadth p x}
  have hsub : {x : G | n ≤ breadth p x} ⊆ (K : Set G) ∪ K :=
    fun x hx ↦ Or.inl (Subgroup.subset_closure hx)
  by_cases hp2 : p = 2
  · subst hp2
    have h1_lt : 1 < Nat.card (commutator G) :=
      lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) hcomm
    have h4_le : 4 ≤ Nat.card G := by
      by_contra hlt
      obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hG
      have hm_lt : 2 ^ m < 4 := hm ▸ (not_le.mp hlt)
      have hm1 : m ≤ 1 := by
        by_contra hm2
        have h4 : 4 ≤ 2 ^ m := by
          calc
            4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with rfl | rfl
      · have hcard1 : Nat.card G ≤ 1 := by rw [hm, pow_zero]
        have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp hcard1
        have : IsMulCommutative G := ⟨⟨fun a b ↦ Subsingleton.elim _ _⟩⟩
        have h0 := log_card_commutator_eq_zero_of_isMulCommutative 2 (G := G)
        have hlt0 := (pow_lt_natCard_commutator_iff hG 0).mp (by simp only [pow_zero]; exact h1_lt)
        omega
      · have hcard2 : Nat.card G = 2 := by rw [hm, pow_one]
        have : IsCyclic G := isCyclic_of_prime_card hcard2
        have h0 := log_card_commutator_eq_zero_of_isCyclic 2 (G := G)
        have hlt0 := (pow_lt_natCard_commutator_iff hG 0).mp (by simp only [pow_zero]; exact h1_lt)
        omega
    have hbot_idx : 4 ≤ (⊥ : Subgroup G).index := by
      rwa [Subgroup.index_bot]
    have hbot_ne : (⊥ : Subgroup G) ≠ ⊤ := fun htop ↦ by
      have h1 : (⊥ : Subgroup G).index = 1 := by rw [htop, Subgroup.index_top]
      omega
    have hsub' : {x : G | n ≤ breadth 2 x} ⊆ (K : Set G) ∪ ((⊥ : Subgroup G) : Set G) :=
      fun x hx ↦ Or.inl (Subgroup.subset_closure hx)
    exact not_covered_by_two_proper_subgroups_of_two_group hG hcomm hne hbot_ne
      (Or.inr hbot_idx) hsub'
  · exact not_covered_by_two_proper_subgroups_of_ne_two hp2 hG hcomm hne hne hsub

/-- **Vaughan-Lee's theorem**: if $G$ is a finite $p$-group ($p$ prime) with
$|G'| > p^{n(n-1)/2}$ ($n \in \mathbb{N}$), then $G$ contains an element of breadth at least
$n$. -/
theorem exists_breadth_ge
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {n : ℕ}
    (hcomm : p ^ (n * (n - 1) / 2) < Nat.card (commutator G)) :
    ∃ x : G, n ≤ breadth p x := by
  have hp : p.Prime := Fact.out
  have h1_lt : 1 < Nat.card (commutator G) :=
    lt_of_le_of_lt (Nat.one_le_pow _ _ hp.pos) hcomm
  have hne_bot : (⊤ : Subgroup G) ≠ ⊥ := fun htop ↦ by
    have hcard_top : Nat.card (⊤ : Subgroup G) = 1 := by rw [htop, Subgroup.card_bot]
    have hle : Nat.card (commutator G) ≤ 1 := by
      rw [← hcard_top]
      exact Subgroup.card_le_of_le le_top
    omega
  by_contra! hempty
  have hset : {x : G | n ≤ breadth p x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hempty x
  have htop := closure_breadth_ge_eq_top hG hcomm
  rw [hset, Subgroup.closure_empty] at htop
  exact hne_bot htop.symm

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma commutator_prod_eq {A B : Type*} [Group A] [Group B] :
    commutator (A × B) = (commutator A).prod (commutator B) := by
  refine le_antisymm (Subgroup.commutator_le.mpr ?_) ?_
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _
    exact ⟨Subgroup.commutator_mem_commutator (Subgroup.mem_top a₁) (Subgroup.mem_top a₂),
      Subgroup.commutator_mem_commutator (Subgroup.mem_top b₁) (Subgroup.mem_top b₂)⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hinl : (commutator A).map (MonoidHom.inl A B) ≤ commutator (A × B) := by
      rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    have hinr : (commutator B).map (MonoidHom.inr A B) ≤ commutator (A × B) := by
      rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    have hx1 : (x, (1 : B)) ∈ commutator (A × B) := hinl ⟨x, hx, rfl⟩
    have h1y : ((1 : A), y) ∈ commutator (A × B) := hinr ⟨y, hy, rfl⟩
    have hmul : (x, (1 : B)) * ((1 : A), y) = (x, y) := by ext <;> simp
    rw [← hmul]
    exact mul_mem hx1 h1y

/-- For every $p \in \mathbb{N}$,
`TauCeti.HeisenbergGroup (ZMod p) × TauCeti.HeisenbergGroup (ZMod p)` satisfies `IsPGroup p`
(with cardinality $p^6$). -/
theorem isPGroup_heisenberg_prod {p : ℕ} :
    IsPGroup p (TauCeti.HeisenbergGroup (ZMod p) × TauCeti.HeisenbergGroup (ZMod p)) :=
  IsPGroup.of_card (n := 6) (by
    rw [Nat.card_prod, TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]
    ring)

/-- For every $p \in \mathbb{N}$, the derived subgroup of
`TauCeti.HeisenbergGroup (ZMod p) × TauCeti.HeisenbergGroup (ZMod p)` has `Nat.card` equal to
$p^2$. -/
theorem natCard_commutator_heisenberg_prod {p : ℕ} :
    Nat.card (commutator
      (TauCeti.HeisenbergGroup (ZMod p) × TauCeti.HeisenbergGroup (ZMod p))) = p ^ 2 := by
  let H := TauCeti.HeisenbergGroup (ZMod p)
  have hprod_equiv : ↥((commutator H).prod (commutator H)) ≃
      ↥(commutator H) × ↥(commutator H) :=
    { toFun := fun u ↦ (⟨u.1.1, u.2.1⟩, ⟨u.1.2, u.2.2⟩)
      invFun := fun v ↦ ⟨(v.1.1, v.2.1), ⟨v.1.2, v.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hz_equiv : ↥(TauCeti.HeisenbergGroup.zAxis (R := ZMod p)) ≃ ZMod p :=
    { toFun := fun a ↦ a.1.z
      invFun := fun z ↦ ⟨⟨0, 0, z⟩, TauCeti.HeisenbergGroup.mem_zAxis_iff.mpr ⟨rfl, rfl⟩⟩
      left_inv := fun a ↦ Subtype.ext (TauCeti.HeisenbergGroup.ext
        (TauCeti.HeisenbergGroup.mem_zAxis_iff.mp a.2).1.symm
        (TauCeti.HeisenbergGroup.mem_zAxis_iff.mp a.2).2.symm rfl)
      right_inv := fun _ ↦ rfl }
  have hcard_H : Nat.card (commutator H) = p := by
    rw [TauCeti.HeisenbergGroup.commutator_eq_zAxis, Nat.card_congr hz_equiv, Nat.card_zmod]
  rw [commutator_prod_eq, Nat.card_congr hprod_equiv, Nat.card_prod, hcard_H, sq]

/-- Intended-domain witness: for every prime $p$, the elements of breadth at least $2$ in
`TauCeti.HeisenbergGroup (ZMod p) × TauCeti.HeisenbergGroup (ZMod p)` generate the group. -/
theorem closure_breadth_two_heisenberg_prod {p : ℕ} [Fact p.Prime] :
    Subgroup.closure
      {x : TauCeti.HeisenbergGroup (ZMod p) × TauCeti.HeisenbergGroup (ZMod p) |
        2 ≤ breadth p x} = ⊤ := by
  have hp : p.Prime := Fact.out
  refine closure_breadth_ge_eq_top isPGroup_heisenberg_prod ?_
  rw [natCard_commutator_heisenberg_prod]
  simpa using Nat.pow_lt_pow_right hp.one_lt (by decide : 1 < 2)

/-- Intended-domain witness: for every odd prime $p \ne 2$, the elements of breadth at least $2$ in
`TauCeti.HeisenbergGroup (ZMod p) × TauCeti.HeisenbergGroup (ZMod p)` cannot be covered by two
proper subgroups. -/
theorem not_covered_by_two_proper_subgroups_heisenberg_prod
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {H₁ H₂ : Subgroup (TauCeti.HeisenbergGroup (ZMod p) × TauCeti.HeisenbergGroup (ZMod p))}
    (hH₁ : H₁ ≠ ⊤) (hH₂ : H₂ ≠ ⊤) :
    ¬ ({x : TauCeti.HeisenbergGroup (ZMod p) × TauCeti.HeisenbergGroup (ZMod p) |
        2 ≤ breadth p x} ⊆ (H₁ : Set _) ∪ H₂) := by
  have hp_prime : p.Prime := Fact.out
  refine not_covered_by_two_proper_subgroups_of_ne_two hp isPGroup_heisenberg_prod ?_ hH₁ hH₂
  rw [natCard_commutator_heisenberg_prod]
  simpa [sq] using Nat.mul_lt_mul_of_pos_left hp_prime.one_lt hp_prime.pos

/-- The derived subgroup of `DihedralGroup 8` has order $4$. -/
theorem natCard_commutator_dihedralGroup_eight :
    Nat.card (commutator (DihedralGroup 8)) = 4 := by
  rw [DihedralGroup.commutator_eq_zpowers_r_two, Nat.card_zpowers, DihedralGroup.orderOf_r]
  decide

private def dihedralEightRot : Subgroup (DihedralGroup 8) where
  carrier := {x | ∃ i, x = DihedralGroup.r i}
  mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, rfl⟩
  one_mem' := ⟨0, rfl⟩
  inv_mem' := by rintro _ ⟨i, rfl⟩; exact ⟨-i, rfl⟩

private lemma dihedralEightRot_index : dihedralEightRot.index = 2 := by
  let e : ZMod 8 ≃ ↥dihedralEightRot :=
    { toFun := fun i ↦ ⟨DihedralGroup.r i, i, rfl⟩
      invFun := fun x ↦ Classical.choose x.2
      left_inv := fun i ↦ DihedralGroup.r.inj
        (Classical.choose_spec (⟨i, rfl⟩ : ∃ j, DihedralGroup.r i = DihedralGroup.r j)).symm
      right_inv := fun x ↦ Subtype.ext (Classical.choose_spec x.2).symm }
  have hcard_rot : Nat.card ↥dihedralEightRot = 8 := by
    rw [← Nat.card_congr e, Nat.card_zmod]
  have hmul := dihedralEightRot.card_mul_index
  rw [hcard_rot, DihedralGroup.nat_card] at hmul
  omega

private lemma breadth_dihedralEight_r_le_one (i : ZMod 8) :
    breadth 2 (DihedralGroup.r i) ≤ 1 := by
  rw [breadth_le_iff _root_.isPGroup_two_dihedralGroup_eight _ 1, pow_one]
  have hle :
      dihedralEightRot ≤ Subgroup.centralizer ({DihedralGroup.r i} : Set (DihedralGroup 8)) := by
    rintro _ ⟨j, rfl⟩
    rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, DihedralGroup.r_mul_r,
      DihedralGroup.r_mul_r, add_comm]
  have hmul := dihedralEightRot.relIndex_mul_index hle
  rw [dihedralEightRot_index] at hmul
  have hpos : 0 < (Subgroup.centralizer ({DihedralGroup.r i} : Set (DihedralGroup 8))).index :=
    Subgroup.index_pos
  exact Nat.le_of_dvd (by decide) ⟨_, by rw [mul_comm]; exact hmul.symm⟩

private lemma breadth_dihedralEight_sr_le_two (i : ZMod 8) :
    breadth 2 (DihedralGroup.sr i) ≤ 2 := by
  rw [breadth_le_iff _root_.isPGroup_two_dihedralGroup_eight _ 2]
  let Z := Subgroup.centralizer ({DihedralGroup.sr i} : Set (DihedralGroup 8))
  have h1Z : (1 : DihedralGroup 8) ∈ Z := one_mem Z
  have hr4Z : DihedralGroup.r 4 ∈ Z := by
    rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, DihedralGroup.sr_mul_r,
      DihedralGroup.r_mul_sr, sub_eq_add_neg, show (-4 : ZMod 8) = 4 by decide]
  have hsrZ : DihedralGroup.sr i ∈ Z := by
    rw [Subgroup.mem_centralizer_singleton_iff]
  have hprodZ : DihedralGroup.r 4 * DihedralGroup.sr i ∈ Z := Z.mul_mem hr4Z hsrZ
  let f : Fin 4 → ↥Z
    | 0 => ⟨1, h1Z⟩
    | 1 => ⟨DihedralGroup.r 4, hr4Z⟩
    | 2 => ⟨DihedralGroup.sr i, hsrZ⟩
    | 3 => ⟨DihedralGroup.r 4 * DihedralGroup.sr i, hprodZ⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have hval := congrArg Subtype.val hab
    fin_cases a <;> fin_cases b <;> dsimp [f] at hval
    · rfl
    · exact absurd (DihedralGroup.r.inj hval) (by decide)
    · exact absurd hval (by intro h; cases h)
    · exact absurd hval (by intro h; cases h)
    · exact absurd (DihedralGroup.r.inj hval.symm) (by decide)
    · rfl
    · exact absurd hval (by intro h; cases h)
    · exact absurd hval (by intro h; cases h)
    · exact absurd hval (by intro h; cases h)
    · exact absurd hval (by intro h; cases h)
    · rfl
    · have hs := DihedralGroup.sr.inj hval
      have h4 : (4 : ZMod 8) = 0 := by
        have hsub : i - (i - 4) = 0 := by rw [← hs]; ring
        have heq : i - (i - 4) = 4 := by ring
        exact heq ▸ hsub
      exact absurd h4 (by decide)
    · exact absurd hval (by intro h; cases h)
    · exact absurd hval (by intro h; cases h)
    · have hs := DihedralGroup.sr.inj hval.symm
      have h4 : (4 : ZMod 8) = 0 := by
        have hsub : i - (i - 4) = 0 := by rw [← hs]; ring
        have heq : i - (i - 4) = 4 := by ring
        exact heq ▸ hsub
      exact absurd h4 (by decide)
    · rfl
  have h4_le_card : 4 ≤ Nat.card ↥Z := by
    calc
      4 = Nat.card (Fin 4) := (Nat.card_fin 4).symm
      _ ≤ Nat.card ↥Z := Nat.card_le_card_of_injective f hfinj
  have hmul := Z.card_mul_index
  rw [DihedralGroup.nat_card] at hmul
  nlinarith [Subgroup.index_pos (H := Z)]

private def modTwoHom (c : ZMod 2) : DihedralGroup 8 →* Multiplicative (ZMod 2) where
  toFun
    | DihedralGroup.r i => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) i)
    | DihedralGroup.sr i =>
        Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) i + c)
  map_one' := by
    change Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) 0) = 1
    simp
  map_mul' x y := by
    have hneg : ∀ u : ZMod 2, -u = u := fun u ↦ by fin_cases u <;> rfl
    have h2c : c + c = 0 := by fin_cases c <;> rfl
    rcases x with i | i <;> rcases y with j | j <;>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, ← ofAdd_add, map_add, map_sub]
    · congr 1
      simp only [sub_eq_add_neg, hneg]
      ring
    · congr 1
      ring
    · congr 1
      simp only [sub_eq_add_neg, hneg]
      calc
        ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) j +
            ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) i
            = ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) j +
                ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) i + (c + c) := by rw [h2c, add_zero]
        _ = (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) i + c) +
              (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) j + c) := by ring

private lemma modTwoHom_surjective (c : ZMod 2) : Function.Surjective (modTwoHom c) := by
  intro y
  obtain ⟨u, rfl⟩ := Equiv.surjective Multiplicative.ofAdd y
  fin_cases u
  · refine ⟨DihedralGroup.r 0, ?_⟩
    change Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) 0) =
      Multiplicative.ofAdd 0
    rw [map_zero]
  · refine ⟨DihedralGroup.r 1, ?_⟩
    change Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) 1) =
      Multiplicative.ofAdd 1
    rw [map_one]

/-- Sharpness and equality witness on `DihedralGroup 8`: `DihedralGroup 8` is a finite $2$-group
with $|G'| = 4 > 2^{2(2-1)/2}$, its elements of breadth at most $2$ generate $G$, yet its elements
of breadth at least $2$ are covered by two proper subgroups of index $2$, achieving exact equality
$\log_2 |G'| = \frac{(n - 1)(n - 2)}{2} + k = 2$ at $n = 2, k = 2$. -/
theorem exists_two_index_two_subgroups_cover_breadth_two_dihedralGroup_eight :
    ∃ M₀ M₁ : Subgroup (DihedralGroup 8),
      M₀ ≠ ⊤ ∧ M₁ ≠ ⊤ ∧ M₀.index = 2 ∧ M₁.index = 2 ∧
      {x : DihedralGroup 8 | 2 ≤ breadth 2 x} ⊆ (M₀ : Set (DihedralGroup 8)) ∪ M₁ ∧
      Subgroup.closure {x : DihedralGroup 8 | (breadth 2 x : ℤ) ≤ 2} = ⊤ ∧
      (Nat.log 2 (Nat.card (commutator (DihedralGroup 8))) : ℤ) =
        ((2 - 1) * (2 - 2)) / 2 + 2 := by
  let M₀ : Subgroup (DihedralGroup 8) := (modTwoHom 0).ker
  let M₁ : Subgroup (DihedralGroup 8) := (modTwoHom 1).ker
  have hidx₀ : M₀.index = 2 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (modTwoHom_surjective 0),
      Subgroup.card_top, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hidx₁ : M₁.index = 2 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (modTwoHom_surjective 1),
      Subgroup.card_top, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hne₀ : M₀ ≠ ⊤ := fun h ↦ by rw [h, Subgroup.index_top] at hidx₀; omega
  have hne₁ : M₁ ≠ ⊤ := fun h ↦ by rw [h, Subgroup.index_top] at hidx₁; omega
  refine ⟨M₀, M₁, hne₀, hne₁, hidx₀, hidx₁, ?_, ?_, ?_⟩
  · intro x hx
    rcases x with i | i
    · have hle := breadth_dihedralEight_r_le_one i
      simp only [Set.mem_ofPred_eq] at hx
      omega
    · let u : ZMod 2 := ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) i
      have hu : u = 0 ∨ u = 1 := match u with
        | ⟨0, _⟩ => Or.inl rfl
        | ⟨1, _⟩ => Or.inr rfl
      rcases hu with hu | hu
      · refine Or.inl ?_
        change modTwoHom 0 (DihedralGroup.sr i) = 1
        change Multiplicative.ofAdd (u + 0) = Multiplicative.ofAdd 0
        rw [hu, add_zero]
      · refine Or.inr ?_
        change modTwoHom 1 (DihedralGroup.sr i) = 1
        change Multiplicative.ofAdd (u + 1) = Multiplicative.ofAdd 0
        rw [hu]
        decide
  · refine (Subgroup.eq_top_iff' _).mpr fun x ↦ Subgroup.subset_closure ?_
    simp only [Set.mem_ofPred_eq]
    rcases x with i | i
    · have hle := breadth_dihedralEight_r_le_one i
      omega
    · have hle := breadth_dihedralEight_sr_le_two i
      omega
  · rw [natCard_commutator_dihedralGroup_eight]
    decide

end Witnesses

end Papers.arxiv_1804_01745

end

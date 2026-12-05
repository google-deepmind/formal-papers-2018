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

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Classical Communication Complexity Protocols for the List Problem

This module formalizes Witsenhausen's one-round characterization, Orlitsky's lower and two-round
upper bounds, and the Naor–Orlitsky–Shor four-round upper bound for the list problem from
Section 4.1 of Briët, Buhrman, Leung, Piovesan, and Speelman, *"Round elimination in exact
communication complexity"* (`arXiv:1812.09290`).

## Main results
* `Papers.arxiv_1812_09290.oneRoundClassicalCC_list`: Witsenhausen's characterization
  `C_1(L-list) = ⌈log₂ χ(G_L)⌉`.
* `Papers.arxiv_1812_09290.classicalCC_list_lower_bound`: Orlitsky's lower bound
  `C(L-list) ≥ max(log₂ log₂ χ(G_L), log₂ ω(L))` (`thm:lb-classical`).
* `Papers.arxiv_1812_09290.twoRoundClassicalCC_list_upper_bound`: Orlitsky's two-round
  perfect-hashing upper bound `C_2(L-list) ≤ log₂ log₂ χ(G_L) + 3 log₂ ω(L) + 4` (`thm:2-rounds`).
* `Papers.arxiv_1812_09290.fourRoundClassicalCC_list_upper_bound`: Naor–Orlitsky–Shor's
  four-round upper bound `C_4(L-list) ≤ log₂ log₂ χ(G_L) + 2 log₂ ω(L) + 3 log₂ log₂ ω(L) + 7`
  (`thm:4-rounds`).
-/

public section

namespace Papers.arxiv_1812_09290

/-! ### 1. Elementary Helpers for Binary Encoding and `Nat.clog` -/

section Helpers

private def encodeBits (b : ℕ) (v : ℕ) : Fin b → Bool :=
  fun i ↦ Nat.testBit v i.val

private theorem encodeBits_inj {b v₁ v₂ : ℕ} (hv₁ : v₁ < 2 ^ b) (hv₂ : v₂ < 2 ^ b)
    (heq : encodeBits b v₁ = encodeBits b v₂) : v₁ = v₂ := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  by_cases hi : i < b
  · exact congrFun heq ⟨i, hi⟩
  · have hlt : 2 ^ b ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hv₁ hlt),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hv₂ hlt)]

private theorem choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  have h := Nat.descFactorial_le_pow n k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  exact le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)) h

private theorem clog_two_lt_logb_add_one {n : ℕ} (hn : 1 ≤ n) :
    (Nat.clog 2 n : ℝ) < Real.logb 2 (n : ℝ) + 1 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp
  · have hpred : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self 2 hgt
    have hpos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) hgt
    have hR : (2 : ℝ) ^ (Nat.clog 2 n - 1) < (n : ℝ) := by exact_mod_cast hpred
    have hlog : ((Nat.clog 2 n - 1 : ℕ) : ℝ) < Real.logb 2 (n : ℝ) :=
      (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2)
        (by exact_mod_cast hn : (0 : ℝ) < n)).mpr (by simpa [Real.rpow_natCast] using hR)
    have hcast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    linarith

private theorem le_clog_two_of_le_pow {n k : ℕ} (h : n ≤ 2 ^ k) : Nat.clog 2 n ≤ k :=
  Nat.clog_le_iff_le_pow (by norm_num) |>.mpr h

private theorem chromaticNumber_ne_top_of_fintype {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber ≠ ⊤ := by
  have := Fintype.ofFinite V
  exact ne_of_lt ((G.colorable_of_fintype.chromaticNumber_le).trans_lt (WithTop.coe_lt_top _))

private theorem one_le_chromaticNumber_toNat {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) : 1 ≤ G.chromaticNumber.toNat := by
  have := Fintype.ofFinite V
  have hcol := G.colorable_chromaticNumber_of_fintype
  by_contra h0
  have hz : G.chromaticNumber.toNat = 0 := by omega
  rw [hz] at hcol
  exact Fin.elim0 (hcol.some (Classical.arbitrary V))

private theorem chromaticNumber_toNat_le_of_colorable {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} (h : G.Colorable k) : G.chromaticNumber.toNat ≤ k := by
  have hle : G.chromaticNumber ≤ (k : ℕ∞) := h.chromaticNumber_le
  have hne := chromaticNumber_ne_top_of_fintype G
  exact_mod_cast (ENat.natCast_toNat hne).symm ▸ hle

end Helpers

/-! ### 2. Witsenhausen's One-Round Classical Characterization -/

section Witsenhausen

/-- **Witsenhausen (1976)**: for every finite nonempty universe `X` and list family `L`, the exact
one-round classical communication complexity of `L-list` equals `⌈log₂ χ(G_L)⌉`. -/
theorem oneRoundClassicalCC_list {X : Type*} [Finite X] [Nonempty X]
    (L : Finset (Finset X)) :
    oneRoundClassicalCC (listDomain L) listFun =
      (Nat.clog 2 (listGraph L).chromaticNumber.toNat : ℕ∞) := by
  classical
  have := Fintype.ofFinite X
  refine le_antisymm ?_ ?_
  · set χ := (listGraph L).chromaticNumber.toNat
    set b := Nat.clog 2 χ
    have hcol : (listGraph L).Coloring (Fin χ) :=
      (listGraph L).colorable_chromaticNumber_of_fintype.some
    have hχb : χ ≤ 2 ^ b := Nat.le_pow_clog (by norm_num) χ
    let p : ClassicalProtocol X (Finset X) X :=
      ClassicalProtocol.aliceSend b (fun x ↦ encodeBits b (hcol x).val) fun m ↦
        .output fun S ↦
          if h : ∃ x ∈ S, encodeBits b (hcol x).val = m then h.choose else Classical.arbitrary X
    have h1 : p.OnlyAlice := ClassicalProtocol.onlyAlice_aliceSend fun _ ↦ trivial
    have hdepth : p.depth ≤ b := by
      simpa using ClassicalProtocol.depth_aliceSend_le (d := 0) (fun _ ↦ le_rfl)
    have hsol : p.SolvesOn (listDomain L) listFun := by
      intro x S hmem
      have hex : ∃ x' ∈ S, encodeBits b (hcol x').val = encodeBits b (hcol x).val :=
        ⟨x, hmem.2, rfl⟩
      simp only [p, ClassicalProtocol.run_aliceSend, ClassicalProtocol.run_output, listFun_apply,
        hex, ↓reduceDIte]
      set x' := hex.choose
      have hx'S : x' ∈ S := hex.choose_spec.1
      have hx'eq : encodeBits b (hcol x').val = encodeBits b (hcol x).val := hex.choose_spec.2
      have hval : (hcol x').val = (hcol x).val :=
        encodeBits_inj (lt_of_lt_of_le (hcol x').isLt hχb)
          (lt_of_lt_of_le (hcol x).isLt hχb) hx'eq
      have hc : hcol x' = hcol x := Fin.ext hval
      by_contra hne
      have hadj : (listGraph L).Adj x' x := ⟨hne, S, hmem.1, hx'S, hmem.2⟩
      exact hcol.valid hadj hc
    exact (oneRoundClassicalCC_le_of_protocol p h1 hsol).trans (by exact_mod_cast hdepth)
  · refine le_iInf fun ⟨p, h1, hsol⟩ ↦ ?_
    let c : (listGraph L).Coloring (Fin p.leafCount) :=
      SimpleGraph.Coloring.mk (fun x ↦ p.leaf x ∅) fun {x₁ x₂} hadj hceq ↦ by
        obtain ⟨hne, S, hSL, hx₁, hx₂⟩ := hadj
        have hleaf : p.leaf x₁ S = p.leaf x₂ S := by
          rw [p.leaf_eq_of_onlyAlice h1 x₁ S ∅, hceq, ← p.leaf_eq_of_onlyAlice h1 x₂ S ∅]
        have hrun₁ := hsol x₁ S ⟨hSL, hx₁⟩
        have hrun₂ := hsol x₂ S ⟨hSL, hx₂⟩
        rw [p.run_eq_leafOut_leaf, hleaf, ← p.run_eq_leafOut_leaf] at hrun₁
        exact hne (hrun₁.symm.trans hrun₂)
    have hχ : (listGraph L).chromaticNumber.toNat ≤ 2 ^ p.depth :=
      (chromaticNumber_toNat_le_of_colorable ⟨c⟩).trans p.leafCount_le_two_pow_depth
    exact_mod_cast le_clog_two_of_le_pow hχ

end Witsenhausen

/-! ### 3. Orlitsky's Multi-Round Classical Lower Bound (`thm:lb-classical`) -/

section OrlitskyLower

/-- **Theorem (`thm:lb-classical`, Orlitsky)**: for every nonempty list family `L` on a finite
nonempty set `X`, the multi-round classical communication complexity of `L-list` is at least
`max (log₂ log₂ χ(G_L)) (log₂ ω(L))`. -/
theorem classicalCC_list_lower_bound {X : Type*} [Finite X] [Nonempty X]
    (L : Finset (Finset X)) (hL : L.Nonempty) :
    max (Real.logb 2 (Real.logb 2 ((listGraph L).chromaticNumber.toNat : ℝ)))
        (Real.logb 2 (maxListCard L : ℝ)) ≤
      ((classicalCC (listDomain L) listFun).toNat : ℝ) := by
  classical
  have := Fintype.ofFinite X
  have h1 := oneRoundClassicalCC_list L
  have hle_fin : classicalCC (listDomain L) listFun < ⊤ :=
    (classicalCC_le_oneRoundClassicalCC _ _).trans_lt (h1 ▸ WithTop.coe_lt_top _)
  obtain ⟨p, hp, hcc⟩ := exists_optimal_classicalProtocol hle_fin
  have htoNat : (classicalCC (listDomain L) listFun).toNat = p.depth := by simp [hcc]
  rw [htoNat]
  refine max_le ?_ ?_
  · -- `log₂ log₂ χ(G_L) ≤ p.depth` via `χ(G_L) ≤ 2 ^ (2 ^ p.depth)`.
    let c : (listGraph L).Coloring (Fin p.leafCount → Bool) :=
      SimpleGraph.Coloring.mk (fun x i ↦ decide (x ∈ p.leafAlice i)) fun {x₁ x₂} hadj hceq ↦ by
        obtain ⟨hne, S, hSL, hx₁, hx₂⟩ := hadj
        set i := p.leaf x₁ S
        have hi₁ : x₁ ∈ p.leafAlice i ∧ S ∈ p.leafBob i := p.leaf_eq_iff.mp rfl
        have hdec : decide (x₁ ∈ p.leafAlice i) = decide (x₂ ∈ p.leafAlice i) := congrFun hceq i
        have hx₂A : x₂ ∈ p.leafAlice i := by
          simpa [hi₁.1] using hdec.symm
        have hi₂ : p.leaf x₂ S = i := p.leaf_eq_iff.mpr ⟨hx₂A, hi₁.2⟩
        have hrun₁ := hp x₁ S ⟨hSL, hx₁⟩
        have hrun₂ := hp x₂ S ⟨hSL, hx₂⟩
        rw [p.run_eq_leafOut_leaf] at hrun₁
        change p.leafOut i S = listFun x₁ S at hrun₁
        rw [← hi₂, ← p.run_eq_leafOut_leaf] at hrun₁
        exact hne (hrun₁.symm.trans hrun₂)
    have hcard_col : Fintype.card (Fin p.leafCount → Bool) = 2 ^ p.leafCount := by simp
    have hcol : (listGraph L).Colorable (2 ^ p.leafCount) :=
      ⟨SimpleGraph.Coloring.mk (fun x ↦ Fintype.equivFinOfCardEq hcard_col (c x))
        fun {u v} hadj h ↦ c.valid hadj ((Fintype.equivFinOfCardEq hcard_col).injective h)⟩
    have hχ : (listGraph L).chromaticNumber.toNat ≤ 2 ^ (2 ^ p.depth) :=
      (chromaticNumber_toNat_le_of_colorable hcol).trans
        (Nat.pow_le_pow_right (by norm_num) p.leafCount_le_two_pow_depth)
    by_cases hχ1 : (listGraph L).chromaticNumber.toNat ≤ 1
    · have hlog0 : Real.logb 2 ((listGraph L).chromaticNumber.toNat : ℝ) = 0 := by
        interval_cases (listGraph L).chromaticNumber.toNat <;> simp
      rw [hlog0, Real.logb_zero]
      exact Nat.cast_nonneg _
    · have hχ2 : 2 ≤ (listGraph L).chromaticNumber.toNat := by omega
      have hχR : ((listGraph L).chromaticNumber.toNat : ℝ) ≤ (2 : ℝ) ^ (2 ^ p.depth) := by
        exact_mod_cast hχ
      have hlog1 : Real.logb 2 ((listGraph L).chromaticNumber.toNat : ℝ) ≤ (2 : ℝ) ^ p.depth := by
        rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast (by omega : 0 < _))]
        have hpow : (2 : ℝ) ^ ((2 : ℝ) ^ p.depth) = (2 : ℝ) ^ (2 ^ p.depth) := by
          rw [show (2 : ℝ) ^ p.depth = ((2 ^ p.depth : ℕ) : ℝ) by norm_cast, Real.rpow_natCast]
        rw [hpow]
        exact hχR
      have hlog1_pos : 0 < Real.logb 2 ((listGraph L).chromaticNumber.toNat : ℝ) := by
        refine Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < _))
      rw [Real.logb_le_iff_le_rpow (by norm_num) hlog1_pos]
      simpa [Real.rpow_natCast] using hlog1
  · -- `log₂ ω(L) ≤ p.depth` via `ω(L) ≤ p.leafCount ≤ 2 ^ p.depth`.
    obtain ⟨S, hSL, hScard⟩ := exists_mem_card_eq_maxListCard hL
    by_cases hω0 : maxListCard L = 0
    · simp [hω0]
    · have hinj : Set.InjOn (fun x ↦ p.leaf x S) (S : Set X) := by
        intro x₁ hx₁ x₂ hx₂ hleaf
        dsimp only at hleaf
        have hrun₁ := hp x₁ S ⟨hSL, hx₁⟩
        have hrun₂ := hp x₂ S ⟨hSL, hx₂⟩
        rw [p.run_eq_leafOut_leaf, hleaf, ← p.run_eq_leafOut_leaf] at hrun₁
        exact hrun₁.symm.trans hrun₂
      have hcard_le : S.card ≤ p.leafCount := by
        simpa [Fintype.card_fin] using Finset.card_le_card_of_injOn (fun x ↦ p.leaf x S)
          (fun _ _ ↦ Finset.mem_univ _) hinj
      have hω_le : maxListCard L ≤ 2 ^ p.depth :=
        hScard ▸ hcard_le.trans p.leafCount_le_two_pow_depth
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero hω0)]
      exact_mod_cast hω_le

end OrlitskyLower

/-! ### 4. Probabilistic Hash Families and Orlitsky's Two-Round Upper Bound (`thm:2-rounds`) -/

section OrlitskyTwoRound

/-- Purely combinatorial counting proof of the existence of an injective hash family of size
`T = ⌈k log₂ m⌉` from `Fin m` into `Fin (k ^ 2)` covering every `k`-subset of `Fin m`. -/
private theorem exists_injective_hash_family {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) :
    ∃ H : Fin (Nat.clog 2 (m ^ k)) → Fin m → Fin (k ^ 2),
      ∀ A : Finset (Fin m), A.card ≤ k → ∃ t, Set.InjOn (H t) (A : Set (Fin m)) := by
  classical
  set T := Nat.clog 2 (m ^ k)
  have hmk_pos : 1 < m ^ k := by
    have : 2 ^ 2 ≤ m ^ k :=
      (Nat.pow_le_pow_left (by omega : 2 ≤ m) 2).trans
        (Nat.pow_le_pow_right (by omega : 1 ≤ m) hk)
    omega
  have hT_pos : 1 ≤ T := Nat.clog_pos (by norm_num) hmk_pos
  have hm_pos : 1 ≤ m := by omega
  have hT_pow : m ^ k ≤ 2 ^ T := Nat.le_pow_clog (by norm_num) (m ^ k)
  set U := Fintype.card (Fin m → Fin (k ^ 2))
  have hU_eq : U = (k ^ 2) ^ m := by simp [U]
  let Bad (A : Finset (Fin m)) : Finset (Fin m → Fin (k ^ 2)) :=
    Finset.univ.filter fun h ↦ ¬ Set.InjOn h (A : Set (Fin m))
  have hBad_lt : ∀ A : Finset (Fin m), A.card = k → 2 * (Bad A).card < U := by
    intro A hA
    let pairBad (e : Finset (Fin m)) : Finset (Fin m → Fin (k ^ 2)) :=
      Finset.univ.filter fun h ↦ ∃ a ∈ e, ∃ b ∈ e, a ≠ b ∧ h a = h b
    have hsub : Bad A ⊆ (A.powersetCard 2).biUnion pairBad := by
      intro h hh
      have hni : ¬ Set.InjOn h (A : Set (Fin m)) := (Finset.mem_filter.mp hh).2
      simp only [Set.InjOn, not_forall] at hni
      obtain ⟨a, ha, b, hb, hab, hne⟩ := hni
      refine Finset.mem_biUnion.mpr ⟨{a, b}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, by simp, b, by simp, hne, hab⟩⟩
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hpair_card : ∀ e ∈ A.powersetCard 2, (pairBad e).card ≤ (k ^ 2) ^ (m - 1) := by
      intro e he
      obtain ⟨a, b, hne, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he).2
      let rest : Finset (Fin m) := Finset.univ.erase b
      have hrest_card : rest.card = m - 1 := by simp [rest]
      have hinj : Set.InjOn (fun (h : Fin m → Fin (k ^ 2)) (i : rest) ↦ h i.1)
          (pairBad {a, b}) := by
        intro h₁ hh₁ h₂ hh₂ hEq
        have h1ab : h₁ a = h₁ b := by
          obtain ⟨u, hu, v, hv, huv, heq⟩ := (Finset.mem_filter.mp hh₁).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl huv
          · exact heq
          · exact heq.symm
          · exact absurd rfl huv
        have h2ab : h₂ a = h₂ b := by
          obtain ⟨u, hu, v, hv, huv, heq⟩ := (Finset.mem_filter.mp hh₂).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl huv
          · exact heq
          · exact heq.symm
          · exact absurd rfl huv
        funext i
        by_cases hib : i = b
        · subst hib
          have ha_mem : a ∈ rest := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩
          have ha_eq := congrFun hEq ⟨a, ha_mem⟩
          exact h1ab.symm.trans (ha_eq.trans h2ab)
        · exact congrFun hEq ⟨i, Finset.mem_erase.mpr ⟨hib, Finset.mem_univ i⟩⟩
      have hle := Finset.card_le_card_of_injOn (fun (h : Fin m → Fin (k ^ 2)) (i : rest) ↦ h i.1)
        (fun _ _ ↦ Finset.mem_univ _) hinj
      simpa [Fintype.card_coe, hrest_card] using hle
    have hcard_le : (Bad A).card ≤ k.choose 2 * (k ^ 2) ^ (m - 1) := by
      calc (Bad A).card
        _ ≤ ((A.powersetCard 2).biUnion pairBad).card := Finset.card_le_card hsub
        _ ≤ ∑ e ∈ A.powersetCard 2, (pairBad e).card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ A.powersetCard 2, (k ^ 2) ^ (m - 1) := Finset.sum_le_sum hpair_card
        _ = k.choose 2 * (k ^ 2) ^ (m - 1) := by simp [hA]
    have h2choose : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
    have hlt_k : k * (k - 1) < k ^ 2 := by
      rw [sq]; exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by omega) zero_lt_one) (by omega)
    have hpow_pos : 0 < (k ^ 2) ^ (m - 1) := Nat.pow_pos (by positivity)
    have hmul : 2 * (Bad A).card ≤ k * (k - 1) * (k ^ 2) ^ (m - 1) := by
      calc 2 * (Bad A).card
        _ ≤ 2 * (k.choose 2 * (k ^ 2) ^ (m - 1)) := Nat.mul_le_mul_left 2 hcard_le
        _ = 2 * k.choose 2 * (k ^ 2) ^ (m - 1) := by ring
        _ = k * (k - 1) * (k ^ 2) ^ (m - 1) := by rw [h2choose]
    have hU_split : U = k ^ 2 * (k ^ 2) ^ (m - 1) := by
      rw [hU_eq, ← pow_succ', Nat.sub_add_cancel hm_pos]
    rw [hU_split]
    exact lt_of_le_of_lt hmul (Nat.mul_lt_mul_of_pos_right hlt_k hpow_pos)
  let BadFam (A : Finset (Fin m)) : Finset (Fin T → Fin m → Fin (k ^ 2)) :=
    Finset.univ.filter fun H ↦ ∀ t, H t ∈ Bad A
  have hBadFam_card : ∀ A : Finset (Fin m), (BadFam A).card = (Bad A).card ^ T := fun A ↦ by
    have hbij : (BadFam A).card = Fintype.card (Fin T → Bad A) := by
      refine Finset.card_bij (fun H hH t ↦ ⟨H t, (Finset.mem_filter.mp hH).2 t⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun H₁ _ H₂ _ h ↦ funext fun t ↦ congrArg Subtype.val (congrFun h t))
        (fun f _ ↦ ⟨fun t ↦ (f t).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ↦ (f t).2⟩,
          funext fun t ↦ Subtype.ext rfl⟩)
    simpa [Fintype.card_coe] using hbij
  let kSets : Finset (Finset (Fin m)) := Finset.univ.powersetCard k
  have hkSets_ne : kSets.Nonempty := by
    obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin m)))
      (by simpa using hkm)
    exact ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩⟩
  have htot_lt : (kSets.biUnion BadFam).card < Fintype.card (Fin T → Fin m → Fin (k ^ 2)) := by
    have hmul_lt : 2 ^ T * (kSets.biUnion BadFam).card < 2 ^ T * U ^ T := by
      calc 2 ^ T * (kSets.biUnion BadFam).card
        _ ≤ 2 ^ T * ∑ A ∈ kSets, (BadFam A).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ A ∈ kSets, (2 * (Bad A).card) ^ T := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun A _ ↦ ?_
            rw [hBadFam_card, mul_pow]
        _ < ∑ _A ∈ kSets, U ^ T := by
            refine Finset.sum_lt_sum_of_nonempty hkSets_ne fun A hA ↦ ?_
            exact Nat.pow_lt_pow_left (hBad_lt A (Finset.mem_powersetCard.mp hA).2) (by omega)
        _ = m.choose k * U ^ T := by simp [kSets]
        _ ≤ m ^ k * U ^ T := Nat.mul_le_mul_right _ (choose_le_pow m k)
        _ ≤ 2 ^ T * U ^ T := Nat.mul_le_mul_right _ hT_pow
    have hcard_all : Fintype.card (Fin T → Fin m → Fin (k ^ 2)) = U ^ T := by simp [U]
    rw [hcard_all]
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have hex : ∃ H : Fin T → Fin m → Fin (k ^ 2), H ∉ kSets.biUnion BadFam := by
    by_contra hall
    push Not at hall
    have huniv : kSets.biUnion BadFam = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [huniv, Finset.card_univ] at htot_lt
    exact lt_irrefl _ htot_lt
  obtain ⟨H, hH⟩ := hex
  refine ⟨H, fun A hAk ↦ ?_⟩
  have hrem : k - A.card ≤ (Finset.univ \ A).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hrem
  have hdisj : Disjoint A E := Finset.disjoint_left.mpr fun z hz hE ↦
    (Finset.mem_sdiff.mp (hEsub hE)).2 hz
  let A' := A ∪ E
  have hA'card : A'.card = k := by
    rw [Finset.card_union_of_disjoint hdisj, hEcard]; omega
  have hA'mem : A' ∈ kSets := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA'card⟩
  have hnotBad : H ∉ BadFam A' := fun h ↦ hH (Finset.mem_biUnion.mpr ⟨A', hA'mem, h⟩)
  simp only [BadFam, Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
    not_not] at hnotBad
  obtain ⟨t, ht⟩ := hnotBad
  exact ⟨t, ht.mono (by exact_mod_cast Finset.subset_union_left)⟩

/-- Core two-round Orlitsky protocol for `2 ≤ k = ω(L) ≤ m = χ(G_L)`, returning the explicit
bit-count upper bound `Nat.clog 2 (Nat.clog 2 (m ^ k)) + Nat.clog 2 (k ^ 2)`. -/
private theorem twoRoundClassicalCC_list_clog_bound {X : Type*} [Finite X] [Nonempty X]
    (L : Finset (Finset X)) (hk : 2 ≤ maxListCard L) :
    rRoundClassicalCC 2 (listDomain L) listFun ≤
      ((Nat.clog 2 (Nat.clog 2 ((listGraph L).chromaticNumber.toNat ^ maxListCard L)) +
        Nat.clog 2 (maxListCard L ^ 2) : ℕ) : ℕ∞) := by
  classical
  have := Fintype.ofFinite X
  set m := (listGraph L).chromaticNumber.toNat
  set k := maxListCard L
  have hkm : k ≤ m := maxListCard_le_chromaticNumber L
  have hcol : (listGraph L).Coloring (Fin m) :=
    (listGraph L).colorable_chromaticNumber_of_fintype.some
  set T := Nat.clog 2 (m ^ k)
  set b₁ := Nat.clog 2 T
  set b₂ := Nat.clog 2 (k ^ 2)
  obtain ⟨H, hH⟩ := exists_injective_hash_family (m := m) (k := k) hk hkm
  have hT_le : T ≤ 2 ^ b₁ := Nat.le_pow_clog (by norm_num) T
  have hk2_le : k ^ 2 ≤ 2 ^ b₂ := Nat.le_pow_clog (by norm_num) (k ^ 2)
  have hT_pos : 0 < T := Nat.clog_pos (by norm_num) (by
    have : 2 ^ 2 ≤ m ^ k :=
      (Nat.pow_le_pow_left (by omega : 2 ≤ m) 2).trans
        (Nat.pow_le_pow_right (by omega : 1 ≤ m) hk)
    omega)
  let pickT (S : Finset X) : Fin T :=
    if h : S ∈ L then
      (hH (S.image hcol) ((Finset.card_image_le).trans (card_le_maxListCard h))).choose
    else ⟨0, hT_pos⟩
  let proto : ClassicalProtocol X (Finset X) X :=
    ClassicalProtocol.bobSend b₁ (fun S ↦ encodeBits b₁ (pickT S).val) fun m₁ ↦
      let t : Fin T :=
        if h : ∃ t' : Fin T, encodeBits b₁ t'.val = m₁ then h.choose else ⟨0, hT_pos⟩
      ClassicalProtocol.aliceSend b₂ (fun x ↦ encodeBits b₂ (H t (hcol x)).val) fun m₂ ↦
        .output fun S ↦
          if h : ∃ x ∈ S, encodeBits b₂ (H t (hcol x)).val = m₂ then h.choose
          else Classical.arbitrary X
  have hrounds : proto.rounds ≤ 2 := by
    refine ClassicalProtocol.roundsFrom_bobSend_le_succ fun _ ↦ ?_
    refine ClassicalProtocol.roundsFrom_aliceSend_le_succ fun _ ↦ ?_
    simp [ClassicalProtocol.roundsFrom_output]
  have hdepth : proto.depth ≤ b₁ + b₂ := by
    refine ClassicalProtocol.depth_bobSend_le fun _ ↦ ?_
    simpa using ClassicalProtocol.depth_aliceSend_le (d := 0) (fun _ ↦ le_rfl)
  have hsol : proto.SolvesOn (listDomain L) listFun := by
    intro x S hmem
    simp only [proto, ClassicalProtocol.run_bobSend, ClassicalProtocol.run_aliceSend,
      ClassicalProtocol.run_output, listFun_apply]
    have hexT : ∃ t' : Fin T, encodeBits b₁ t'.val = encodeBits b₁ (pickT S).val := ⟨pickT S, rfl⟩
    set t := if h : ∃ t' : Fin T, encodeBits b₁ t'.val = encodeBits b₁ (pickT S).val
      then h.choose else ⟨0, hT_pos⟩
    have ht_eq : t = pickT S := by
      simp only [t, hexT, ↓reduceDIte]
      exact Fin.ext (encodeBits_inj (lt_of_lt_of_le hexT.choose.isLt hT_le)
        (lt_of_lt_of_le (pickT S).isLt hT_le) hexT.choose_spec)
    have hInjH : Set.InjOn (H t) ((S.image hcol) : Set (Fin m)) := by
      rw [ht_eq]; simp only [pickT, hmem.1, ↓reduceDIte]
      exact (hH (S.image hcol)
        ((Finset.card_image_le).trans (card_le_maxListCard hmem.1))).choose_spec
    have hexX : ∃ x' ∈ S, encodeBits b₂ (H t (hcol x')).val = encodeBits b₂ (H t (hcol x)).val :=
      ⟨x, hmem.2, rfl⟩
    simp only [hexX, ↓reduceDIte]
    set x' := hexX.choose
    have hx'S : x' ∈ S := hexX.choose_spec.1
    have hval : (H t (hcol x')).val = (H t (hcol x)).val :=
      encodeBits_inj (lt_of_lt_of_le (H t (hcol x')).isLt hk2_le)
        (lt_of_lt_of_le (H t (hcol x)).isLt hk2_le) hexX.choose_spec.2
    have hH_eq : H t (hcol x') = H t (hcol x) := Fin.ext hval
    have hcol_eq : hcol x' = hcol x :=
      hInjH (Finset.mem_image_of_mem hcol hx'S) (Finset.mem_image_of_mem hcol hmem.2) hH_eq
    by_contra hne
    exact hcol.valid ⟨hne, S, hmem.1, hx'S, hmem.2⟩ hcol_eq
  exact (rRoundClassicalCC_le_of_protocol proto hrounds hsol).trans (by exact_mod_cast hdepth)

/-- Explicit 0-bit protocol when every list in `L` has size at most `1`. -/
private theorem rRoundClassicalCC_eq_zero_of_maxListCard_le_one {X : Type*} [Nonempty X]
    (L : Finset (Finset X)) (h : maxListCard L ≤ 1) (r : ℕ) :
    rRoundClassicalCC r (listDomain L) listFun = 0 := by
  classical
  refine le_antisymm ?_ bot_le
  let p : ClassicalProtocol X (Finset X) X :=
    .output fun S ↦ if hne : S.Nonempty then hne.choose else Classical.arbitrary X
  have hr : p.rounds ≤ r := by
    simp [p, ClassicalProtocol.rounds_eq_roundsFrom, ClassicalProtocol.roundsFrom_output]
  have hsol : p.SolvesOn (listDomain L) listFun := by
    intro x S hmem
    have hne : S.Nonempty := ⟨x, hmem.2⟩
    simp only [p, ClassicalProtocol.run_output, listFun_apply, hne, ↓reduceDIte]
    have hcard1 : S.card ≤ 1 := (card_le_maxListCard hmem.1).trans h
    exact Finset.card_le_one.mp hcard1 hne.choose hne.choose_spec x hmem.2
  exact (rRoundClassicalCC_le_of_protocol p hr hsol).trans
    (by simp [p, ClassicalProtocol.depth_output])

/-- **Theorem (`thm:2-rounds`, Orlitsky)**: for every list family `L` on a finite nonempty set `X`,
the two-round classical communication complexity of `L-list` is at most
`log₂ log₂ χ(G_L) + 3 log₂ ω(L) + 4`. -/
theorem twoRoundClassicalCC_list_upper_bound {X : Type*} [Finite X] [Nonempty X]
    (L : Finset (Finset X)) :
    ((rRoundClassicalCC 2 (listDomain L) listFun).toNat : ℝ) ≤
      Real.logb 2 (Real.logb 2 ((listGraph L).chromaticNumber.toNat : ℝ)) +
        3 * Real.logb 2 (maxListCard L : ℝ) + 4 := by
  classical
  have := Fintype.ofFinite X
  set m := (listGraph L).chromaticNumber.toNat
  set k := maxListCard L
  by_cases hk1 : k ≤ 1
  · rw [rRoundClassicalCC_eq_zero_of_maxListCard_le_one L hk1 2]
    have hlogk : Real.logb 2 (k : ℝ) = 0 := by
      interval_cases k <;> simp
    have hlogm : 0 ≤ Real.logb 2 (Real.logb 2 (m : ℝ)) := by
      have hm1 : 1 ≤ m := one_le_chromaticNumber_toNat (listGraph L)
      by_cases hm2 : m = 1
      · simp [hm2]
      · have hlog1 : 1 ≤ Real.logb 2 (m : ℝ) := by
          rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hm1)]
          exact_mod_cast (by omega : 2 ≤ m)
        exact Real.logb_nonneg (by norm_num) hlog1
    simp only [ENat.toNat_zero, Nat.cast_zero, hlogk, mul_zero, add_zero]
    linarith
  · have hk2 : 2 ≤ k := by omega
    have hkm : k ≤ m := maxListCard_le_chromaticNumber L
    have hm2 : 2 ≤ m := by omega
    have hbd := twoRoundClassicalCC_list_clog_bound L hk2
    set T := Nat.clog 2 (m ^ k)
    have hle_nat : (rRoundClassicalCC 2 (listDomain L) listFun).toNat ≤
        Nat.clog 2 T + Nat.clog 2 (k ^ 2) :=
      ENat.toNat_le_of_le_natCast hbd
    have hmk_gt : 1 < m ^ k := by
      have : 2 ^ 2 ≤ m ^ k :=
        (Nat.pow_le_pow_left hm2 2).trans (Nat.pow_le_pow_right (by omega) hk2)
      omega
    have hT1 : 1 ≤ T := Nat.clog_pos (by norm_num) hmk_gt
    have hT_lt : (T : ℝ) < 2 * (k : ℝ) * Real.logb 2 (m : ℝ) := by
      have h1 := clog_two_lt_logb_add_one (n := m ^ k) (by omega)
      have hlog_pow : Real.logb 2 ((m ^ k : ℕ) : ℝ) = (k : ℝ) * Real.logb 2 (m : ℝ) := by
        rw [Nat.cast_pow, Real.logb_pow]
      have hlogm_ge1 : 1 ≤ Real.logb 2 (m : ℝ) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < m))]
        exact_mod_cast hm2
      have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      rw [hlog_pow] at h1
      nlinarith
    have hlogm_pos : 0 < Real.logb 2 (m : ℝ) := Real.logb_pos (by norm_num) (by exact_mod_cast hm2)
    have hT_log : Real.logb 2 (T : ℝ) <
        1 + Real.logb 2 (k : ℝ) + Real.logb 2 (Real.logb 2 (m : ℝ)) := by
      have h1 : Real.logb 2 (T : ℝ) < Real.logb 2 (2 * (k : ℝ) * Real.logb 2 (m : ℝ)) :=
        Real.logb_lt_logb (by norm_num) (by exact_mod_cast hT1) hT_lt
      rw [Real.logb_mul (by positivity) hlogm_pos.ne',
        Real.logb_mul (by norm_num) (Nat.cast_ne_zero.mpr (by omega)),
        Real.logb_self_eq_one (by norm_num)] at h1
      exact h1
    have hb1 : (Nat.clog 2 T : ℝ) < Real.logb 2 (T : ℝ) + 1 := clog_two_lt_logb_add_one hT1
    have hb2 : (Nat.clog 2 (k ^ 2) : ℝ) < 2 * Real.logb 2 (k : ℝ) + 1 := by
      have h := clog_two_lt_logb_add_one (n := k ^ 2) (by nlinarith)
      rwa [Nat.cast_pow, Real.logb_pow, Nat.cast_ofNat] at h
    have hcast : ((rRoundClassicalCC 2 (listDomain L) listFun).toNat : ℝ) ≤
        (Nat.clog 2 T : ℝ) + (Nat.clog 2 (k ^ 2) : ℝ) := by exact_mod_cast hle_nat
    linarith

end OrlitskyTwoRound

/-! ### 5. Naor–Orlitsky–Shor Four-Round Upper Bound (`thm:4-rounds`) -/

section NaorOrlitskyShor

/-- For `s ≥ 16`, `4 * 4 ^ s ≤ s!`. -/
private theorem four_mul_four_pow_le_factorial {s : ℕ} (hs : 16 ≤ s) :
    4 * 4 ^ s ≤ s.factorial := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ]
    have h4 : 4 ≤ n + 1 := by omega
    calc 4 * (4 ^ n * 4) = 4 * (4 * 4 ^ n) := by ring
      _ ≤ (n + 1) * (4 * 4 ^ n) := Nat.mul_le_mul_right _ h4
      _ ≤ (n + 1) * n.factorial := Nat.mul_le_mul_left _ ih

/-- Existence of a first-stage hash family `H : Fin T₁ → Fin m → Fin k × Fin (k ^ 2)` with
`T₁ = Nat.clog k (m ^ k)` such that every `k`-subset `A ⊆ Fin m` has some `H t` that is
injective on `A` and places at most `s = Nat.clog 2 k` elements of `A` in every first-coordinate
bucket (for `k > 2 ^ 15`). -/
private theorem exists_nos_stage1_hash_family {m k : ℕ} (hk : 2 ^ 15 < k) (hkm : k ≤ m) :
    ∃ H : Fin (Nat.clog k (m ^ k)) → Fin m → Fin k × Fin (k ^ 2),
      ∀ A : Finset (Fin m), A.card ≤ k →
        ∃ t, Set.InjOn (H t) (A : Set (Fin m)) ∧
          ∀ u : Fin k, (A.filter fun z ↦ (H t z).1 = u).card ≤ Nat.clog 2 k := by
  classical
  set s := Nat.clog 2 k
  have hs16 : 16 ≤ s := by
    by_contra hlt
    have hle15 : s ≤ 15 := by omega
    have := (Nat.le_pow_clog (by norm_num : 1 < 2) k).trans
      (Nat.pow_le_pow_right (by norm_num) hle15)
    omega
  have hk_le_2s : k ≤ 2 ^ s := Nat.le_pow_clog (by norm_num) k
  have hfact : 4 * k ^ 2 ≤ s.factorial := by
    have h1 : 4 * k ^ 2 ≤ 4 * (2 ^ s) ^ 2 :=
      Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hk_le_2s 2)
    have h2 : (2 ^ s) ^ 2 = 4 ^ s := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h2] at h1
    exact h1.trans (four_mul_four_pow_le_factorial hs16)
  have hk_pos : 0 < k := by omega
  have hm_pos : 1 ≤ m := by omega
  have hs_le_k : s ≤ k := by
    have : s ≤ 2 ^ (s - 1) := by
      have haux : ∀ n ≥ 15, n + 1 ≤ 2 ^ n := fun n hn ↦ by
        induction n, hn using Nat.le_induction with
        | base => decide
        | succ r _ ih => rw [pow_succ]; omega
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ s)] using haux (s - 1) (by omega)
    have hlt : 2 ^ (s - 1) < k := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < k)
    omega
  set T₁ := Nat.clog k (m ^ k)
  have hT₁_pow : m ^ k ≤ k ^ T₁ := Nat.le_pow_clog (by omega) (m ^ k)
  have hT₁_pos : 1 ≤ T₁ := Nat.clog_pos (by omega) (by
    have h1 : k ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hkm 2
    have h2 : m ^ 2 ≤ m ^ k := Nat.pow_le_pow_right hm_pos (by omega)
    nlinarith)
  set U := Fintype.card (Fin m → Fin k × Fin (k ^ 2))
  have hU_eq : U = (k ^ 3) ^ m := by
    simp [U, Fintype.card_prod, pow_succ, mul_comm]
  let Bad₁ (A : Finset (Fin m)) : Finset (Fin m → Fin k × Fin (k ^ 2)) :=
    Finset.univ.filter fun h ↦ ¬ Set.InjOn h (A : Set (Fin m))
  let Bad₂ (A : Finset (Fin m)) : Finset (Fin m → Fin k × Fin (k ^ 2)) :=
    Finset.univ.filter fun h ↦ ∃ u : Fin k, s < (A.filter fun z ↦ (h z).1 = u).card
  have hBad₁_lt : ∀ A : Finset (Fin m), A.card = k → 2 * k * (Bad₁ A).card < U := by
    intro A hA
    let pairBad (e : Finset (Fin m)) : Finset (Fin m → Fin k × Fin (k ^ 2)) :=
      Finset.univ.filter fun h ↦ ∃ a ∈ e, ∃ b ∈ e, a ≠ b ∧ h a = h b
    have hsub : Bad₁ A ⊆ (A.powersetCard 2).biUnion pairBad := by
      intro h hh
      have hni : ¬ Set.InjOn h (A : Set (Fin m)) := (Finset.mem_filter.mp hh).2
      simp only [Set.InjOn, not_forall] at hni
      obtain ⟨a, ha, b, hb, hab, hne⟩ := hni
      refine Finset.mem_biUnion.mpr ⟨{a, b}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, by simp, b, by simp, hne, hab⟩⟩
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hpair_card : ∀ e ∈ A.powersetCard 2, (pairBad e).card ≤ (k ^ 3) ^ (m - 1) := by
      intro e he
      obtain ⟨a, b, hne, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he).2
      let rest : Finset (Fin m) := Finset.univ.erase b
      have hrest_card : rest.card = m - 1 := by simp [rest]
      have hinj : Set.InjOn (fun (h : Fin m → Fin k × Fin (k ^ 2)) (i : rest) ↦ h i.1)
          (pairBad {a, b}) := by
        intro h₁ hh₁ h₂ hh₂ hEq
        have hget : ∀ h ∈ pairBad {a, b}, h a = h b := fun h hh ↦ by
          obtain ⟨u, hu, v, hv, huv, heq⟩ := (Finset.mem_filter.mp hh).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl huv
          · exact heq
          · exact heq.symm
          · exact absurd rfl huv
        funext i
        by_cases hib : i = b
        · subst hib
          have ha_eq := congrFun hEq ⟨a, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩⟩
          exact (hget h₁ hh₁).symm.trans (ha_eq.trans (hget h₂ hh₂))
        · exact congrFun hEq ⟨i, Finset.mem_erase.mpr ⟨hib, Finset.mem_univ i⟩⟩
      have hle := Finset.card_le_card_of_injOn
        (fun (h : Fin m → Fin k × Fin (k ^ 2)) (i : rest) ↦ h i.1)
        (fun _ _ ↦ Finset.mem_univ _) hinj
      simpa [Fintype.card_coe, hrest_card, Fintype.card_prod, pow_succ, mul_comm] using hle
    have hcard_le : (Bad₁ A).card ≤ k.choose 2 * (k ^ 3) ^ (m - 1) := by
      calc (Bad₁ A).card
        _ ≤ ((A.powersetCard 2).biUnion pairBad).card := Finset.card_le_card hsub
        _ ≤ ∑ e ∈ A.powersetCard 2, (pairBad e).card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ A.powersetCard 2, (k ^ 3) ^ (m - 1) := Finset.sum_le_sum hpair_card
        _ = k.choose 2 * (k ^ 3) ^ (m - 1) := by simp [hA]
    have h2choose : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
    have hlt_k3 : k * (k * (k - 1)) < k ^ 3 := by
      have : k * (k - 1) < k ^ 2 := by
        rw [sq]; exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hk_pos zero_lt_one) hk_pos
      calc k * (k * (k - 1)) < k * k ^ 2 := Nat.mul_lt_mul_of_pos_left this hk_pos
        _ = k ^ 3 := by ring
    have hU_split : U = k ^ 3 * (k ^ 3) ^ (m - 1) := by
      rw [hU_eq, ← pow_succ', Nat.sub_add_cancel hm_pos]
    rw [hU_split]
    calc 2 * k * (Bad₁ A).card
      _ ≤ 2 * k * (k.choose 2 * (k ^ 3) ^ (m - 1)) := Nat.mul_le_mul_left _ hcard_le
      _ = k * (2 * k.choose 2) * (k ^ 3) ^ (m - 1) := by ring
      _ = k * (k * (k - 1)) * (k ^ 3) ^ (m - 1) := by rw [h2choose]
      _ < k ^ 3 * (k ^ 3) ^ (m - 1) :=
          Nat.mul_lt_mul_of_pos_right hlt_k3 (Nat.pow_pos (by positivity))
  have hBad₂_le : ∀ A : Finset (Fin m), A.card = k → 4 * k * (Bad₂ A).card ≤ U := by
    intro A hA
    let bucketBad (p : Fin k × Finset (Fin m)) : Finset (Fin m → Fin k × Fin (k ^ 2)) :=
      Finset.univ.filter fun h ↦ ∀ z ∈ p.2, (h z).1 = p.1
    have hsub : Bad₂ A ⊆ (Finset.univ.product (A.powersetCard s)).biUnion bucketBad := by
      intro h hh
      obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hh).2
      obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq (le_of_lt hu)
      refine Finset.mem_biUnion.mpr ⟨(u, B), Finset.mem_product.mpr ⟨Finset.mem_univ u,
        Finset.mem_powersetCard.mpr ⟨hBsub.trans (Finset.filter_subset _ _), hBcard⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz ↦ (Finset.mem_filter.mp (hBsub hz)).2⟩⟩
    have hbucket_card : ∀ p ∈ Finset.univ.product (A.powersetCard s),
        k ^ s * (bucketBad p).card ≤ U := by
      rintro ⟨u, B⟩ hp
      have hBcard : B.card = s := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2
      have hBc_card : (Finset.univ \ B).card = m - s := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hBcard]
      let enc (h : Fin m → Fin k × Fin (k ^ 2)) :
          (B → Fin (k ^ 2)) × ((Finset.univ \ B : Finset (Fin m)) → Fin k × Fin (k ^ 2)) :=
        (fun i ↦ (h i.1).2, fun j ↦ h j.1)
      have hinj : Set.InjOn enc (bucketBad (u, B)) := by
        intro h₁ hh₁ h₂ hh₂ hEq
        have h1u : ∀ z ∈ B, (h₁ z).1 = u := (Finset.mem_filter.mp hh₁).2
        have h2u : ∀ z ∈ B, (h₂ z).1 = u := (Finset.mem_filter.mp hh₂).2
        funext z
        by_cases hz : z ∈ B
        · exact Prod.ext ((h1u z hz).trans (h2u z hz).symm)
            (congrFun (congrArg Prod.fst hEq) ⟨z, hz⟩)
        · exact congrFun (congrArg Prod.snd hEq)
            ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩⟩
      have hle := Finset.card_le_card_of_injOn enc (fun _ _ ↦ Finset.mem_univ _) hinj
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
        Fintype.card_fin, hBcard, hBc_card] at hle
      have hprod_eq : k ^ s * ((k ^ 2) ^ s * (k * k ^ 2) ^ (m - s)) = U := by
        have hsm : s ≤ m := hs_le_k.trans hkm
        rw [hU_eq]
        calc k ^ s * ((k ^ 2) ^ s * (k * k ^ 2) ^ (m - s))
          _ = (k * k ^ 2) ^ s * (k * k ^ 2) ^ (m - s) := by rw [← mul_assoc, ← mul_pow]
          _ = (k ^ 3) ^ s * (k ^ 3) ^ (m - s) := by congr 2 <;> ring
          _ = (k ^ 3) ^ (s + (m - s)) := by rw [← pow_add]
          _ = (k ^ 3) ^ m := by rw [Nat.add_sub_of_le hsm]
      calc k ^ s * (bucketBad (u, B)).card
        _ ≤ k ^ s * ((k ^ 2) ^ s * (k * k ^ 2) ^ (m - s)) := Nat.mul_le_mul_left _ hle
        _ = U := hprod_eq
    have hmul1 : k ^ s * (Bad₂ A).card ≤ k * k.choose s * U := by
      calc k ^ s * (Bad₂ A).card
        _ ≤ k ^ s * ((Finset.univ.product (A.powersetCard s)).biUnion bucketBad).card :=
            Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
        _ ≤ k ^ s * ∑ p ∈ Finset.univ.product (A.powersetCard s), (bucketBad p).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ p ∈ Finset.univ.product (A.powersetCard s), k ^ s * (bucketBad p).card :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ _p ∈ Finset.univ.product (A.powersetCard s), U := Finset.sum_le_sum hbucket_card
        _ = k * k.choose s * U := by simp [hA]
    have hchoose_fact : k.choose s * s.factorial ≤ k ^ s := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow k s
    have hmul2 : s.factorial * k ^ s * (Bad₂ A).card ≤ k * k ^ s * U := by
      calc s.factorial * k ^ s * (Bad₂ A).card
        _ = s.factorial * (k ^ s * (Bad₂ A).card) := by ring
        _ ≤ s.factorial * (k * k.choose s * U) := Nat.mul_le_mul_left _ hmul1
        _ = k * (k.choose s * s.factorial) * U := by ring
        _ ≤ k * k ^ s * U := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hchoose_fact)
    have hmul3 : s.factorial * (Bad₂ A).card ≤ k * U := by
      have hpos : 0 < k ^ s := Nat.pow_pos hk_pos
      have : k ^ s * (s.factorial * (Bad₂ A).card) ≤ k ^ s * (k * U) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hmul2
      exact Nat.le_of_mul_le_mul_left this hpos
    have hmul4 : 4 * k ^ 2 * (Bad₂ A).card ≤ k * U :=
      (Nat.mul_le_mul_right _ hfact).trans hmul3
    have : k * (4 * k * (Bad₂ A).card) ≤ k * U := by
      simpa [sq, mul_assoc, mul_left_comm, mul_comm] using hmul4
    exact Nat.le_of_mul_le_mul_left this hk_pos
  let Bad (A : Finset (Fin m)) := Bad₁ A ∪ Bad₂ A
  have hBad_lt : ∀ A : Finset (Fin m), A.card = k → k * (Bad A).card < U := by
    intro A hA
    have h1 := hBad₁_lt A hA
    have h2 := hBad₂_le A hA
    have hcard : (Bad A).card ≤ (Bad₁ A).card + (Bad₂ A).card := Finset.card_union_le _ _
    have h4 : 4 * k * (Bad A).card < 4 * U := calc
      4 * k * (Bad A).card
        ≤ 4 * k * ((Bad₁ A).card + (Bad₂ A).card) := Nat.mul_le_mul_left _ hcard
      _ = 2 * (2 * k * (Bad₁ A).card) + 4 * k * (Bad₂ A).card := by ring
      _ < 2 * U + U := by omega
      _ ≤ 4 * U := by omega
    exact Nat.lt_of_mul_lt_mul_left (show 4 * (k * (Bad A).card) < 4 * U by linarith)
  let BadFam (A : Finset (Fin m)) : Finset (Fin T₁ → Fin m → Fin k × Fin (k ^ 2)) :=
    Finset.univ.filter fun H ↦ ∀ t, H t ∈ Bad A
  have hBadFam_card : ∀ A, (BadFam A).card = (Bad A).card ^ T₁ := fun A ↦ by
    have hbij : (BadFam A).card = Fintype.card (Fin T₁ → Bad A) := by
      refine Finset.card_bij (fun H hH t ↦ ⟨H t, (Finset.mem_filter.mp hH).2 t⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun H₁ _ H₂ _ h ↦ funext fun t ↦ congrArg Subtype.val (congrFun h t))
        (fun f _ ↦ ⟨fun t ↦ (f t).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ↦ (f t).2⟩,
          funext fun t ↦ Subtype.ext rfl⟩)
    simpa [Fintype.card_coe] using hbij
  let kSets : Finset (Finset (Fin m)) := Finset.univ.powersetCard k
  have hkSets_ne : kSets.Nonempty := by
    obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin m)))
      (by simpa using hkm)
    exact ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩⟩
  have htot_lt : (kSets.biUnion BadFam).card <
      Fintype.card (Fin T₁ → Fin m → Fin k × Fin (k ^ 2)) := by
    have hmul_lt : k ^ T₁ * (kSets.biUnion BadFam).card < k ^ T₁ * U ^ T₁ := by
      calc k ^ T₁ * (kSets.biUnion BadFam).card
        _ ≤ k ^ T₁ * ∑ A ∈ kSets, (BadFam A).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ A ∈ kSets, (k * (Bad A).card) ^ T₁ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun A _ ↦ ?_
            rw [hBadFam_card, mul_pow]
        _ < ∑ _A ∈ kSets, U ^ T₁ := by
            refine Finset.sum_lt_sum_of_nonempty hkSets_ne fun A hA ↦ ?_
            exact Nat.pow_lt_pow_left (hBad_lt A (Finset.mem_powersetCard.mp hA).2) (by omega)
        _ = m.choose k * U ^ T₁ := by simp [kSets]
        _ ≤ m ^ k * U ^ T₁ := Nat.mul_le_mul_right _ (choose_le_pow m k)
        _ ≤ k ^ T₁ * U ^ T₁ := Nat.mul_le_mul_right _ hT₁_pow
    have hcard_all : Fintype.card (Fin T₁ → Fin m → Fin k × Fin (k ^ 2)) = U ^ T₁ := by simp [U]
    rw [hcard_all]
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have hex : ∃ H : Fin T₁ → Fin m → Fin k × Fin (k ^ 2), H ∉ kSets.biUnion BadFam := by
    by_contra hall
    push Not at hall
    have huniv : kSets.biUnion BadFam = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [huniv, Finset.card_univ] at htot_lt
    exact lt_irrefl _ htot_lt
  obtain ⟨H, hH⟩ := hex
  refine ⟨H, fun A hAk ↦ ?_⟩
  have hrem : k - A.card ≤ (Finset.univ \ A).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hrem
  have hdisj : Disjoint A E := Finset.disjoint_left.mpr fun z hz hE ↦
    (Finset.mem_sdiff.mp (hEsub hE)).2 hz
  let A' := A ∪ E
  have hA'mem : A' ∈ kSets := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
    rw [Finset.card_union_of_disjoint hdisj, hEcard]; omega⟩
  have hnotBad : H ∉ BadFam A' := fun h ↦ hH (Finset.mem_biUnion.mpr ⟨A', hA'mem, h⟩)
  simp only [BadFam, Bad, Bad₁, Bad₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and, not_forall, not_or, not_not, not_exists, not_lt] at hnotBad
  obtain ⟨t, hInj, hBuck⟩ := hnotBad
  refine ⟨t, hInj.mono (by exact_mod_cast Finset.subset_union_left), fun u ↦ ?_⟩
  exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)).trans
    (hBuck u)

/-- Pure arithmetic bound for the four-round Naor–Orlitsky–Shor bit budget (`k > 2 ^ 15`). -/
private theorem nos_bit_count_bound {m k : ℕ} (hk_big : 2 ^ 15 < k) (hkm : k ≤ m) :
    ((Nat.clog 2 (Nat.clog k (m ^ k)) + Nat.clog 2 k +
        Nat.clog 2 (Nat.clog 2 ((k ^ 2) ^ Nat.clog 2 k)) +
        Nat.clog 2 ((Nat.clog 2 k) ^ 2) : ℕ) : ℝ) ≤
      Real.logb 2 (Real.logb 2 (m : ℝ)) + 2 * Real.logb 2 (k : ℝ) +
        3 * Real.logb 2 (Real.logb 2 (k : ℝ)) + 7 := by
  set s := Nat.clog 2 k
  set T₁ := Nat.clog k (m ^ k)
  set T₂ := Nat.clog 2 ((k ^ 2) ^ s)
  set b₁ := Nat.clog 2 T₁
  set b₂ := Nat.clog 2 k
  set b₃ := Nat.clog 2 T₂
  set b₄ := Nat.clog 2 (s ^ 2)
  have hs16 : 16 ≤ s := by
    by_contra hlt
    have := (Nat.le_pow_clog (by norm_num : 1 < 2) k).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega : s ≤ 15))
    omega
  have hT₁_pos : 1 ≤ T₁ := Nat.clog_pos (by omega) (by
    have h1 : k ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hkm 2
    have h2 : m ^ 2 ≤ m ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith)
  have hT₂_pos : 1 ≤ T₂ := Nat.clog_pos (by norm_num) (by
    have : 2 ^ 2 ≤ (k ^ 2) ^ s :=
      (Nat.pow_le_pow_left (by nlinarith : 2 ≤ k ^ 2) 2).trans
        (Nat.pow_le_pow_right (by positivity) (by omega : 2 ≤ s))
    omega)
  set u := Real.logb 2 (k : ℝ)
  set v := Real.logb 2 (m : ℝ)
  have hu15 : 15 < u := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by exact_mod_cast (by omega : 0 < k))]
    exact_mod_cast hk_big
  have hv_ge_u : u ≤ v :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < k))
      (by exact_mod_cast hkm)
  have hs_lt : (s : ℝ) < u + 1 := clog_two_lt_logb_add_one (by omega)
  have hT₁_lt : (T₁ : ℝ) < (k : ℝ) * v / u + 1 := by
    have hmk_gt1 : 1 < m ^ k := by
      have h1 : k ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hkm 2
      have h2 : m ^ 2 ≤ m ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    have hpred : k ^ (T₁ - 1) < m ^ k := Nat.pow_pred_clog_lt_self k hmk_gt1
    have hR : ((k : ℝ) ^ (T₁ - 1)) < ((m : ℝ) ^ k) := by exact_mod_cast hpred
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hR
    rw [Real.logb_pow, Real.logb_pow, Nat.cast_sub hT₁_pos, Nat.cast_one] at hlog
    have : ((T₁ : ℝ) - 1) < (k : ℝ) * v / u := (lt_div_iff₀ (by linarith)).mpr hlog
    linarith
  have hkv_big : (32768 : ℝ) < (k : ℝ) * v / u := by
    have hkR : (32768 : ℝ) < k := by exact_mod_cast hk_big
    have h1 : (k : ℝ) ≤ (k : ℝ) * v / u := (le_div_iff₀ (by linarith)).mpr (by nlinarith)
    linarith
  have hT₁_sq : (T₁ : ℝ) ^ 2 < 2 * ((k : ℝ) * v / u) ^ 2 := by nlinarith
  have hb1_lt : (b₁ : ℝ) < Real.logb 2 v + u - Real.logb 2 u + 3 / 2 := by
    have h1 := clog_two_lt_logb_add_one hT₁_pos
    have hlog_sq := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hT₁_sq
    have hv_pos : 0 < v := by linarith
    have hk_posR : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    rw [Real.logb_pow, Real.logb_mul (by norm_num) (by positivity),
      Real.logb_self_eq_one (by norm_num), Real.logb_pow,
      Real.logb_div (mul_ne_zero hk_posR.ne' hv_pos.ne') (by linarith),
      Real.logb_mul hk_posR.ne' hv_pos.ne'] at hlog_sq
    norm_num at hlog_sq
    linarith
  have hb2_lt : (b₂ : ℝ) < u + 1 := clog_two_lt_logb_add_one (by omega)
  have hT₂_lt : (T₂ : ℝ) < 2 * (s : ℝ) * u + 1 := by
    have h1 := clog_two_lt_logb_add_one (n := (k ^ 2) ^ s) (Nat.one_le_pow _ _ (by nlinarith))
    have hpow : Real.logb 2 (((k ^ 2) ^ s : ℕ) : ℝ) = 2 * (s : ℝ) * u := by
      rw [Nat.cast_pow, Nat.cast_pow, Real.logb_pow, Real.logb_pow]; norm_num; ring
    rwa [hpow] at h1
  have hT₂_sq : (T₂ : ℝ) ^ 2 < 8 * u ^ 4 := by
    have hT₂_ub : (T₂ : ℝ) < 2.2 * u ^ 2 := by nlinarith
    have hT₂_nn : (0 : ℝ) ≤ T₂ := Nat.cast_nonneg _
    nlinarith [sq_nonneg u]
  have hb3_lt : (b₃ : ℝ) < 2 * Real.logb 2 u + 5 / 2 := by
    have h1 := clog_two_lt_logb_add_one hT₂_pos
    have hlog_sq := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hT₂_sq
    rw [Real.logb_pow, Real.logb_mul (by norm_num) (by positivity),
      show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), Real.logb_pow] at hlog_sq
    norm_num at hlog_sq
    linarith
  have hs2_sq : ((s ^ 2 : ℕ) : ℝ) ^ 2 < 2 * u ^ 4 := by
    have hs_ub : (s : ℝ) < (16 / 15 : ℝ) * u := by linarith
    have hs_nn : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    have hsq : (s : ℝ) ^ 2 < (256 / 225 : ℝ) * u ^ 2 := by nlinarith
    have h4 : ((s : ℝ) ^ 2) ^ 2 < 2 * u ^ 4 := by
      have hu4_pos : (0 : ℝ) < (u ^ 2) ^ 2 := by positivity
      calc ((s : ℝ) ^ 2) ^ 2
        _ ≤ ((256 / 225 : ℝ) * u ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq.le 2
        _ = (65536 / 50625 : ℝ) * (u ^ 2) ^ 2 := by ring
        _ < 2 * (u ^ 2) ^ 2 := by linarith
        _ = 2 * u ^ 4 := by ring
    simpa [Nat.cast_pow] using h4
  have hb4_lt : (b₄ : ℝ) < 2 * Real.logb 2 u + 3 / 2 := by
    have h1 := clog_two_lt_logb_add_one (n := s ^ 2) (by nlinarith)
    rw [Nat.cast_pow] at h1
    have hlog_sq := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hs2_sq
    rw [Real.logb_pow, Real.logb_mul (by norm_num) (by positivity),
      Real.logb_self_eq_one (by norm_num), Real.logb_pow] at hlog_sq
    norm_num at hlog_sq
    linarith
  push_cast
  linarith

/-- **Theorem (`thm:4-rounds`, Naor–Orlitsky–Shor)**: for every list family `L` on a finite
nonempty set `X`, the four-round classical communication complexity of `L-list` is at most
`log₂ log₂ χ(G_L) + 2 log₂ ω(L) + 3 log₂ log₂ ω(L) + 7`. -/
theorem fourRoundClassicalCC_list_upper_bound {X : Type*} [Finite X] [Nonempty X]
    (L : Finset (Finset X)) :
    ((rRoundClassicalCC 4 (listDomain L) listFun).toNat : ℝ) ≤
      Real.logb 2 (Real.logb 2 ((listGraph L).chromaticNumber.toNat : ℝ)) +
        2 * Real.logb 2 (maxListCard L : ℝ) +
        3 * Real.logb 2 (Real.logb 2 (maxListCard L : ℝ)) + 7 := by
  classical
  have := Fintype.ofFinite X
  set m := (listGraph L).chromaticNumber.toNat
  set k := maxListCard L
  by_cases hk1 : k ≤ 1
  · rw [rRoundClassicalCC_eq_zero_of_maxListCard_le_one L hk1 4]
    have hlogk : Real.logb 2 (k : ℝ) = 0 := by interval_cases k <;> simp
    have hlogm : 0 ≤ Real.logb 2 (Real.logb 2 (m : ℝ)) := by
      have hm1 : 1 ≤ m := one_le_chromaticNumber_toNat (listGraph L)
      by_cases hm2 : m = 1
      · simp [hm2]
      · exact Real.logb_nonneg (by norm_num) (by
          rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hm1)]
          exact_mod_cast (by omega : 2 ≤ m))
    simp only [ENat.toNat_zero, Nat.cast_zero, hlogk, mul_zero, Real.logb_zero, add_zero]
    linarith
  · have hk2 : 2 ≤ k := by omega
    have hkm : k ≤ m := maxListCard_le_chromaticNumber L
    by_cases hksmall : k ≤ 2 ^ 15
    · -- For `2 ≤ k ≤ 2 ^ 15`, Orlitsky's 2-round protocol already beats the 4-round bound.
      have h4le2 : rRoundClassicalCC 4 (listDomain L) listFun ≤
          rRoundClassicalCC 2 (listDomain L) listFun :=
        le_iInf fun ⟨p, hr, hsol⟩ ↦ iInf_le_of_le ⟨p, hr.trans (by norm_num), hsol⟩ le_rfl
      have hfin2 : rRoundClassicalCC 2 (listDomain L) listFun ≠ ⊤ :=
        ne_of_lt ((twoRoundClassicalCC_list_clog_bound L hk2).trans_lt (WithTop.coe_lt_top _))
      have htoNat : (rRoundClassicalCC 4 (listDomain L) listFun).toNat ≤
          (rRoundClassicalCC 2 (listDomain L) listFun).toNat :=
        ENat.toNat_le_toNat h4le2 hfin2
      set u := Real.logb 2 (k : ℝ)
      have hu1 : 1 ≤ u := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < k))]
        exact_mod_cast hk2
      have hu15 : u ≤ 15 := by
        rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast (by omega : 0 < k))]
        exact_mod_cast hksmall
      have h2tight : ((rRoundClassicalCC 2 (listDomain L) listFun).toNat : ℝ) ≤
          Real.logb 2 (Real.logb 2 (m : ℝ)) + 3 * u + 3 := by
        have hbd := twoRoundClassicalCC_list_clog_bound L hk2
        set T := Nat.clog 2 (m ^ k)
        have hle_nat : (rRoundClassicalCC 2 (listDomain L) listFun).toNat ≤
            Nat.clog 2 T + Nat.clog 2 (k ^ 2) :=
          ENat.toNat_le_of_le_natCast hbd
        have hmk_gt : 1 < m ^ k := by
          have : 2 ^ 2 ≤ m ^ k :=
            (Nat.pow_le_pow_left (by omega : 2 ≤ m) 2).trans
              (Nat.pow_le_pow_right (by omega) hk2)
          omega
        have hT1 : 1 ≤ T := Nat.clog_pos (by norm_num) hmk_gt
        have hlogm_ge1 : 1 ≤ Real.logb 2 (m : ℝ) := by
          rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < m))]
          exact_mod_cast (by omega : 2 ≤ m)
        have hT_lt : (T : ℝ) < 2 * (k : ℝ) * Real.logb 2 (m : ℝ) := by
          have h1 := clog_two_lt_logb_add_one (n := m ^ k) (by omega)
          rw [Nat.cast_pow, Real.logb_pow] at h1
          have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
          nlinarith
        have hT_log : Real.logb 2 (T : ℝ) < 1 + u + Real.logb 2 (Real.logb 2 (m : ℝ)) := by
          have h1 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hT1) hT_lt
          rw [Real.logb_mul (by positivity) (by linarith : Real.logb 2 (m : ℝ) ≠ 0),
            Real.logb_mul (by norm_num) (Nat.cast_ne_zero.mpr (by omega)),
            Real.logb_self_eq_one (by norm_num)] at h1
          exact h1
        have hb1 := clog_two_lt_logb_add_one hT1
        have hb2 : (Nat.clog 2 (k ^ 2) : ℝ) < 2 * u + 1 := by
          have h := clog_two_lt_logb_add_one (n := k ^ 2) (by nlinarith)
          rwa [Nat.cast_pow, Real.logb_pow, Nat.cast_ofNat] at h
        have hcast : ((rRoundClassicalCC 2 (listDomain L) listFun).toNat : ℝ) ≤
            (Nat.clog 2 T : ℝ) + (Nat.clog 2 (k ^ 2) : ℝ) := by exact_mod_cast hle_nat
        linarith
      have hu_4 : u ≤ 3 * Real.logb 2 u + 4 := by
        by_cases h4 : u ≤ 4
        · linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hu1]
        · by_cases h10 : u ≤ 10
          · have h2le : 2 ≤ Real.logb 2 u := by
              rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
              norm_num; linarith
            linarith
          · by_cases h13 : u ≤ 13
            · have h3le : 3 ≤ Real.logb 2 u := by
                rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
                norm_num; linarith
              linarith
            · have hu13 : (13 : ℝ) < u := not_le.mp h13
              have h113 : (11 / 3 : ℝ) ≤ Real.logb 2 u := by
                rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
                have hcub : ((2 : ℝ) ^ (11 / 3 : ℝ)) ^ 3 ≤ u ^ 3 := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
                  norm_num
                  nlinarith [sq_nonneg u]
                by_contra hlt
                push Not at hlt
                have hlt3 : u ^ 3 < ((2 : ℝ) ^ (11 / 3 : ℝ)) ^ 3 :=
                  pow_lt_pow_left₀ hlt (by linarith) (by norm_num)
                linarith
              linarith
      have hcast4 : ((rRoundClassicalCC 4 (listDomain L) listFun).toNat : ℝ) ≤
          ((rRoundClassicalCC 2 (listDomain L) listFun).toNat : ℝ) := by exact_mod_cast htoNat
      linarith
    · -- Main regime `k > 2 ^ 15`: explicit 4-round Naor–Orlitsky–Shor protocol.
      have hk_big : 2 ^ 15 < k := by omega
      set s := Nat.clog 2 k
      have hs16 : 16 ≤ s := by
        by_contra hlt
        have := (Nat.le_pow_clog (by norm_num : 1 < 2) k).trans
          (Nat.pow_le_pow_right (by norm_num) (by omega : s ≤ 15))
        omega
      have hs_le_k2 : s ≤ k ^ 2 := by
        have h1 : s ≤ 2 ^ (s - 1) := by
          have haux : ∀ n ≥ 15, n + 1 ≤ 2 ^ n := fun n hn ↦ by
            induction n, hn using Nat.le_induction with
            | base => decide
            | succ r _ ih => rw [pow_succ]; omega
          simpa [Nat.sub_add_cancel (by omega : 1 ≤ s)] using haux (s - 1) (by omega)
        have hlt : 2 ^ (s - 1) < k := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < k)
        nlinarith
      have hcol : (listGraph L).Coloring (Fin m) :=
        (listGraph L).colorable_chromaticNumber_of_fintype.some
      set T₁ := Nat.clog k (m ^ k)
      set T₂ := Nat.clog 2 ((k ^ 2) ^ s)
      set b₁ := Nat.clog 2 T₁
      set b₂ := Nat.clog 2 k
      set b₃ := Nat.clog 2 T₂
      set b₄ := Nat.clog 2 (s ^ 2)
      obtain ⟨H₁, hH₁⟩ := exists_nos_stage1_hash_family (m := m) (k := k) hk_big hkm
      obtain ⟨H₂, hH₂⟩ := exists_injective_hash_family (m := k ^ 2) (k := s)
        (by omega) hs_le_k2
      have hT₁_pos : 0 < T₁ := Nat.clog_pos (by omega) (by
        have h1 : k ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hkm 2
        have h2 : m ^ 2 ≤ m ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith)
      have hT₂_pos : 0 < T₂ := Nat.clog_pos (by norm_num) (by
        have : 2 ^ 2 ≤ (k ^ 2) ^ s :=
          (Nat.pow_le_pow_left (by nlinarith : 2 ≤ k ^ 2) 2).trans
            (Nat.pow_le_pow_right (by positivity) (by omega : 2 ≤ s))
        omega)
      have hT₁_le : T₁ ≤ 2 ^ b₁ := Nat.le_pow_clog (by norm_num) T₁
      have hk_le : k ≤ 2 ^ b₂ := Nat.le_pow_clog (by norm_num) k
      have hT₂_le : T₂ ≤ 2 ^ b₃ := Nat.le_pow_clog (by norm_num) T₂
      have hs2_le : s ^ 2 ≤ 2 ^ b₄ := Nat.le_pow_clog (by norm_num) (s ^ 2)
      let pickT₁ (S : Finset X) : Fin T₁ :=
        if h : S ∈ L then
          (hH₁ (S.image hcol) ((Finset.card_image_le).trans (card_le_maxListCard h))).choose
        else ⟨0, hT₁_pos⟩
      let pickT₂ (t₁ : Fin T₁) (u : Fin k) (S : Finset X) : Fin T₂ :=
        let V := ((S.image hcol).filter (fun z ↦ (H₁ t₁ z).1 = u)).image (fun z ↦ (H₁ t₁ z).2)
        if h : V.card ≤ s then (hH₂ V h).choose else ⟨0, hT₂_pos⟩
      let proto : ClassicalProtocol X (Finset X) X :=
        ClassicalProtocol.bobSend b₁ (fun S ↦ encodeBits b₁ (pickT₁ S).val) fun msg₁ ↦
          let t₁ : Fin T₁ :=
            if h : ∃ t' : Fin T₁, encodeBits b₁ t'.val = msg₁ then h.choose else ⟨0, hT₁_pos⟩
          ClassicalProtocol.aliceSend b₂ (fun x ↦ encodeBits b₂ (H₁ t₁ (hcol x)).1.val) fun msg₂ ↦
            let u : Fin k :=
              if h : ∃ u' : Fin k, encodeBits b₂ u'.val = msg₂ then h.choose else ⟨0, by omega⟩
            ClassicalProtocol.bobSend b₃ (fun S ↦ encodeBits b₃ (pickT₂ t₁ u S).val) fun msg₃ ↦
              let t₂ : Fin T₂ :=
                if h : ∃ t' : Fin T₂, encodeBits b₃ t'.val = msg₃ then h.choose else ⟨0, hT₂_pos⟩
              ClassicalProtocol.aliceSend b₄
                  (fun x ↦ encodeBits b₄ (H₂ t₂ (H₁ t₁ (hcol x)).2).val) fun msg₄ ↦
                .output fun S ↦
                  if h : ∃ x ∈ S, (H₁ t₁ (hcol x)).1 = u ∧
                      encodeBits b₄ (H₂ t₂ (H₁ t₁ (hcol x)).2).val = msg₄
                  then h.choose else Classical.arbitrary X
      have hrounds : proto.rounds ≤ 4 := by
        refine ClassicalProtocol.roundsFrom_bobSend_le_succ fun _ ↦ ?_
        refine ClassicalProtocol.roundsFrom_aliceSend_le_succ fun _ ↦ ?_
        refine ClassicalProtocol.roundsFrom_bobSend_le_succ fun _ ↦ ?_
        refine ClassicalProtocol.roundsFrom_aliceSend_le_succ fun _ ↦ ?_
        simp [ClassicalProtocol.roundsFrom_output]
      have hdepth : proto.depth ≤ b₁ + b₂ + b₃ + b₄ := by
        rw [show b₁ + b₂ + b₃ + b₄ = b₁ + (b₂ + (b₃ + b₄)) by omega]
        refine ClassicalProtocol.depth_bobSend_le fun _ ↦ ?_
        refine ClassicalProtocol.depth_aliceSend_le fun _ ↦ ?_
        refine ClassicalProtocol.depth_bobSend_le fun _ ↦ ?_
        simpa using ClassicalProtocol.depth_aliceSend_le (d := 0) (fun _ ↦ le_rfl)
      have hsol : proto.SolvesOn (listDomain L) listFun := by
        intro x S hmem
        simp only [proto, ClassicalProtocol.run_bobSend, ClassicalProtocol.run_aliceSend,
          ClassicalProtocol.run_output, listFun_apply]
        have hexT₁ : ∃ t' : Fin T₁, encodeBits b₁ t'.val = encodeBits b₁ (pickT₁ S).val :=
          ⟨pickT₁ S, rfl⟩
        set t₁ := if h : ∃ t' : Fin T₁, encodeBits b₁ t'.val = encodeBits b₁ (pickT₁ S).val
          then h.choose else ⟨0, hT₁_pos⟩
        have ht₁_eq : t₁ = pickT₁ S := by
          simp only [t₁, hexT₁, ↓reduceDIte]
          exact Fin.ext (encodeBits_inj (lt_of_lt_of_le hexT₁.choose.isLt hT₁_le)
            (lt_of_lt_of_le (pickT₁ S).isLt hT₁_le) hexT₁.choose_spec)
        have hH₁_spec := (hH₁ (S.image hcol)
          ((Finset.card_image_le).trans (card_le_maxListCard hmem.1))).choose_spec
        have hInj₁ : Set.InjOn (H₁ t₁) ((S.image hcol) : Set (Fin m)) := by
          rw [ht₁_eq]; simp only [pickT₁, hmem.1, ↓reduceDIte]; exact hH₁_spec.1
        have hBuck : ∀ u : Fin k, ((S.image hcol).filter fun z ↦ (H₁ t₁ z).1 = u).card ≤ s := by
          rw [ht₁_eq]; simp only [pickT₁, hmem.1, ↓reduceDIte]; exact hH₁_spec.2
        have hexU : ∃ u' : Fin k, encodeBits b₂ u'.val = encodeBits b₂ (H₁ t₁ (hcol x)).1.val :=
          ⟨(H₁ t₁ (hcol x)).1, rfl⟩
        set u := if h : ∃ u' : Fin k, encodeBits b₂ u'.val = encodeBits b₂ (H₁ t₁ (hcol x)).1.val
          then h.choose else ⟨0, by omega⟩
        have hu_eq : u = (H₁ t₁ (hcol x)).1 := by
          simp only [u, hexU, ↓reduceDIte]
          exact Fin.ext (encodeBits_inj (lt_of_lt_of_le hexU.choose.isLt hk_le)
            (lt_of_lt_of_le (H₁ t₁ (hcol x)).1.isLt hk_le) hexU.choose_spec)
        have hexT₂ : ∃ t' : Fin T₂, encodeBits b₃ t'.val = encodeBits b₃ (pickT₂ t₁ u S).val :=
          ⟨pickT₂ t₁ u S, rfl⟩
        set t₂ := if h : ∃ t' : Fin T₂, encodeBits b₃ t'.val = encodeBits b₃ (pickT₂ t₁ u S).val
          then h.choose else ⟨0, hT₂_pos⟩
        have ht₂_eq : t₂ = pickT₂ t₁ u S := by
          simp only [t₂, hexT₂, ↓reduceDIte]
          exact Fin.ext (encodeBits_inj (lt_of_lt_of_le hexT₂.choose.isLt hT₂_le)
            (lt_of_lt_of_le (pickT₂ t₁ u S).isLt hT₂_le) hexT₂.choose_spec)
        set V := ((S.image hcol).filter (fun z ↦ (H₁ t₁ z).1 = u)).image (fun z ↦ (H₁ t₁ z).2)
        have hVcard : V.card ≤ s := (Finset.card_image_le).trans (hBuck u)
        have hInj₂ : Set.InjOn (H₂ t₂) (V : Set (Fin (k ^ 2))) := by
          rw [ht₂_eq]
          change Set.InjOn (H₂ (if h : V.card ≤ s then (hH₂ V h).choose else ⟨0, hT₂_pos⟩)) _
          simp only [hVcard, ↓reduceDIte]
          exact (hH₂ V hVcard).choose_spec
        have hexX : ∃ x' ∈ S, (H₁ t₁ (hcol x')).1 = u ∧
            encodeBits b₄ (H₂ t₂ (H₁ t₁ (hcol x')).2).val =
              encodeBits b₄ (H₂ t₂ (H₁ t₁ (hcol x)).2).val :=
          ⟨x, hmem.2, hu_eq.symm, rfl⟩
        simp only [hexX, ↓reduceDIte]
        set x' := hexX.choose
        have hx'S : x' ∈ S := hexX.choose_spec.1
        have hx'u : (H₁ t₁ (hcol x')).1 = u := hexX.choose_spec.2.1
        have hx'v_val : (H₂ t₂ (H₁ t₁ (hcol x')).2).val = (H₂ t₂ (H₁ t₁ (hcol x)).2).val :=
          encodeBits_inj (lt_of_lt_of_le (H₂ t₂ _).isLt hs2_le)
            (lt_of_lt_of_le (H₂ t₂ _).isLt hs2_le) hexX.choose_spec.2.2
        have hx'memV : (H₁ t₁ (hcol x')).2 ∈ V :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hx'S, hx'u⟩)
        have hxmemV : (H₁ t₁ (hcol x)).2 ∈ V :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hmem.2,
            hu_eq.symm⟩)
        have h2eq : (H₁ t₁ (hcol x')).2 = (H₁ t₁ (hcol x)).2 :=
          hInj₂ hx'memV hxmemV (Fin.ext hx'v_val)
        have hH1eq : H₁ t₁ (hcol x') = H₁ t₁ (hcol x) :=
          Prod.ext (hx'u.trans hu_eq) h2eq
        have hcoleq : hcol x' = hcol x :=
          hInj₁ (Finset.mem_image_of_mem _ hx'S) (Finset.mem_image_of_mem _ hmem.2) hH1eq
        by_contra hne
        exact hcol.valid ⟨hne, S, hmem.1, hx'S, hmem.2⟩ hcoleq
      have hcc_le : (rRoundClassicalCC 4 (listDomain L) listFun).toNat ≤ b₁ + b₂ + b₃ + b₄ :=
        ENat.toNat_le_of_le_natCast ((rRoundClassicalCC_le_of_protocol proto hrounds hsol).trans
          (by exact_mod_cast hdepth))
      exact le_trans (by exact_mod_cast hcc_le) (nos_bit_count_bound hk_big hkm)

end NaorOrlitskyShor

end Papers.arxiv_1812_09290

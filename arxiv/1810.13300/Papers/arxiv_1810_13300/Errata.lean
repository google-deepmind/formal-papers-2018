module

public import Papers.arxiv_1810_13300.Applications
public import Papers.arxiv_1810_13300.Harmonious

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Statement Discrepancies, Repairs, and Additional Concrete Witnesses

Compiling refutations, amended statements, and concrete finite-graph witnesses for
Johann A. Makowsky and Vsevolod Rakita, *On Weakly Distinguishing Graph Polynomials*,
Discrete Mathematics & Theoretical Computer Science 21(1) (2019), arXiv:1810.13300
(`DP3polFinal.tex`; source distributed under CC0 1.0,
`https://creativecommons.org/publicdomain/zero/1.0/`). All declarations live in
`namespace Papers.arxiv_1810_13300`.

## Main declarations

- **Discrepancy 1 — Frieze's independence-number constant (Section 4, Theorem 8, lines 342–346)**:
  - `erratum_frieze_not_almostAll_natLog`, `erratum_frieze_not_almostAllUnlabeled_natLog`
  - `erratum_frieze_not_almostAll_log2`, `erratum_frieze_not_almostAllUnlabeled_log2`
  - `erratum_frieze_repaired_statement`
- **Discrepancy 2 — $\mathcal{C}$-coloring independence/clique function formula (Section 1,
  Bullet 4, lines 183–189)**:
  - `smallOrEdgelessClass`, `smallOrCompleteClass`,
    `isHereditaryGraphClass_smallOrEdgelessClass`, `isHereditaryGraphClass_smallOrCompleteClass`
  - `smallOrEdgelessIndepFn`, `monotone_smallOrEdgelessIndepFn`,
    `linear_bound_smallOrEdgelessIndepFn`, `isIndepFunc_smallOrEdgelessClass`,
    `isCliqueFunc_smallOrCompleteClass`
  - `erratum_cColorable_indep_counterexample`, `erratum_cColorable_clique_counterexample`
  - `erratum_cColorable_repaired`
- **Additional concrete witnesses & trivial polynomial (Section 1, line 110)**:
  - `numEdgesPoly`, `isGraphPolynomial_numEdgesPoly`, `weaklyDistinguishing_numEdgesPoly`
  - `clawGraph`, `isPMate_cliquePoly_fin_four`, `isPMate_indepPoly_fin_four`

## Source correspondence

- `DP3polFinal.tex`, lines 342–346 (Theorem 8): Frieze constant refutations and repaired
  asymptotic.
- `DP3polFinal.tex`, lines 183–189 (Section 1, Bullet 4): `smallOrEdgelessClass`,
  `smallOrCompleteClass`, and `K_4`/`I_4` counterexamples and repairs.
- `DP3polFinal.tex`, line 110 ($X^{|E(G)|}$): `numEdgesPoly`, `weaklyDistinguishing_numEdgesPoly`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full mathematical explanations of the two statement
discrepancies proved and repaired in this module.
-/

public section

namespace Papers.arxiv_1810_13300

open SimpleGraph

open Filter
open scoped Topology

/-! ### 1. Discrepancy 1: Frieze Constant in $G(n, 1/2)$ (Section 4, Theorem 8) -/

section FriezeErratum

/-- Natural-logarithm labeled refutation of Theorem 8 (`DP3polFinal.tex`, lines 342–346): it is
false that almost all labeled graphs satisfy `0.9 * (4 * Real.log (n / 2)) ≤ G.indepNum`. -/
theorem erratum_frieze_not_almostAll_natLog :
    ¬ AlmostAll (fun {n} G ↦
      (1 - 1 / 10 : ℝ) * (4 * Real.log ((n : ℝ) / 2)) ≤ (G.indepNum : ℝ)) :=
  not_almostAll_four_log_half_le_indepNum

/-- Natural-logarithm unlabeled refutation of Theorem 8: it is false that almost all unlabeled
graphs satisfy `0.9 * (4 * Real.log (n / 2)) ≤ α(G)`. -/
theorem erratum_frieze_not_almostAllUnlabeled_natLog :
    ¬ AlmostAllUnlabeled (liftUnlabeled (fun {n} G ↦
      (1 - 1 / 10 : ℝ) * (4 * Real.log ((n : ℝ) / 2)) ≤ (G.indepNum : ℝ))) := by
  have hIso : ∀ {n : ℕ} {G H : SimpleGraph (Fin n)}, G ≃g H →
      (((1 - 1 / 10 : ℝ) * (4 * Real.log ((n : ℝ) / 2)) ≤ (G.indepNum : ℝ)) ↔
       ((1 - 1 / 10 : ℝ) * (4 * Real.log ((n : ℝ) / 2)) ≤ (H.indepNum : ℝ))) :=
    fun e ↦ by simp only [indepNum_congr e]
  rw [← almostAll_iff_almostAllUnlabeled hIso]
  exact erratum_frieze_not_almostAll_natLog

private lemma almostAll_mono_eventually_err {H₁ H₂ : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (h₁ : AlmostAll H₁) (himp : ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n), H₁ G → H₂ G) :
    AlmostAll H₂ := by
  rw [almostAll_iff] at h₁ ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ tendsto_const_nhds
    (himp.mono fun n hn ↦ by gcongr; exact labeledGraphCount_mono (hn ·))
    (Eventually.of_forall fun n ↦ by
      rw [div_le_one (by positivity)]
      exact_mod_cast labeledGraphCount_le_two_pow_choose_two H₂ n)

/-- Base-2 logarithm labeled refutation of Theorem 8: even if `\log` denotes `\log_2`, it is false
that almost all labeled graphs satisfy `0.9 * (4 * Real.log_2 (n / 2)) ≤ G.indepNum`. -/
theorem erratum_frieze_not_almostAll_log2 :
    ¬ AlmostAll (fun {n} G ↦
      (1 - 1 / 10 : ℝ) * (4 * (Real.log ((n : ℝ) / 2) / Real.log 2)) ≤ (G.indepNum : ℝ)) := by
  intro hbad
  have hinter := almostAll_inter hbad (almostAll_indepNum_le (1 / 10) (by norm_num))
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbot : AlmostAll (fun _ ↦ False) := by
    refine almostAll_mono_eventually_err hinter ?_
    filter_upwards [eventually_ge_atTop 2,
      hlog_atTop.eventually_ge_atTop (4 * Real.log 2)] with n hn2 hlog_ge G ⟨hlo, hhi⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_half : Real.log ((n : ℝ) / 2) = Real.log n - Real.log 2 :=
      Real.log_div hn_pos.ne' two_ne_zero
    rw [hlog_half] at hlo
    have hmul : (1 - 1 / 10 : ℝ) * (4 * ((Real.log n - Real.log 2) / Real.log 2)) *
        Real.log 2 ≤ (G.indepNum : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hlo hlog2_pos.le
    have hmul' : (G.indepNum : ℝ) * Real.log 2 ≤
        (1 + 1 / 10 : ℝ) * (2 / Real.log 2 * Real.log n) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hhi hlog2_pos.le
    have h1 : (1 - 1 / 10 : ℝ) * (4 * ((Real.log n - Real.log 2) / Real.log 2)) * Real.log 2 =
        (36 / 10 : ℝ) * (Real.log n - Real.log 2) := by
      field_simp [hlog2_pos.ne']
      ring
    have h2 : (1 + 1 / 10 : ℝ) * (2 / Real.log 2 * Real.log n) * Real.log 2 =
        (22 / 10 : ℝ) * Real.log n := by
      field_simp [hlog2_pos.ne']
      ring
    linarith
  exact not_almostAll_false hbot

/-- Base-2 logarithm unlabeled refutation of Theorem 8. -/
theorem erratum_frieze_not_almostAllUnlabeled_log2 :
    ¬ AlmostAllUnlabeled (liftUnlabeled (fun {n} G ↦
      (1 - 1 / 10 : ℝ) * (4 * (Real.log ((n : ℝ) / 2) / Real.log 2)) ≤ (G.indepNum : ℝ))) := by
  have hIso : ∀ {n : ℕ} {G H : SimpleGraph (Fin n)}, G ≃g H →
      (((1 - 1 / 10 : ℝ) * (4 * (Real.log ((n : ℝ) / 2) / Real.log 2)) ≤ (G.indepNum : ℝ)) ↔
       ((1 - 1 / 10 : ℝ) * (4 * (Real.log ((n : ℝ) / 2) / Real.log 2)) ≤ (H.indepNum : ℝ))) :=
    fun e ↦ by simp only [indepNum_congr e]
  rw [← almostAll_iff_almostAllUnlabeled hIso]
  exact erratum_frieze_not_almostAll_log2

/-- **Repaired Frieze statement**: in $G(n, 1/2)$, almost all labeled and unlabeled graphs have
independence number concentrated around `(2 / Real.log 2) * Real.log n`, and the upper bound
`α(G) ≤ 4 * Real.log (n / 2) + 1 / 10` used in `theorem_classes` remains valid a.a.s. -/
theorem erratum_frieze_repaired_statement (ε : ℝ) (hε : 0 < ε) :
    AlmostAll (fun {n} G ↦
      (1 - ε) * (2 / Real.log 2 * Real.log n) ≤ (G.indepNum : ℝ) ∧
      (G.indepNum : ℝ) ≤ (1 + ε) * (2 / Real.log 2 * Real.log n)) ∧
    AlmostAll (fun {n} G ↦ (G.indepNum : ℝ) ≤ 4 * Real.log ((n : ℝ) / 2) + 1 / 10) :=
  ⟨theorem_frieze_repaired ε hε, almostAll_indepNum_le_four_log_half⟩

end FriezeErratum

/-! ### 2. Discrepancy 2: $\mathcal{C}$-Coloring Independence/Clique Bound (Section 1, Bullet 4) -/

section CColoringErratum

/-- The hereditary graph class of all finite graphs on at most `2` vertices together with all
edgeless graphs. -/
@[expose]
def smallOrEdgelessClass : GraphClass :=
  fun ⦃V⦄ G ↦ (Finite V ∧ Nat.card V ≤ 2) ∨ G = ⊥

/-- Definitional unfolding lemma for `smallOrEdgelessClass`. -/
theorem smallOrEdgelessClass_def :
    smallOrEdgelessClass = fun ⦃V⦄ G ↦ (Finite V ∧ Nat.card V ≤ 2) ∨ G = ⊥ := rfl

@[simp, grind =]
theorem smallOrEdgelessClass_apply {V : Type} (G : SimpleGraph V) :
    smallOrEdgelessClass G ↔ (Finite V ∧ Nat.card V ≤ 2) ∨ G = ⊥ := Iff.rfl

/-- `smallOrEdgelessClass` is a hereditary graph class (closed under graph isomorphism and induced
subgraphs). -/
theorem isHereditaryGraphClass_smallOrEdgelessClass :
    IsHereditaryGraphClass smallOrEdgelessClass := by
  rw [isHereditaryGraphClass_def]
  refine ⟨fun _ _ G H e hG ↦ ?_, fun _ G s hG ↦ ?_⟩
  · rw [smallOrEdgelessClass_apply] at hG ⊢
    rcases hG with ⟨hfin, hcard⟩ | rfl
    · exact Or.inl ⟨Finite.of_equiv _ e.toEquiv,
        (Nat.card_congr e.toEquiv).symm.trans_le hcard⟩
    · refine Or.inr (by
        ext u v
        simp only [bot_adj, iff_false]
        exact fun hadj ↦ absurd (e.symm.map_rel_iff.mpr hadj) (by simp))
  · rw [smallOrEdgelessClass_apply] at hG ⊢
    rcases hG with ⟨hfin, hcard⟩ | rfl
    · exact Or.inl ⟨Subtype.finite,
        (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans hcard⟩
    · exact Or.inr (by ext ⟨u, _⟩ ⟨v, _⟩; simp)

/-- The complement hereditary class `smallOrCompleteClass`: finite graphs on at most `2` vertices
together with complete graphs. -/
@[expose]
def smallOrCompleteClass : GraphClass :=
  graphComplClass smallOrEdgelessClass

/-- Definitional unfolding lemma for `smallOrCompleteClass`. -/
theorem smallOrCompleteClass_def :
    smallOrCompleteClass = graphComplClass smallOrEdgelessClass := rfl

@[simp, grind =]
theorem smallOrCompleteClass_apply {V : Type} (G : SimpleGraph V) :
    smallOrCompleteClass G ↔ (Finite V ∧ Nat.card V ≤ 2) ∨ G = ⊤ := by
  rw [smallOrCompleteClass_def, graphComplClass_apply, smallOrEdgelessClass_apply]
  exact or_congr_right
    ⟨fun h ↦ by simpa only [compl_compl, compl_bot] using congrArg Compl.compl h,
     fun h ↦ by simp [h]⟩

/-- `smallOrCompleteClass` is a hereditary graph class. -/
theorem isHereditaryGraphClass_smallOrCompleteClass :
    IsHereditaryGraphClass smallOrCompleteClass := by
  rw [isHereditaryGraphClass_def]
  refine ⟨IsGraphClass.graphComplClass isHereditaryGraphClass_smallOrEdgelessClass.isGraphClass,
    fun V G s hG ↦ ?_⟩
  rw [smallOrCompleteClass_def, graphComplClass_apply] at hG ⊢
  rw [compl_induce]
  exact isHereditaryGraphClass_smallOrEdgelessClass.induce Gᶜ s hG

/-- The sharp independence/clique function `g(0) = 0, g(1) = g(2) = 1, g(n) = n (n ≥ 3)` for
`smallOrEdgelessClass` and `smallOrCompleteClass`. -/
@[expose]
def smallOrEdgelessIndepFn (n : ℕ) : ℕ :=
  if n ≤ 2 then min n 1 else n

/-- `smallOrEdgelessIndepFn` is monotone increasing. -/
theorem monotone_smallOrEdgelessIndepFn : Monotone smallOrEdgelessIndepFn := by
  intro a b hab
  dsimp only [smallOrEdgelessIndepFn]
  split_ifs with ha hb <;> omega

/-- `smallOrEdgelessIndepFn` satisfies the linear lower bound `n / 2 ≤ g n` for all `n`. -/
theorem linear_bound_smallOrEdgelessIndepFn (n : ℕ) :
    (n : ℝ) / 2 ≤ (smallOrEdgelessIndepFn n : ℝ) := by
  dsimp only [smallOrEdgelessIndepFn]
  split_ifs with h
  · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> norm_num
  · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    linarith

/-- `smallOrEdgelessIndepFn` is an independence function for `smallOrEdgelessClass`. -/
theorem isIndepFunc_smallOrEdgelessClass :
    IsIndepFunc smallOrEdgelessClass smallOrEdgelessIndepFn := by
  rw [isIndepFunc_iff]
  intro V _ G hG
  rw [smallOrEdgelessClass_apply, Nat.card_eq_fintype_card] at hG
  dsimp only [smallOrEdgelessIndepFn]
  by_cases h2 : Fintype.card V ≤ 2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
    · have : min (Fintype.card V) 1 = 0 := by omega
      rw [this]
      exact ⟨∅, by simp [isIndepSet_iff], Finset.card_empty⟩
    · have : min (Fintype.card V) 1 = 1 := by omega
      rw [this]
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
      exact ⟨{v}, by simp [isIndepSet_iff], Finset.card_singleton v⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
    rcases hG with ⟨_, hle⟩ | rfl
    · exact absurd hle h2
    · exact ⟨Finset.univ, fun _ _ _ _ _ ↦ by simp, Finset.card_univ⟩

/-- `smallOrEdgelessIndepFn` is a clique function for `smallOrCompleteClass`. -/
theorem isCliqueFunc_smallOrCompleteClass :
    IsCliqueFunc smallOrCompleteClass smallOrEdgelessIndepFn := by
  rw [smallOrCompleteClass_def, isCliqueFunc_graphComplClass_iff]
  exact isIndepFunc_smallOrEdgelessClass

/-- The complete graph $K_4$ is `smallOrEdgelessClass`-2-colorable (partition `{0, 1, 2, 3}` into
two pairs `{0, 1}` and `{2, 3}` of size `2`). -/
theorem isCColorable_smallOrEdgelessClass_two_top_four :
    IsCColorable smallOrEdgelessClass 2 (⊤ : SimpleGraph (Fin 4)) := by
  rw [isCColorable_iff]
  refine ⟨fun x : Fin 4 ↦ if x.val < 2 then 0 else 1, fun i ↦ ?_⟩
  rw [smallOrEdgelessClass_apply, Nat.card_eq_fintype_card, Fintype.card_subtype]
  fin_cases i
  · exact Or.inl ⟨Subtype.finite, by decide⟩
  · exact Or.inl ⟨Subtype.finite, by decide⟩

/-- The edgeless graph $I_4$ is `smallOrCompleteClass`-2-colorable. -/
theorem isCColorable_smallOrCompleteClass_two_bot_four :
    IsCColorable smallOrCompleteClass 2 (⊥ : SimpleGraph (Fin 4)) := by
  rw [isCColorable_iff]
  refine ⟨fun x : Fin 4 ↦ if x.val < 2 then 0 else 1, fun i ↦ ?_⟩
  rw [smallOrCompleteClass_apply, Nat.card_eq_fintype_card, Fintype.card_subtype]
  fin_cases i
  · exact Or.inl ⟨Subtype.finite, by decide⟩
  · exact Or.inl ⟨Subtype.finite, by decide⟩

private lemma indepNum_top_fin_four : (⊤ : SimpleGraph (Fin 4)).indepNum = 1 := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := (⊤ : SimpleGraph (Fin 4)).exists_isNIndepSet_indepNum
    rw [← hS.card_eq, Finset.card_le_one]
    intro a ha b hb
    by_contra hne
    exact hS.isIndepSet ha hb hne (by simp [hne])
  · have h1 : (⊤ : SimpleGraph (Fin 4)).IsIndepSet (({0} : Finset (Fin 4)) : Set (Fin 4)) := by
      intro x hx y hy hne
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      exact absurd (hx.trans hy.symm) hne
    simpa using h1.card_le_indepNum

/-- **Counterexample to Section 1, Bullet 4 (independence version)**: even for a hereditary
graph class `C`, a monotone independence function `g` satisfying `g(n) ≥ n / 2`, and `k = 2`
colors, the claimed formula `n ↦ ⌈g(n) / k⌉` fails to be an independence function for
`cColorableClass C k`, witnessed by $K_4$ where `⌈g(4) / 2⌉ = 2 > 1 = α(K_4)`. -/
theorem erratum_cColorable_indep_counterexample :
    ∃ (C : GraphClass) (g : ℕ → ℕ) (k : ℕ),
      0 < k ∧ IsHereditaryGraphClass C ∧ Monotone g ∧
      (∀ n : ℕ, (n : ℝ) / 2 ≤ (g n : ℝ)) ∧
      IsIndepFunc C g ∧
      ¬ IsIndepFunc (cColorableClass C k) (fun n ↦ Nat.ceil ((g n : ℝ) / (k : ℝ))) := by
  refine ⟨smallOrEdgelessClass, smallOrEdgelessIndepFn, 2, by decide,
    isHereditaryGraphClass_smallOrEdgelessClass, monotone_smallOrEdgelessIndepFn,
    linear_bound_smallOrEdgelessIndepFn, isIndepFunc_smallOrEdgelessClass, fun hind ↦ ?_⟩
  have hle := hind.le_indepNum (⊤ : SimpleGraph (Fin 4))
    isCColorable_smallOrEdgelessClass_two_top_four
  have hceil :
      Nat.ceil ((smallOrEdgelessIndepFn (Fintype.card (Fin 4)) : ℝ) / ((2 : ℕ) : ℝ)) = 2 := by
    rw [Fintype.card_fin]
    dsimp only [smallOrEdgelessIndepFn]
    norm_num
  have hind_top : (⊤ : SimpleGraph (Fin 4)).indepNum = 1 := indepNum_top_fin_four
  omega

/-- **Counterexample to Section 1, Bullet 4 (clique version)**: dually, for the hereditary class
`smallOrCompleteClass`, monotone clique function `g` with `g(n) ≥ n / 2`, and `k = 2`, the
claimed formula `n ↦ ⌈g(n) / k⌉` fails on $I_4$ where `⌈g(4) / 2⌉ = 2 > 1 = ω(I_4)`. -/
theorem erratum_cColorable_clique_counterexample :
    ∃ (C : GraphClass) (g : ℕ → ℕ) (k : ℕ),
      0 < k ∧ IsHereditaryGraphClass C ∧ Monotone g ∧
      (∀ n : ℕ, (n : ℝ) / 2 ≤ (g n : ℝ)) ∧
      IsCliqueFunc C g ∧
      ¬ IsCliqueFunc (cColorableClass C k) (fun n ↦ Nat.ceil ((g n : ℝ) / (k : ℝ))) := by
  refine ⟨smallOrCompleteClass, smallOrEdgelessIndepFn, 2, by decide,
    isHereditaryGraphClass_smallOrCompleteClass, monotone_smallOrEdgelessIndepFn,
    linear_bound_smallOrEdgelessIndepFn, isCliqueFunc_smallOrCompleteClass, fun hcl ↦ ?_⟩
  have hle := hcl.le_cliqueNum (⊥ : SimpleGraph (Fin 4))
    isCColorable_smallOrCompleteClass_two_bot_four
  have hceil :
      Nat.ceil ((smallOrEdgelessIndepFn (Fintype.card (Fin 4)) : ℝ) / ((2 : ℕ) : ℝ)) = 2 := by
    rw [Fintype.card_fin]
    dsimp only [smallOrEdgelessIndepFn]
    norm_num
  have hcl_bot : (⊥ : SimpleGraph (Fin 4)).cliqueNum = 1 := by
    rw [← indepNum_compl, compl_bot]
    exact indepNum_top_fin_four
  omega

/-- **Repaired Bullet 4**: if `0 < k`, `0 < a`, and `C` is isomorphism-closed with a linear-rate
independence or clique function `g(m) ≥ m / a`, then `cColorableClass C k` has the linear-rate
independence/clique function `n ↦ ⌈n / (k * a)⌉` and `propPoly (cColorableClass C k)` is weakly
distinguishing. -/
theorem erratum_cColorable_repaired {C : GraphClass} (hC : IsGraphClass C) {k a : ℕ}
    (hk : 0 < k) (ha : 0 < a) {g : ℕ → ℕ} (hfun : IsIndepFunc C g ∨ IsCliqueFunc C g)
    (hbound : ∀ m : ℕ, (m : ℝ) / (a : ℝ) ≤ (g m : ℝ)) :
    (IsIndepFunc (cColorableClass C k) (fun n ↦ Nat.ceil ((n : ℝ) / ((k * a : ℕ) : ℝ))) ∨
      IsCliqueFunc (cColorableClass C k) (fun n ↦ Nat.ceil ((n : ℝ) / ((k * a : ℕ) : ℝ)))) ∧
    WeaklyDistinguishing (fun {n} ↦ propPoly (cColorableClass C k) (V := Fin n)) := by
  refine ⟨?_, cor_cColorable_weaklyDistinguishing hC hk hfun ha hbound⟩
  rcases hfun with hind | hcl
  · exact Or.inl (isIndepFunc_cColorableClass_repaired hk ha hind hbound)
  · exact Or.inr (isCliqueFunc_cColorableClass_repaired hk ha hcl hbound)

end CColoringErratum

/-! ### 3. Additional Concrete Witnesses and Edge-Count Polynomial (`Section 1`) -/

section ConcreteWitnesses

/-- The edge-count polynomial $X^{|E(G)|}$ of a finite simple graph `G`
(`DP3polFinal.tex`, line 110). -/
@[expose]
noncomputable def numEdgesPoly {V : Type*} [Fintype V] (G : SimpleGraph V) : Polynomial ℤ :=
  let _ : Fintype G.edgeSet := by classical exact Fintype.ofFinite _
  Polynomial.X ^ Fintype.card G.edgeSet

/-- Characterization of `numEdgesPoly` via `G.edgeSet.ncard`. -/
theorem numEdgesPoly_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    numEdgesPoly G = Polynomial.X ^ G.edgeSet.ncard := by
  dsimp only [numEdgesPoly]
  rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]

/-- On finite graphs, `numEdgesPoly G` equals `X ^ #G.edgeFinset`. -/
theorem numEdgesPoly_eq_X_pow_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    numEdgesPoly G = Polynomial.X ^ G.edgeFinset.card := by
  rw [numEdgesPoly_def, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

/-- Isomorphic finite simple graphs have equal edge-count polynomials. -/
theorem numEdgesPoly_congr {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    numEdgesPoly G = numEdgesPoly H := by
  rw [numEdgesPoly_def, numEdgesPoly_def]
  have himg : Sym2.map e '' G.edgeSet = H.edgeSet := by
    ext x
    induction x using Sym2.ind with
    | _ u v =>
      simp only [Set.mem_image, mem_edgeSet, Sym2.exists, Sym2.map_mk]
      constructor
      · rintro ⟨a, b, hab, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact e.map_rel_iff.mpr hab
        · exact (e.map_rel_iff.mpr hab).symm
      · intro huv
        refine ⟨e.symm u, e.symm v, e.symm.map_rel_iff.mpr huv, ?_⟩
        simp
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]

/-- The edge-count polynomial `numEdgesPoly` is a graph polynomial on `SimpleGraph (Fin n)`. -/
theorem isGraphPolynomial_numEdgesPoly :
    IsGraphPolynomial (fun {n} (G : SimpleGraph (Fin n)) ↦ numEdgesPoly G) :=
  fun ⟨e⟩ ↦ numEdgesPoly_congr e

private lemma edgeSet_ncard_le_choose_two {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.edgeSet.ncard ≤ (Fintype.card V).choose 2 := by
  classical
  let f : G.edgeSet → {e : Sym2 V // ¬ e.IsDiag} := fun e ↦
    ⟨e.1, by
      rcases e with ⟨x, hx⟩
      induction x using Sym2.ind with
      | _ u v =>
        simpa [Sym2.mk_isDiag_iff] using G.ne_of_adj hx⟩
  have hf : Function.Injective f := fun _ _ h ↦
    Subtype.ext (congrArg (fun x : {e : Sym2 V // ¬ e.IsDiag} ↦ x.1) h)
  calc G.edgeSet.ncard
      = Nat.card G.edgeSet := Set.ncard_def G.edgeSet
    _ ≤ Nat.card {e : Sym2 V // ¬ e.IsDiag} := Nat.card_le_card_of_injective f hf
    _ = Fintype.card {e : Sym2 V // ¬ e.IsDiag} := Nat.card_eq_fintype_card
    _ = (Fintype.card V).choose 2 := Sym2.card_subtype_not_diag

/-- Counting bound on attained edge-count polynomials up to order `n`. -/
theorem polyImageCount_numEdgesPoly_le (n : ℕ) :
    polyImageCount (fun {k} (G : SimpleGraph (Fin k)) ↦ numEdgesPoly G) n ≤ n.choose 2 + 1 := by
  rw [polyImageCount_def]
  let S := {p : Polynomial ℤ // ∃ m ≤ n, ∃ G : SimpleGraph (Fin m), numEdgesPoly G = p}
  let φ : S → Fin (n.choose 2 + 1) := fun p ↦ ⟨p.1.natDegree, by
    rcases p.2 with ⟨m, hm, G, hp⟩
    rw [← hp, numEdgesPoly_def, Polynomial.natDegree_X_pow]
    have hle := edgeSet_ncard_le_choose_two G
    rw [Fintype.card_fin] at hle
    have hch : m.choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hm
    omega⟩
  have hφ : Function.Injective φ := fun p₁ p₂ h ↦ Subtype.ext <| by
    have hdeg : p₁.1.natDegree = p₂.1.natDegree := congrArg Fin.val h
    rcases p₁.2 with ⟨m₁, _, G₁, hp₁⟩
    rcases p₂.2 with ⟨m₂, _, G₂, hp₂⟩
    rw [← hp₁, ← hp₂, numEdgesPoly_def, numEdgesPoly_def, Polynomial.natDegree_X_pow,
      Polynomial.natDegree_X_pow] at hdeg
    rw [← hp₁, ← hp₂, numEdgesPoly_def, numEdgesPoly_def, hdeg]
  exact (Nat.card_le_card_of_injective φ hφ).trans_eq (Nat.card_fin _)

private lemma tendsto_choose_two_add_one_div_unlabeled :
    Tendsto (fun n : ℕ ↦ ((n.choose 2 + 1 : ℝ)) / (unlabeledGraphCount n : ℝ))
      atTop (nhds 0) := by
  let r : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) / (2 : ℝ) ^ ((n - 1) / 4)
  have hr4_le : ∀ n ≥ 4, r n ^ 4 ≤ 256 * ((n : ℝ) ^ 4 / (2 : ℝ) ^ n) := fun n hn ↦ by
    have h4 : n - 4 ≤ ((n - 1) / 4) * 4 := by omega
    have hpow : (2 : ℝ) ^ (n - 4) ≤ ((2 : ℝ) ^ ((n - 1) / 4)) ^ 4 := by
      rw [← pow_mul]
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) h4
    have h2n : (2 : ℝ) ^ n = 16 * (2 : ℝ) ^ (n - 4) := by
      have : n = 4 + (n - 4) := by omega
      conv_lhs => rw [this, pow_add]; norm_num
    have hn1 : (n + 1 : ℝ) ^ 4 ≤ 16 * (n : ℝ) ^ 4 := by
      have hn1' : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        linarith
      calc (n + 1 : ℝ) ^ 4 ≤ (2 * (n : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hn1' 4
        _ = 16 * (n : ℝ) ^ 4 := by ring
    have hpos4 : (0 : ℝ) < (2 : ℝ) ^ (n - 4) := by positivity
    calc r n ^ 4 = (n + 1 : ℝ) ^ 4 / ((2 : ℝ) ^ ((n - 1) / 4)) ^ 4 := by dsimp [r]; rw [div_pow]
      _ ≤ (n + 1 : ℝ) ^ 4 / (2 : ℝ) ^ (n - 4) :=
          div_le_div_of_nonneg_left (by positivity) hpos4 hpow
      _ ≤ (16 * (n : ℝ) ^ 4) / (2 : ℝ) ^ (n - 4) :=
          div_le_div_of_nonneg_right hn1 hpos4.le
      _ = 256 * ((n : ℝ) ^ 4 / (2 : ℝ) ^ n) := by rw [h2n]; field_simp [hpos4.ne']; ring
  have hr_tendsto : Tendsto r atTop (nhds 0) := by
    have hlim4 : Tendsto (fun n : ℕ ↦ 256 * ((n : ℝ) ^ 4 / (2 : ℝ) ^ n)) atTop (nhds 0) := by
      simpa using (tendsto_pow_div_two_pow 4).const_mul (256 : ℝ)
    rw [Metric.tendsto_atTop] at hlim4 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hlim4 (ε ^ 4) (pow_pos hε 4)
    refine ⟨max N 4, fun n hn ↦ ?_⟩
    have hn4 : 4 ≤ n := le_of_max_le_right hn
    have hdist : 256 * ((n : ℝ) ^ 4 / (2 : ℝ) ^ n) < ε ^ 4 := by
      simpa [Real.dist_eq, abs_of_nonneg (by positivity :
        (0 : ℝ) ≤ 256 * ((n : ℝ) ^ 4 / (2 : ℝ) ^ n))] using hN n (le_of_max_le_left hn)
    have hr_lt : r n ^ 4 < ε ^ 4 := (hr4_le n hn4).trans_lt hdist
    have hr_nn : 0 ≤ r n := by dsimp [r]; positivity
    simpa [Real.dist_eq, abs_of_nonneg hr_nn] using lt_of_pow_lt_pow_left₀ 4 hε.le hr_lt
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hr_tendsto
  filter_upwards [eventually_ge_atTop 2, hr_tendsto.eventually (Iic_mem_nhds zero_lt_one)]
    with n hn2 hr1
  have hu_pos : (0 : ℝ) < (unlabeledGraphCount n : ℝ) :=
    Nat.cast_pos.mpr (unlabeledGraphCount_pos n)
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n.choose 2 := by positivity
  have hunlab : (2 : ℝ) ^ n.choose 2 ≤ (n.factorial : ℝ) * (unlabeledGraphCount n : ℝ) := by
    exact_mod_cast two_pow_choose_two_le_factorial_mul_unlabeledGraphCount n
  have hfac : (n.factorial : ℝ) ≤ (n + 1 : ℝ) ^ n := by
    exact_mod_cast (Nat.factorial_le_pow n).trans
      (Nat.pow_le_pow_left (Nat.le_succ n) n)
  have hch_le : (n.choose 2 + 1 : ℝ) ≤ (n + 1 : ℝ) ^ n := by
    have h1 : n.choose 2 ≤ n ^ 2 := Nat.choose_le_pow n 2
    have h2 : n.choose 2 + 1 ≤ (n + 1) ^ 2 := by nlinarith
    exact_mod_cast h2.trans (Nat.pow_le_pow_right (by omega) hn2)
  have hexp : 2 * n * ((n - 1) / 4) ≤ n.choose 2 := by
    have h1 : 4 * ((n - 1) / 4) ≤ n - 1 := Nat.mul_div_le (n - 1) 4
    have h2 : 2 * (2 * n * ((n - 1) / 4)) = n * (4 * ((n - 1) / 4)) := by ring
    have h3 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    have h4 : n * (4 * ((n - 1) / 4)) ≤ n * (n - 1) := Nat.mul_le_mul_left n h1
    omega
  have hpow_le : (((2 : ℝ) ^ ((n - 1) / 4)) ^ (2 * n)) ≤ (2 : ℝ) ^ n.choose 2 := by
    rw [← pow_mul, mul_comm ((n - 1) / 4) (2 * n)]
    exact pow_le_pow_right₀ (by norm_num) hexp
  calc (n.choose 2 + 1 : ℝ) / (unlabeledGraphCount n : ℝ)
      ≤ ((n.choose 2 + 1 : ℝ) * (n.factorial : ℝ)) / (2 : ℝ) ^ n.choose 2 := by
          rw [div_le_div_iff₀ hu_pos h2_pos]
          calc (n.choose 2 + 1 : ℝ) * (2 : ℝ) ^ n.choose 2
              ≤ (n.choose 2 + 1 : ℝ) * ((n.factorial : ℝ) * (unlabeledGraphCount n : ℝ)) :=
                mul_le_mul_of_nonneg_left hunlab (by positivity)
            _ = (n.choose 2 + 1 : ℝ) * (n.factorial : ℝ) * (unlabeledGraphCount n : ℝ) := by ring
    _ ≤ ((n + 1 : ℝ) ^ n * (n + 1 : ℝ) ^ n) / (2 : ℝ) ^ n.choose 2 := by gcongr
    _ = ((n + 1 : ℝ) ^ (2 * n)) / (2 : ℝ) ^ n.choose 2 := by rw [← pow_add, two_mul]
    _ ≤ ((n + 1 : ℝ) ^ (2 * n)) / ((2 : ℝ) ^ ((n - 1) / 4)) ^ (2 * n) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
    _ = r n ^ (2 * n) := by dsimp [r]; rw [div_pow]
    _ ≤ r n ^ 1 := pow_le_pow_of_le_one (by dsimp [r]; positivity) hr1 (by omega)
    _ = r n := pow_one _

/-- The edge-count polynomial $X^{|E(G)|}$ (`DP3polFinal.tex`, line 110) is weakly
distinguishing. -/
theorem weaklyDistinguishing_numEdgesPoly :
    WeaklyDistinguishing (fun {n} (G : SimpleGraph (Fin n)) ↦ numEdgesPoly G) := by
  refine weaklyDistinguishing_of_tendsto_polyImageCount_div isGraphPolynomial_numEdgesPoly ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
    tendsto_choose_two_add_one_div_unlabeled
  filter_upwards with n
  gcongr
  exact_mod_cast polyImageCount_numEdgesPoly_le n

/-- The 4-vertex claw graph $K_{1,3}$ on `Fin 4` with center `0` adjacent to `1, 2, 3`. -/
@[expose]
def clawGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨hx, hne⟩ | ⟨hx, hne⟩ <;> exact hne hx⟩

/-- Definitional unfolding lemma for `clawGraph`. -/
theorem clawGraph_def :
    clawGraph =
      { Adj := fun u v : Fin 4 ↦ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
        symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
        loopless := ⟨fun _ h ↦ by rcases h with ⟨hx, hne⟩ | ⟨hx, hne⟩ <;> exact hne hx⟩ } :=
  rfl

@[simp, grind =]
theorem clawGraph_adj (u v : Fin 4) :
    clawGraph.Adj u v ↔ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) := Iff.rfl

/-- Decidable adjacency instance for `clawGraph`. -/
instance instDecidableRelClawGraphAdj : DecidableRel clawGraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (clawGraph_adj u v)

private lemma cliquePoly_pathGraph_four :
    cliquePoly (pathGraph 4) = 1 + 4 * Polynomial.X + 3 * Polynomial.X ^ 2 := by
  classical
  rw [cliquePoly_eq_one_add_sum, Fintype.card_fin]
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hc : ∀ k, (cliquePoly (pathGraph 4)).coeff k =
      ((Finset.univ.filter
        (fun A : Finset (Fin 4) ↦ (pathGraph 4).IsNClique k A)).card : ℤ) :=
    fun k ↦ by
      rw [cliquePoly_coeff, ← Fintype.card_eq_nat_card, Fintype.card_subtype]
  rw [hc 1, hc 2, hc 3, hc 4]
  have h1 : (Finset.univ.filter (fun A : Finset (Fin 4) ↦
      (pathGraph 4).IsNClique 1 A)).card = 4 := by decide
  have h2 : (Finset.univ.filter (fun A : Finset (Fin 4) ↦
      (pathGraph 4).IsNClique 2 A)).card = 3 := by decide
  have h3 : (Finset.univ.filter (fun A : Finset (Fin 4) ↦
      (pathGraph 4).IsNClique 3 A)).card = 0 := by decide
  have h4 : (Finset.univ.filter (fun A : Finset (Fin 4) ↦
      (pathGraph 4).IsNClique 4 A)).card = 0 := by decide
  rw [h1, h2, h3, h4]
  norm_num
  ring

private lemma cliquePoly_clawGraph :
    cliquePoly clawGraph = 1 + 4 * Polynomial.X + 3 * Polynomial.X ^ 2 := by
  classical
  rw [cliquePoly_eq_one_add_sum, Fintype.card_fin]
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hc : ∀ k, (cliquePoly clawGraph).coeff k =
      ((Finset.univ.filter
        (fun A : Finset (Fin 4) ↦ clawGraph.IsNClique k A)).card : ℤ) :=
    fun k ↦ by
      rw [cliquePoly_coeff, ← Fintype.card_eq_nat_card, Fintype.card_subtype]
  rw [hc 1, hc 2, hc 3, hc 4]
  have h1 : (Finset.univ.filter (fun A : Finset (Fin 4) ↦
      clawGraph.IsNClique 1 A)).card = 4 := by decide
  have h2 : (Finset.univ.filter (fun A : Finset (Fin 4) ↦
      clawGraph.IsNClique 2 A)).card = 3 := by decide
  have h3 : (Finset.univ.filter (fun A : Finset (Fin 4) ↦
      clawGraph.IsNClique 3 A)).card = 0 := by decide
  have h4 : (Finset.univ.filter (fun A : Finset (Fin 4) ↦
      clawGraph.IsNClique 4 A)).card = 0 := by decide
  rw [h1, h2, h3, h4]
  norm_num
  ring

private lemma not_iso_pathGraph_four_clawGraph : ¬ Nonempty (pathGraph 4 ≃g clawGraph) := by
  rintro ⟨e⟩
  have hdeg : (pathGraph 4).degree (e.symm 0) = clawGraph.degree 0 := by simp
  have h0 : clawGraph.degree 0 = 3 := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    decide
  have hall : ∀ u : Fin 4, (pathGraph 4).degree u ≤ 2 := fun u ↦ by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    fin_cases u <;> decide
  have hle := hall (e.symm 0)
  omega

/-- Concrete non-isomorphic `numEdgesPoly`-mates on `Fin 4`: `pathGraph 4` ($P_4$) and
`clawGraph` ($K_{1,3}$) both have `3` edges (`numEdgesPoly = X³`) while being non-isomorphic. -/
theorem isPMate_numEdgesPoly_fin_four :
    IsPMate (fun {n} (G : SimpleGraph (Fin n)) ↦ numEdgesPoly G) (pathGraph 4) clawGraph := by
  refine ⟨?_, not_iso_pathGraph_four_clawGraph⟩
  dsimp only
  rw [numEdgesPoly_eq_X_pow_card_edgeFinset, numEdgesPoly_eq_X_pow_card_edgeFinset]
  have h1 : (pathGraph 4).edgeFinset.card = 3 := by decide
  have h2 : clawGraph.edgeFinset.card = 3 := by decide
  rw [h1, h2]

/-- Concrete non-isomorphic `cliquePoly`-mates on `Fin 4`: `pathGraph 4` ($P_4$) and
`clawGraph` ($K_{1,3}$) both have clique polynomial $1 + 4X + 3X^2$ while being non-isomorphic. -/
theorem isPMate_cliquePoly_fin_four :
    IsPMate (fun {n} (G : SimpleGraph (Fin n)) ↦ cliquePoly G) (pathGraph 4) clawGraph :=
  ⟨cliquePoly_pathGraph_four.trans cliquePoly_clawGraph.symm, not_iso_pathGraph_four_clawGraph⟩

/-- Concrete non-isomorphic `indepPoly`-mates on `Fin 4`: `(pathGraph 4)ᶜ` and `clawGraphᶜ`
both have independence polynomial $1 + 4X + 3X^2$ while being non-isomorphic. -/
theorem isPMate_indepPoly_fin_four :
    IsPMate (fun {n} (G : SimpleGraph (Fin n)) ↦ indepPoly G) (pathGraph 4)ᶜ clawGraphᶜ := by
  rw [isPMate_iff, indepPoly_eq_cliquePoly_compl, indepPoly_eq_cliquePoly_compl, compl_compl,
    compl_compl]
  refine ⟨cliquePoly_pathGraph_four.trans cliquePoly_clawGraph.symm, fun ⟨e⟩ ↦ ?_⟩
  have e' : pathGraph 4 ≃g clawGraph := by simpa only [compl_compl] using e.compl
  exact not_iso_pathGraph_four_clawGraph ⟨e'⟩

end ConcreteWitnesses

end Papers.arxiv_1810_13300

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

public import Papers.arxiv_1810_04117.Parameters

/-!
# Suffix Minima and Concatenation Observations (`arXiv:1810.04117`, Section 3.4)

Formalizes Proposition 7 (`sixsteps.tex`, lines 2269–2287):
telescoping LR variation sums (`lrParam_eq_sum_lrDelta`), cumulative and per-step suffix ordinate
and abscissa lower bounds (`prop_observations_y_min`, `prop_observations_x_min`), and the forward
concatenation property (`prop_observations_concat`).

## Main declarations

- `lrParam_eq_sum_lrDelta`: telescoping sum decomposition
  $q_{\mathrm{LR}, i}^{(w)} = \sum_{t < i} \Delta_{t \to t+1}^{(w)} q$.
- `prop_observations_y_min`: cumulative lower bound $\bar s_{\mathrm{LR}, i}^{(w)} \le \bar y_j$ on
  suffix ordinates together with exact `(T2)` ($p - q > 0$) and `(T3)` ($p - m - 1 - \ell$)
  increments.
- `prop_observations_x_min`: cumulative lower bound $\bar r_{\mathrm{LR}, i}^{(w)} \le \bar x_j$ on
  suffix abscissas together with the exact `(T7)` ($+1$) characterization.
- `prop_observations_concat`: concatenation compatibility $\Phi_p(w_1 w_2) = \Phi_p(w_1)\Phi_p(w_2)$
  when $w_1, w_2 \in \mathcal{L}_p$.

## Source correspondence

- `sixsteps.tex`, Section 3.4 (lines 2268–2287): Proposition 7.
-/

@[expose] public section

namespace Papers.arxiv_1810_04117

private lemma lrDelta_sBar_nonneg {p : ℕ} (w : List (LukasiewiczStep p)) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ w.length)
    {wBarᵢ : List (PTandemStep p)} {Hᵢ : List (StackLetter p)} {vᵢ : ℕ}
    {wBarⱼ : List (PTandemStep p)} {Hⱼ : List (StackLetter p)} {vⱼ : ℕ}
    (htrᵢ : lrTrace w i = some (wBarᵢ, Hᵢ, vᵢ)) (htrⱼ : lrTrace w j = some (wBarⱼ, Hⱼ, vⱼ)) :
    (wordDisp PTandemStep.toVec wBarᵢ).2 - (vᵢ : ℤ) ≤
      (wordDisp PTandemStep.toVec wBarⱼ).2 - (vⱼ : ℤ) := by
  induction hij generalizing wBarⱼ Hⱼ vⱼ with
  | refl =>
    rw [htrᵢ] at htrⱼ; simp only [Option.some.injEq, Prod.mk.injEq] at htrⱼ
    rcases htrⱼ with ⟨rfl, rfl, rfl⟩; exact le_rfl
  | @step m _ ih =>
    obtain ⟨wBarₘ, Hₘ, vₘ, aBar, htrₘ, hstep, hcat⟩ := lrTrace_step w hj htrⱼ
    have hih := ih (Nat.le_of_lt hj) htrₘ
    let tau : TransitionInstance p := ⟨w[m], Hₘ, vₘ, Hⱼ, vⱼ, aBar, hstep⟩
    have hsbar := (prop_inequalities tau).2.2.2.2.2.2.2.1
    rw [delta_paramSBar] at hsbar
    dsimp only [tau] at hsbar
    rw [hcat, wordDisp_append]; simp only [wordDisp_cons, wordDisp_nil, add_zero]; omega

private lemma lrDelta_rBar_nonneg {p : ℕ} (w : List (LukasiewiczStep p)) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ w.length)
    {wBarᵢ : List (PTandemStep p)} {Hᵢ : List (StackLetter p)} {vᵢ : ℕ}
    {wBarⱼ : List (PTandemStep p)} {Hⱼ : List (StackLetter p)} {vⱼ : ℕ}
    (htrᵢ : lrTrace w i = some (wBarᵢ, Hᵢ, vᵢ)) (htrⱼ : lrTrace w j = some (wBarⱼ, Hⱼ, vⱼ)) :
    (wordDisp PTandemStep.toVec wBarᵢ).1 - (wtM Hᵢ : ℤ) ≤
      (wordDisp PTandemStep.toVec wBarⱼ).1 - (wtM Hⱼ : ℤ) := by
  induction hij generalizing wBarⱼ Hⱼ vⱼ with
  | refl =>
    rw [htrᵢ] at htrⱼ; simp only [Option.some.injEq, Prod.mk.injEq] at htrⱼ
    rcases htrⱼ with ⟨rfl, rfl, rfl⟩; exact le_rfl
  | @step m _ ih =>
    obtain ⟨wBarₘ, Hₘ, vₘ, aBar, htrₘ, hstep, hcat⟩ := lrTrace_step w hj htrⱼ
    have hih := ih (Nat.le_of_lt hj) htrₘ
    let tau : TransitionInstance p := ⟨w[m], Hₘ, vₘ, Hⱼ, vⱼ, aBar, hstep⟩
    have hrbar := (prop_inequalities tau).2.2.2.2.2.2.1
    rw [delta_paramRBar] at hrbar
    dsimp only [tau] at hrbar
    rw [hcat, wordDisp_append]; simp only [wordDisp_cons, wordDisp_nil, add_zero]; omega

/-- Any valid LR prefix parameter value $q_{\mathrm{LR}, i}^{(w)}$ equals the telescoping sum
$\sum_{t < i} \Delta_{t \to t+1}^{(w)} q$, with every step difference defined. -/
theorem lrParam_eq_sum_lrDelta {p : ℕ} (q : WalkParam p) (w : List (LukasiewiczStep p))
    {i : ℕ} (hi : i ≤ w.length) {wBarᵢ : List (PTandemStep p)} {Hᵢ : List (StackLetter p)}
    {vᵢ : ℕ} (htr : lrTrace w i = some (wBarᵢ, Hᵢ, vᵢ)) :
    ∃ qi, lrParam q w i = some qi ∧
      (∀ t < i, (lrDelta q w t (t + 1)).isSome) ∧
      qi = ∑ t ∈ Finset.range i, (lrDelta q w t (t + 1)).getD 0 := by
  induction i generalizing wBarᵢ Hᵢ vᵢ with
  | zero =>
    simp only [lrTrace_zero, Option.some.injEq, Prod.mk.injEq] at htr
    rcases htr with ⟨rfl, rfl, rfl⟩
    exact ⟨0, by rw [lrParam_def]; simp, fun _ h => absurd h (Nat.not_lt_zero _), by simp⟩
  | succ i ih =>
    have hi' : i < w.length := hi
    obtain ⟨wBar₀, H₀, v₀, aBar, htr₀, _, _⟩ := lrTrace_step w hi' htr
    obtain ⟨qi₀, hp₀, hsome₀, hsum₀⟩ := ih hi'.le htr₀
    let qi₁ := q.evalAlpha (w.take (i + 1)) + q.evalAlphaBar wBarᵢ +
      q.evalSigma1 Hᵢ + q.evalSigma2 vᵢ
    have hp₁ : lrParam q w (i + 1) = some qi₁ := by
      rw [lrParam_def, htr]; simp [qi₁]
    have hdel : lrDelta q w i (i + 1) = some (qi₁ - qi₀) := by
      rw [lrDelta_def, hp₁, hp₀]
    refine ⟨qi₁, hp₁, fun t ht => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht' | rfl
      · exact hsome₀ t ht'
      · simp [hdel]
    · rw [Finset.sum_range_succ, ← hsum₀, hdel, Option.getD_some]; ring

/-- **Proposition 7 (item 1, line 2271)**:
For `i ≤ j ≤ w.length`, the cumulative excess `sᵢ = ȳᵢ - vᵢ = ∑ t < i, Δ_t s̄`
(`lrParam (paramSBar p) w i`) is a nonnegative lower bound on every suffix ordinate `ȳⱼ` (and
`ȳⱼ - ȳᵢ ≥ vⱼ - vᵢ`). Across each step `(k, k + 1)` with `i ≤ k < j`, `s_step = Δ_k s̄ ≥ 0`
increases this suffix `y`-minimum lower bound by `p - w[k].1 > 0` for `(T2)`,
`p - a.m - 1 - a.l` (`> 0` iff `p - a.m - 1 > a.l`) for `(T3)`, and `0` otherwise. -/
theorem prop_observations_y_min {p : ℕ} (w : List (LukasiewiczStep p))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.length)
    {wBarᵢ : List (PTandemStep p)} {Hᵢ : List (StackLetter p)} {vᵢ : ℕ}
    {wBarⱼ : List (PTandemStep p)} {Hⱼ : List (StackLetter p)} {vⱼ : ℕ}
    (htrᵢ : lrTrace w i = some (wBarᵢ, Hᵢ, vᵢ)) (htrⱼ : lrTrace w j = some (wBarⱼ, Hⱼ, vⱼ)) :
    let sᵢ : ℤ := (wordDisp PTandemStep.toVec wBarᵢ).2 - (vᵢ : ℤ)
    lrParam (paramSBar p) w i = some sᵢ ∧
    (∀ t < i, (lrDelta (paramSBar p) w t (t + 1)).isSome) ∧
    sᵢ = ∑ t ∈ Finset.range i, (lrDelta (paramSBar p) w t (t + 1)).getD 0 ∧
    0 ≤ sᵢ ∧
    sᵢ ≤ (wordDisp PTandemStep.toVec wBarⱼ).2 ∧
    (wordDisp PTandemStep.toVec wBarⱼ).2 - (wordDisp PTandemStep.toVec wBarᵢ).2 ≥
      ((vⱼ : ℤ) - (vᵢ : ℤ)) ∧
    (∀ k (hk : k < w.length), i ≤ k → k < j →
      ∀ {wBarₖ : List (PTandemStep p)} {Hₖ : List (StackLetter p)} {vₖ : ℕ}
        {Hₖ₁ : List (StackLetter p)} {vₖ₁ : ℕ} {aBar : PTandemStep p},
        lrTrace w k = some (wBarₖ, Hₖ, vₖ) →
        lrStep w[k] Hₖ vₖ = some (Hₖ₁, vₖ₁, aBar) →
        lrTrace w (k + 1) = some (wBarₖ ++ [aBar], Hₖ₁, vₖ₁) →
        let sₖ := (wordDisp PTandemStep.toVec wBarₖ).2 - (vₖ : ℤ)
        let s_step := ((wordDisp PTandemStep.toVec [aBar]).2 - ((vₖ₁ : ℤ) - (vₖ : ℤ)))
        0 ≤ s_step ∧
          (lrStepTag w[k] Hₖ vₖ = .t2 → s_step = (p : ℤ) - w[k].1 ∧ 0 < s_step) ∧
          (lrStepTag w[k] Hₖ vₖ = .t3 →
            ∃ a H', Hₖ = a :: H' ∧ s_step = (p : ℤ) - (a.m : ℤ) - 1 - (a.l : ℤ) ∧
              (a.l + a.m < p - 1 → 0 < s_step)) ∧
          (0 < s_step ↔ lrStepTag w[k] Hₖ vₖ = .t2 ∨
            ∃ a H', lrStepTag w[k] Hₖ vₖ = .t3 ∧ Hₖ = a :: H' ∧ a.l + a.m < p - 1) ∧
          sₖ + s_step ≤ (wordDisp PTandemStep.toVec wBarⱼ).2 ∧
          (wordDisp PTandemStep.toVec wBarⱼ).2 - (wordDisp PTandemStep.toVec wBarᵢ).2 ≥
            s_step + ((vⱼ : ℤ) - (vᵢ : ℤ))) := by
  have hps := lrParam_paramSBar w htrᵢ
  obtain ⟨qi, hp_eq, hsome, hsum⟩ := lrParam_eq_sum_lrDelta (paramSBar p) w (by omega) htrᵢ
  rw [hps, Option.some.injEq] at hp_eq; subst hp_eq
  have hs0 := lrDelta_sBar_nonneg w (Nat.zero_le i) (by omega) rfl htrᵢ
  have hs_full := lrDelta_sBar_nonneg w hij hj htrᵢ htrⱼ
  simp only [wordDisp_nil, Nat.cast_zero, sub_zero] at hs0
  refine ⟨hps, hsome, hsum, hs0, by omega, by omega, fun k hk hik hkj wBarₖ Hₖ vₖ Hₖ₁ vₖ₁ aBar
      htrk hstep htrk1 => ?_⟩
  let tau : TransitionInstance p := ⟨w[k], Hₖ, vₖ, Hₖ₁, vₖ₁, aBar, hstep⟩
  have hfig := fig_variations_gen_p tau
  have hineq := prop_inequalities tau
  have hds := hineq.2.2.2.2.2.2.2.1
  have hs_eq : tau.delta (paramSBar p) =
      (wordDisp PTandemStep.toVec [aBar]).2 - ((vₖ₁ : ℤ) - (vₖ : ℤ)) := by
    rw [delta_paramSBar]; dsimp only [tau]; simp [wordDisp_cons, wordDisp_nil]
  have hlt_iff : 0 < tau.delta (paramSBar p) ↔ tau.delta (paramYBar p) > tau.delta (paramV p) := by
    have := hineq.2.2.2.2.2.1; omega
  have hs1 := lrDelta_sBar_nonneg w hik (by omega) htrᵢ htrk
  have hs2 := lrDelta_sBar_nonneg w (Nat.succ_le_of_lt hkj) hj htrk1 htrⱼ
  rw [wordDisp_append] at hs2
  simp only [wordDisp_cons, wordDisp_nil, add_zero] at hs2
  refine ⟨by omega, fun ht2 => ?_, fun ht3 => ?_, ?_, ?_, ?_⟩
  · obtain ⟨_, hqp, hd⟩ := hfig.2.2.1 ht2
    simp only [Prod.mk.injEq] at hd
    have h11 := hd.2.2.2.2.2.2.2.2.2.2
    dsimp only [tau] at h11 hs_eq hqp; omega
  · obtain ⟨a, H', hL, hle, hd⟩ := hfig.2.2.2.1 ht3
    simp only [Prod.mk.injEq] at hd
    have h11 := hd.2.2.2.2.2.2.2.2.2.2
    dsimp only [tau] at h11 hs_eq hL hle
    exact ⟨a, H', hL, by omega, fun ha => by omega⟩
  · have hstrict := hineq.2.2.2.2.2.2.2.2.2.2.1
    rw [TransitionInstance.tag_def] at hstrict
    dsimp only [tau] at hstrict
    rw [← hs_eq]
    exact hlt_iff.trans hstrict
  · simp only [wordDisp_cons, wordDisp_nil, add_zero]; omega
  · simp only [wordDisp_cons, wordDisp_nil, add_zero]; omega

/-- **Proposition 7 (item 2, line 2272)**:
For `i ≤ j ≤ w.length`, the cumulative excess `rᵢ = x̄ᵢ - wtₘ(Hᵢ) = ∑ t < i, Δ_t r̄`
(`lrParam (paramRBar p) w i`) is a nonnegative lower bound on every suffix abscissa `x̄ⱼ` (and
`x̄ⱼ - x̄ᵢ ≥ wtₘ(Hⱼ) - wtₘ(Hᵢ)`). Across each step `(k, k + 1)` with `i ≤ k < j`,
`r_step = Δ_k r̄` equals `1` iff `(T7)` occurs and `0` otherwise, increasing the suffix
`x`-minimum lower bound by `1` at each `(T7)` step. -/
theorem prop_observations_x_min {p : ℕ} (w : List (LukasiewiczStep p))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.length)
    {wBarᵢ : List (PTandemStep p)} {Hᵢ : List (StackLetter p)} {vᵢ : ℕ}
    {wBarⱼ : List (PTandemStep p)} {Hⱼ : List (StackLetter p)} {vⱼ : ℕ}
    (htrᵢ : lrTrace w i = some (wBarᵢ, Hᵢ, vᵢ)) (htrⱼ : lrTrace w j = some (wBarⱼ, Hⱼ, vⱼ)) :
    let rᵢ : ℤ := (wordDisp PTandemStep.toVec wBarᵢ).1 - (wtM Hᵢ : ℤ)
    lrParam (paramRBar p) w i = some rᵢ ∧
    (∀ t < i, (lrDelta (paramRBar p) w t (t + 1)).isSome) ∧
    rᵢ = ∑ t ∈ Finset.range i, (lrDelta (paramRBar p) w t (t + 1)).getD 0 ∧
    0 ≤ rᵢ ∧
    rᵢ ≤ (wordDisp PTandemStep.toVec wBarⱼ).1 ∧
    (wordDisp PTandemStep.toVec wBarⱼ).1 - (wordDisp PTandemStep.toVec wBarᵢ).1 ≥
      ((wtM Hⱼ : ℤ) - (wtM Hᵢ : ℤ)) ∧
    (∀ k (hk : k < w.length), i ≤ k → k < j →
      ∀ {wBarₖ : List (PTandemStep p)} {Hₖ : List (StackLetter p)} {vₖ : ℕ}
        {Hₖ₁ : List (StackLetter p)} {vₖ₁ : ℕ} {aBar : PTandemStep p},
        lrTrace w k = some (wBarₖ, Hₖ, vₖ) →
        lrStep w[k] Hₖ vₖ = some (Hₖ₁, vₖ₁, aBar) →
        lrTrace w (k + 1) = some (wBarₖ ++ [aBar], Hₖ₁, vₖ₁) →
        let rₖ := (wordDisp PTandemStep.toVec wBarₖ).1 - (wtM Hₖ : ℤ)
        let r_step := ((wordDisp PTandemStep.toVec [aBar]).1 - ((wtM Hₖ₁ : ℤ) - (wtM Hₖ : ℤ)))
        0 ≤ r_step ∧
          (lrStepTag w[k] Hₖ vₖ = .t7 ↔ r_step = 1) ∧
          (lrStepTag w[k] Hₖ vₖ ≠ .t7 → r_step = 0) ∧
          rₖ + r_step ≤ (wordDisp PTandemStep.toVec wBarⱼ).1 ∧
          (wordDisp PTandemStep.toVec wBarⱼ).1 - (wordDisp PTandemStep.toVec wBarᵢ).1 ≥
            r_step + ((wtM Hⱼ : ℤ) - (wtM Hᵢ : ℤ))) := by
  have hpr := lrParam_paramRBar w htrᵢ
  obtain ⟨qi, hp_eq, hsome, hsum⟩ := lrParam_eq_sum_lrDelta (paramRBar p) w (by omega) htrᵢ
  rw [hpr, Option.some.injEq] at hp_eq; subst hp_eq
  have hr0 := lrDelta_rBar_nonneg w (Nat.zero_le i) (by omega) rfl htrᵢ
  have hr_full := lrDelta_rBar_nonneg w hij hj htrᵢ htrⱼ
  simp only [wordDisp_nil, wtM_nil, Nat.cast_zero, sub_zero] at hr0
  refine ⟨hpr, hsome, hsum, hr0, by omega, by omega, fun k hk hik hkj wBarₖ Hₖ vₖ Hₖ₁ vₖ₁ aBar
      htrk hstep htrk1 => ?_⟩
  let tau : TransitionInstance p := ⟨w[k], Hₖ, vₖ, Hₖ₁, vₖ₁, aBar, hstep⟩
  have hfig := fig_variations_gen_p tau
  have hineq := prop_inequalities tau
  have hdr := hineq.2.2.2.2.2.2.1
  have hr_eq : tau.delta (paramRBar p) =
      (wordDisp PTandemStep.toVec [aBar]).1 - ((wtM Hₖ₁ : ℤ) - (wtM Hₖ : ℤ)) := by
    rw [delta_paramRBar]; dsimp only [tau]; simp [wordDisp_cons, wordDisp_nil]
  have hlt_iff : 0 < tau.delta (paramRBar p) ↔ tau.delta (paramXBar p) > tau.delta (paramXi p) := by
    have := hineq.2.2.2.2.1; omega
  have hr1 := lrDelta_rBar_nonneg w hik (by omega) htrᵢ htrk
  have hr2 := lrDelta_rBar_nonneg w (Nat.succ_le_of_lt hkj) hj htrk1 htrⱼ
  rw [wordDisp_append] at hr2
  simp only [wordDisp_cons, wordDisp_nil, add_zero] at hr2
  have ht7_iff : tau.tag = .t7 ↔ tau.delta (paramRBar p) = 1 := by
    constructor
    · intro ht7
      have hd := hfig.2.2.2.2.2.2.2 ht7
      simp only [Prod.mk.injEq] at hd
      exact hd.2.2.2.2.2.2.2.2.2.1
    · intro h1
      exact hineq.2.2.2.2.2.2.2.2.1.mp (hlt_iff.mp (by omega))
  have hnot7 : tau.tag ≠ .t7 → tau.delta (paramRBar p) = 0 := by
    intro hne
    have hle : ¬ 0 < tau.delta (paramRBar p) := fun hgt =>
      hne (hineq.2.2.2.2.2.2.2.2.1.mp (hlt_iff.mp hgt))
    omega
  rw [TransitionInstance.tag_def] at ht7_iff hnot7
  dsimp only [tau] at ht7_iff hnot7 hr_eq hdr
  refine ⟨by omega, ?_, fun hne => by have := hnot7 hne; omega, ?_, ?_⟩
  · constructor
    · intro ht; rw [← hr_eq]; exact ht7_iff.mp ht
    · intro h1; exact ht7_iff.mpr (by omega)
  · simp only [wordDisp_cons, wordDisp_nil, add_zero]; omega
  · simp only [wordDisp_cons, wordDisp_nil, add_zero]; omega

/-- **Proposition 7 (item 3, lines 2273–2274)**:
If a $p$-Łukasiewicz walk `w = w₁ ++ w₂` factors into two $p$-Łukasiewicz walks `w₁` and `w₂`,
then $\Phi_p(w_1 w_2)$ is the concatenation of $\Phi_p(w_1)$ and $\Phi_p(w_2)$. -/
theorem prop_observations_concat {p : ℕ} {w₁ w₂ : List (LukasiewiczStep p)}
    (hw₁ : IsLukasiewiczWord w₁) (hw₂ : IsLukasiewiczWord w₂) :
    ∃ wBar₁ wBar₂,
      phiP w₁ = some wBar₁ ∧
      phiP w₂ = some wBar₂ ∧
      phiP (w₁ ++ w₂) = some (wBar₁ ++ wBar₂) := by
  obtain ⟨wBar₁, hrun₁, _⟩ := phiP_of_isLukasiewiczWord hw₁
  obtain ⟨wBar₂, hrun₂, _⟩ := phiP_of_isLukasiewiczWord hw₂
  refine ⟨wBar₁, wBar₂, phiP_eq_some_of_lrRunFrom hrun₁, phiP_eq_some_of_lrRunFrom hrun₂, ?_⟩
  rw [phiP_def, lrRunFrom_append, hrun₁]
  simp only [Option.bind_some]
  rw [hrun₂]
  simp

end Papers.arxiv_1810_04117

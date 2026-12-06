module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaobing Sheng, "Quasi-isometric embeddings
   from the generalised Thompson's group $T_n$ to $T$", arXiv:1803.00866v1,
   https://arxiv.org/abs/1803.00866, DOI: https://doi.org/10.3836/tjm/1502179371. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1803_00866.Defs

/-!
# $\mathbf{pcq}$ Factorization and Word-Metric Estimates in $T_n$ and $F_n$

Formalization of §3.3 of Xiaobing Sheng's paper (`arXiv:1803.00866v1`) under standard Lean axioms:

1. **Definition 3.1 ($\mathbf{pcq}$ factorization)**: `IsPCQFactorization`,
   `isPCQFactorization_def`, `def_3_1_exists_pcq`, `def_3_1_pcq_swap_note`,
   `isPCQFactorization_succ`, `def_3_1_pcq_fn_torsion_zero`, and `exists_pcq_of_mem_range_fnInclTn`.
2. **Proposition 3.4.1**: `prop_3_4_1_cGen_pow_wordLen_lt` and
   `prop_3_4_1_cGen_pow_wordLen_lt'`, bounding the word length of cyclic powers `cGen n k ^ ℓ`
   in `TnGroup n` by `< 3 * k + n`.
3. **Theorem 3.5**: `theorem_3_5_wordLen_le_nine_mul_caretCount_add` and
   `theorem_3_5_wordLen_bounds`, establishing the bi-Lipschitz equivalence between caret count
   `caretCount n ω` and finite-generating-set word length `wordLenTn n ω` on `TnGroup n`.
4. **Lemma 3.6 (boundary counterexample at `ω = 1` + sharp repair)**:
   `lemma_3_6_counterexample_one` (refuting the unguarded lower/upper word-length comparison at
   `ω = 1`) and `lemma_3_6_repaired` (proving the sharp repaired inequalities for all `ω ≠ 1`).
-/

public section

namespace Papers.arxiv_1803_00866

open MulOpposite (op unop op_unop)

private lemma op_reverse_map_xGen (n : ℕ) [NeZero n] [Nontrivial (Fin n)] (L : List ℕ) :
    op ((L.reverse.map (ThompsonGroupVn.xGen (Fin n))).prod) = (L.map (xGen n)).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, MulOpposite.op_mul, ih, xGen_eq_op]

/-! ### 1. Definition 3.1 ($\mathbf{pcq}$ factorization) -/

/-- **Definition 3.1** (`def3.7`, `paper00.tex:789-818`, $\mathbf{pcq}$ factorization):
`IsPCQFactorization n ω k ℓ Lp Lq` holds when `k = caretCount n ω`, `0 ≤ ℓ < k * (n - 1) + 1`,
`Lp` and `Lq` are nondecreasing lists of length `≤ k` with all entries `< (k - 1) * (n - 1)`, and
`ω` factors in right-action diagrammatic order as
`(fnInclTn n (Lp.map (xGen n)).prod) * (op (ThompsonGroupVn.allRightCyclicLeft (Fin n) k)) ^ ℓ *
(fnInclTn n (Lq.map (xGen n)).prod)⁻¹`. -/
def IsPCQFactorization (n : ℕ) [NeZero n] (ω : TnGroup n) (k ℓ : ℕ) (Lp Lq : List ℕ) : Prop :=
  k = caretCount n ω ∧
  ℓ < k * (n - 1) + 1 ∧
  (Lp.Pairwise (· ≤ ·) ∧ Lp.length ≤ k ∧ (∀ i ∈ Lp, i < (k - 1) * (n - 1))) ∧
  (Lq.Pairwise (· ≤ ·) ∧ Lq.length ≤ k ∧ (∀ j ∈ Lq, j < (k - 1) * (n - 1))) ∧
  ω = (fnInclTn n (Lp.map (xGen n)).prod) *
      (op (ThompsonGroupVn.allRightCyclicLeft (Fin n) k)) ^ ℓ *
      (fnInclTn n (Lq.map (xGen n)).prod)⁻¹

/-- Definitional expansion of `IsPCQFactorization`. -/
theorem isPCQFactorization_def (n : ℕ) [NeZero n] (ω : TnGroup n) (k ℓ : ℕ) (Lp Lq : List ℕ) :
    IsPCQFactorization n ω k ℓ Lp Lq =
      (k = caretCount n ω ∧
      ℓ < k * (n - 1) + 1 ∧
      (Lp.Pairwise (· ≤ ·) ∧ Lp.length ≤ k ∧ (∀ i ∈ Lp, i < (k - 1) * (n - 1))) ∧
      (Lq.Pairwise (· ≤ ·) ∧ Lq.length ≤ k ∧ (∀ j ∈ Lq, j < (k - 1) * (n - 1))) ∧
      ω = (fnInclTn n (Lp.map (xGen n)).prod) *
          (op (ThompsonGroupVn.allRightCyclicLeft (Fin n) k)) ^ ℓ *
          (fnInclTn n (Lq.map (xGen n)).prod)⁻¹) := by rfl

/-- **Existence of $\mathbf{pcq}$ factorization** (Definition 3.1, `def3.7`,
`paper00.tex:789-818`): every `ω : TnGroup n` (`2 ≤ n`) admits a $\mathbf{pcq}$ factorization. -/
theorem def_3_1_exists_pcq (n : ℕ) (hn : 2 ≤ n) [NeZero n] (ω : TnGroup n) :
    ∃ k ℓ Lp Lq, IsPCQFactorization n ω k ℓ Lp Lq := by
  let _ := nontrivial_fin_of_two_le hn
  obtain ⟨ℓ, Lp, Lq, hℓ, hLp_pw, hLp_len, hLp_bd, hLq_pw, hLq_len, hLq_bd, hω⟩ :=
    ThompsonGroupVn.exists_pcq_factorization (Fin n) ω.unop
  rw [← caretCount_def] at hℓ hLp_len hLp_bd hLq_len hLq_bd hω
  rw [Fintype.card_fin] at hℓ hLp_bd hLq_bd
  have hω_op := congrArg op hω
  rw [op_unop, MulOpposite.op_mul, MulOpposite.op_mul, MulOpposite.op_pow, MulOpposite.op_inv,
    ← mul_assoc, ← fnInclTn_op, ← fnInclTn_op, op_reverse_map_xGen, op_reverse_map_xGen] at hω_op
  exact ⟨caretCount n ω, ℓ, Lp, Lq, rfl, hℓ, ⟨hLp_pw, hLp_len, hLp_bd⟩,
    ⟨hLq_pw, hLq_len, hLq_bd⟩, hω_op⟩

/-- **Index and tree-pair order note for Definition 3.1**: when `k = k' + 1`, the $k$-caret cyclic
factor `op (ThompsonGroupVn.allRightCyclicLeft (Fin n) (k' + 1))` equals `cGen n k'`
(reconciling the $k$-caret subscript `c_k` in `paper00.tex:805` with the `(k - 1)`-indexed family
`c_{k-1}` in `paper00.tex:650, 845`; moreover, in `paper00.tex:802, 813`, the prose swaps
`(\mathcal{R}, \mathcal{T}_+)` and `(\mathcal{T}_-, \mathcal{R})` relative to Figure 13 and the
right-action product `p * c * q`). -/
theorem def_3_1_pcq_swap_note (n : ℕ) [NeZero n] (k' : ℕ) :
    op (ThompsonGroupVn.allRightCyclicLeft (Fin n) (k' + 1)) = cGen n k' := by
  rw [cGen_def, ThompsonGroupVn.cGen_def]

/-- Rewriting the cyclic factor of `IsPCQFactorization` via `cGen n k'` when `k = k' + 1`. -/
theorem isPCQFactorization_succ (n : ℕ) [NeZero n] (ω : TnGroup n) (k' ℓ : ℕ)
    (Lp Lq : List ℕ) (h : IsPCQFactorization n ω (k' + 1) ℓ Lp Lq) :
    ω = (fnInclTn n (Lp.map (xGen n)).prod) * (cGen n k') ^ ℓ *
      (fnInclTn n (Lq.map (xGen n)).prod)⁻¹ := by
  rw [← def_3_1_pcq_swap_note n k']
  exact h.2.2.2.2

/-- **Vanishing torsion exponent for $F_n \subset T_n$ (`paper00.tex:826-827`)**:
for any `ω ∈ Set.range (fnInclTn n)` (`2 ≤ n`), the torsion exponent `ℓ` in any
`IsPCQFactorization n ω k ℓ Lp Lq` is `0`. -/
theorem def_3_1_pcq_fn_torsion_zero (n : ℕ) (hn : 2 ≤ n) [NeZero n] {ω : TnGroup n}
    (hω : ω ∈ Set.range (fnInclTn n)) {k ℓ : ℕ} {Lp Lq : List ℕ}
    (h : IsPCQFactorization n ω k ℓ Lp Lq) : ℓ = 0 := by
  let _ := nontrivial_fin_of_two_le hn
  obtain ⟨g, rfl⟩ := hω
  rcases h with ⟨-, hℓ, -, -, hfac⟩
  cases k with
  | zero => simp only [zero_mul, zero_add] at hℓ; omega
  | succ k' =>
    let p : FnGroup n := (Lp.map (xGen n)).prod
    let q : FnGroup n := (Lq.map (xGen n)).prod
    have hcyc_eq : op (ThompsonGroupVn.cGen (Fin n) k' ^ ℓ) = fnInclTn n (p⁻¹ * g * q) := by
      rw [MulOpposite.op_pow, ThompsonGroupVn.cGen_def]
      calc (op (ThompsonGroupVn.allRightCyclicLeft (Fin n) (k' + 1))) ^ ℓ
          = (fnInclTn n p)⁻¹ *
              (fnInclTn n p * (op (ThompsonGroupVn.allRightCyclicLeft (Fin n) (k' + 1))) ^ ℓ *
                (fnInclTn n q)⁻¹) * fnInclTn n q := by group
        _ = (fnInclTn n p)⁻¹ * fnInclTn n g * fnInclTn n q := by rw [← hfac]
        _ = fnInclTn n (p⁻¹ * g * q) := by rw [map_mul, map_mul, map_inv]
    have hmemF : ((ThompsonGroupVn.cGen (Fin n) k' ^ ℓ :
        ThompsonGroupVn.thompsonTn (Fin n)) : ThompsonGroupVn (Fin n)) ∈
        ThompsonGroupVn.thompsonFn (Fin n) := by
      rw [← op_unop (p⁻¹ * g * q), fnInclTn_op] at hcyc_eq
      have hincl := MulOpposite.op_injective hcyc_eq
      rw [hincl, Subgroup.coe_inclusion]
      exact (p⁻¹ * g * q).unop.2
    have hfin : IsOfFinOrder ((ThompsonGroupVn.cGen (Fin n) k' ^ ℓ :
        ThompsonGroupVn.thompsonTn (Fin n)) : ThompsonGroupVn (Fin n)) := by
      have hc : IsOfFinOrder (ThompsonGroupVn.cGen (Fin n) k') := by
        rw [ThompsonGroupVn.cGen_def]
        exact ThompsonGroupVn.isOfFinOrder_allRightCyclicLeft (Fin n) (k' + 1)
      exact (ThompsonGroupVn.thompsonTn (Fin n)).subtype.isOfFinOrder hc.pow
    have hpow_one : ThompsonGroupVn.cGen (Fin n) k' ^ ℓ = 1 :=
      Subtype.ext (ThompsonGroupVn.eq_one_of_mem_thompsonFn_of_isOfFinOrder hmemF hfin)
    by_contra hℓ0
    exact ThompsonGroupVn.cGen_pow_ne_one (Fin n) (Nat.pos_of_ne_zero hℓ0)
      (by simpa using hℓ) hpow_one

/-- Every element of `FnGroup n` (`2 ≤ n`) admits a torsion-free `pcq` factorization (`ℓ = 0`). -/
theorem exists_pcq_of_mem_range_fnInclTn (n : ℕ) (hn : 2 ≤ n) [NeZero n] (g : FnGroup n) :
    ∃ k Lp Lq, IsPCQFactorization n (fnInclTn n g) k 0 Lp Lq := by
  obtain ⟨k, ℓ, Lp, Lq, h⟩ := def_3_1_exists_pcq n hn (fnInclTn n g)
  obtain rfl := def_3_1_pcq_fn_torsion_zero n hn ⟨g, rfl⟩ h
  exact ⟨k, Lp, Lq, h⟩

/-! ### 2. Proposition 3.4.1 (Word-length bound for cyclic powers $c_k^\ell$) -/

/-- **Proposition 3.4.1** (`prop351`, `paper00.tex:844-847`): for `2 ≤ n` and
`0 < ℓ < k * (n - 1) + 1`, `wordLenTn n (cGen n k ^ ℓ) < 3 * k + n`. -/
theorem prop_3_4_1_cGen_pow_wordLen_lt (n : ℕ) (hn : 2 ≤ n) [NeZero n] {k ℓ : ℕ}
    (_hℓ0 : 0 < ℓ) (_hℓ : ℓ < k * (n - 1) + 1) :
    wordLenTn n (cGen n k ^ ℓ) < 3 * k + n := by
  let _ := nontrivial_fin_of_two_le hn
  rw [cGen_def, ← MulOpposite.op_pow, wordLenTn_op]
  simpa [Fintype.card_fin] using
    ThompsonGroupVn.wordLength_finiteGenSetTn_cGen_pow_lt (Fin n) k ℓ

/-- **Proposition 3.4.1** (`prop351`, `paper00.tex:844-847`, unconditioned form): for `2 ≤ n`
and all `k ℓ : ℕ`, `wordLenTn n (cGen n k ^ ℓ) < 3 * k + n`. -/
theorem prop_3_4_1_cGen_pow_wordLen_lt' (n : ℕ) (hn : 2 ≤ n) [NeZero n] (k ℓ : ℕ) :
    wordLenTn n (cGen n k ^ ℓ) < 3 * k + n := by
  let _ := nontrivial_fin_of_two_le hn
  rw [cGen_def, ← MulOpposite.op_pow, wordLenTn_op]
  simpa [Fintype.card_fin] using
    ThompsonGroupVn.wordLength_finiteGenSetTn_cGen_pow_lt (Fin n) k ℓ

/-! ### 3. Theorem 3.5 (Bi-Lipschitz word-length bounds in $T_n$) -/

/-- **Sharp linear word-length upper bound in $T_n$**:
`wordLenTn n ω ≤ 9 * caretCount n ω + n` for all `2 ≤ n` and `ω : TnGroup n`. -/
theorem theorem_3_5_wordLen_le_nine_mul_caretCount_add (n : ℕ) (hn : 2 ≤ n) [NeZero n]
    (ω : TnGroup n) : wordLenTn n ω ≤ 9 * caretCount n ω + n := by
  let _ := nontrivial_fin_of_two_le hn
  conv_lhs => rw [← op_unop ω, wordLenTn_op]
  conv_rhs => rw [← op_unop ω, caretCount_op]
  simpa [Fintype.card_fin] using
    ThompsonGroupVn.wordLength_finiteGenSetTn_le_nine_mul_numCarets_add (Fin n) ω.unop

/-- **Theorem 3.5** (`thm5`, `paper00.tex:886-893`): for `2 ≤ n` and every `ω : TnGroup n`,
`caretCount n ω / 3 ≤ wordLenTn n ω ≤ 15 * (n - 1) * caretCount n ω + 3 * n`. -/
theorem theorem_3_5_wordLen_bounds (n : ℕ) (hn : 2 ≤ n) [NeZero n] (ω : TnGroup n) :
    (caretCount n ω : ℝ) / 3 ≤ (wordLenTn n ω : ℝ) ∧
      (wordLenTn n ω : ℝ) ≤ 15 * ((n : ℝ) - 1) * (caretCount n ω : ℝ) + 3 * (n : ℝ) := by
  let _ := nontrivial_fin_of_two_le hn
  have hlb_nat : caretCount n ω ≤ 3 * wordLenTn n ω := by
    conv_lhs => rw [← op_unop ω, caretCount_op]
    conv_rhs => rw [← op_unop ω, wordLenTn_op]
    exact ThompsonGroupVn.numCarets_le_three_mul_wordLength_finiteGenSetTn (Fin n) ω.unop
  have hub_nat : wordLenTn n ω ≤ 15 * (n - 1) * caretCount n ω + 3 * n := by
    conv_lhs => rw [← op_unop ω, wordLenTn_op]
    conv_rhs => rw [← op_unop ω, caretCount_op]
    simpa [Fintype.card_fin] using
      ThompsonGroupVn.wordLength_finiteGenSetTn_le_paper (Fin n) ω.unop
  have hlb : (caretCount n ω : ℝ) ≤ 3 * (wordLenTn n ω : ℝ) := by exact_mod_cast hlb_nat
  have hub : (wordLenTn n ω : ℝ) ≤ ((15 * (n - 1) * caretCount n ω + 3 * n : ℕ) : ℝ) := by
    exact_mod_cast hub_nat
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hub
  exact ⟨by linarith, by linarith⟩

/-! ### 4. Lemma 3.6 (Boundary counterexample at $\omega = 1$ and sharp repair) -/

/-- **Lemma 3.6 — boundary counterexample at `ω = 1`**:
for every `2 ≤ n`, the upper bound in `paper00.tex:987` fails at `ω = 1` because
`wordLenTn n (fnInclTn n 1) = 0 > -1 = 45 * (n - 1) ^ 2 * wordLenFn n 1 - 1`. -/
theorem lemma_3_6_counterexample_one (n : ℕ) (hn : 2 ≤ n) [NeZero n] :
    ¬ ((wordLenFn n (1 : FnGroup n) : ℝ) / (36 * ((n : ℝ) - 1)) ≤
        (wordLenTn n (fnInclTn n 1) : ℝ) ∧
      (wordLenTn n (fnInclTn n 1) : ℝ) ≤
        45 * ((n : ℝ) - 1) ^ 2 * (wordLenFn n (1 : FnGroup n) : ℝ) - 1) := by
  let _ := nontrivial_fin_of_two_le hn
  have hF : wordLenFn n (1 : FnGroup n) = 0 := by
    rw [← MulOpposite.op_one, wordLenFn_op, Group.wordLength_one]
  have hT : wordLenTn n (fnInclTn n (1 : FnGroup n)) = 0 := by
    rw [map_one, ← MulOpposite.op_one, wordLenTn_op, Group.wordLength_one]
  rintro ⟨_, h2⟩
  rw [hF, hT] at h2
  norm_num at h2

/-- **Lemma 3.6** (`lem3.10`, `paper00.tex:980-994`, sharp repair for `ω ≠ 1`):
for every `2 ≤ n` and every nontrivial `ω : FnGroup n` (`ω ≠ 1`),
`wordLenFn n ω / (36 * (n - 1)) ≤ wordLenTn n (fnInclTn n ω) ≤
45 * (n - 1) ^ 2 * wordLenFn n ω - 1`. -/
theorem lemma_3_6_repaired (n : ℕ) (hn : 2 ≤ n) [NeZero n] {ω : FnGroup n} (hω : ω ≠ 1) :
    (wordLenFn n ω : ℝ) / (36 * ((n : ℝ) - 1)) ≤ (wordLenTn n (fnInclTn n ω) : ℝ) ∧
      (wordLenTn n (fnInclTn n ω) : ℝ) ≤
        45 * ((n : ℝ) - 1) ^ 2 * (wordLenFn n ω : ℝ) - 1 := by
  let _ := nontrivial_fin_of_two_le hn
  obtain ⟨g, rfl⟩ : ∃ g : ThompsonGroupVn.thompsonFn (Fin n), op g = ω := ⟨ω.unop, op_unop ω⟩
  have hg1 : g ≠ 1 := fun h ↦ hω (by rw [h, MulOpposite.op_one])
  have hwF_pos : 1 ≤ wordLenFn n (op g) := by
    rw [wordLenFn_op]
    have hne : Group.wordLength (ThompsonGroupVn.finiteGenSetFn (Fin n)) g ≠ 0 := fun h0 ↦
      hg1 ((Group.wordLength_eq_zero_iff
        (ThompsonGroupVn.closure_finiteGenSetFn_eq_top (Fin n) ▸ Subgroup.mem_top g)).mp h0)
    exact Nat.pos_of_ne_zero hne
  have hle18 : wordLenFn n (op g) ≤ 18 * wordLenTn n (fnInclTn n (op g)) := by
    rw [wordLenFn_op, fnInclTn_op, wordLenTn_op]
    exact ThompsonGroupVn.wordLength_finiteGenSetFn_le_eighteen_mul_finiteGenSetTn (Fin n) g
  have hle_fn : wordLenTn n (fnInclTn n (op g)) ≤ wordLenFn n (op g) := by
    rw [wordLenFn_op, fnInclTn_op, wordLenTn_op]
    exact ThompsonGroupVn.wordLength_finiteGenSetTn_le_finiteGenSetFn (Fin n) g
  have hwF_real : (1 : ℝ) ≤ (wordLenFn n (op g) : ℝ) := by exact_mod_cast hwF_pos
  have hle18_real : (wordLenFn n (op g) : ℝ) ≤ 18 * (wordLenTn n (fnInclTn n (op g)) : ℝ) := by
    exact_mod_cast hle18
  have hle_fn_real : (wordLenTn n (fnInclTn n (op g)) : ℝ) ≤ (wordLenFn n (op g) : ℝ) := by
    exact_mod_cast hle_fn
  have hwT_nonneg : (0 : ℝ) ≤ (wordLenTn n (fnInclTn n (op g)) : ℝ) := Nat.cast_nonneg _
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  have hm1_sq : (1 : ℝ) ≤ ((n : ℝ) - 1) ^ 2 := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (by linarith)]
    nlinarith
  · nlinarith

/-- Non-vacuity witness for `lemma_3_6_repaired`: `xGen n 0 ≠ 1` for every `2 ≤ n`. -/
theorem xGen_zero_ne_one (n : ℕ) (hn : 2 ≤ n) [NeZero n] : xGen n 0 ≠ 1 := by
  let _ := nontrivial_fin_of_two_le hn
  intro h
  rw [xGen_eq_op, ← MulOpposite.op_one] at h
  exact ThompsonGroupVn.xGen_ne_one (Fin n) 0 (MulOpposite.op_injective h)

end Papers.arxiv_1803_00866

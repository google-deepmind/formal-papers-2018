module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ingo Schoolmann, "On Bohr's theorem for general Dirichlet series", arXiv:1812.04925 (v2),
https://arxiv.org/abs/1812.04925. Original paper copyright (c) 2018 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1812_04925.MontelCompleteness
public import Papers.arxiv_1812_04925.FejerPolynomial

/-!
# Neder's Incompleteness Theorem for $\mathcal{D}_\infty(\lambda)$ (`arXiv:1812.04925v2`)

Formalizes Theorem 5.2 (`main.tex:755–788`): for every frequency $\lambda$, there exists
a strictly increasing sequence $(s_n)$ of natural numbers such that the space
$\mathcal{D}_\infty(\eta)$, where $\eta$ is obtained by ordering
$$\left\{\lambda_n + \frac{j}{s_n}(\lambda_{n+1} - \lambda_n) \;\middle|\;
  n \in \mathbb{N},\; j = 0, \dots, s_n - 1\right\}$$
increasingly, is not a Banach space (fails to be complete).

Following `main.tex:762–788`, the proof first reduces general frequencies $\lambda$ to frequencies
satisfying $\sup_n (\lambda_{n+1} - \lambda_n) \le 1$ via equidistant subdivision and common
refinement, and then constructs an explicit non-convergent $\eta$-Dirichlet series $D$ whose block
partial sums $D^K \in \mathcal{D}_\infty(\eta)$ form a Cauchy sequence in $\mathcal{D}_\infty(\eta)$
by the uniform boundedness of the Fejér polynomials (`norm_fejerPoly_le_of_norm_lt_one`).

## Main declarations

- `nederPrefix`, `nederFreq`, `isFrequency_nederFreq`, `range_nederFreq`
- `not_completeSpace_dInfty_of_subseq`
- `exists_neder_incomplete_of_gap_le_one`, `exists_neder_incomplete`

## Source correspondence

- `main.tex` (`arXiv:1812.04925v2`), Section 5 (Theorem 5.2, Eq. (29), lines 754–788).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1812_04925

open Filter Topology

/-- Prefix sums $\sum_{i=0}^{n-1} s_i$ indexing the blocks of the Neder subdivision
(`main.tex:758`). -/
def nederPrefix (s : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, s i

@[simp]
lemma nederPrefix_zero (s : ℕ → ℕ) : nederPrefix s 0 = 0 := by
  simp [nederPrefix]

lemma nederPrefix_succ (s : ℕ → ℕ) (n : ℕ) : nederPrefix s (n + 1) = nederPrefix s n + s n := by
  simp [nederPrefix, Finset.sum_range_succ]

lemma strictMono_nederPrefix {s : ℕ → ℕ} (hs : ∀ n, 1 ≤ s n) : StrictMono (nederPrefix s) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [nederPrefix_succ]
  have := hs n
  omega

lemma le_nederPrefix {s : ℕ → ℕ} (hs : ∀ n, 1 ≤ s n) (n : ℕ) : n ≤ nederPrefix s n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [nederPrefix_succ]
    have := hs n
    omega

/-- Unique block decomposition $m = \sum_{i < n} s_i + j$ with $0 \le j < s_n$. -/
lemma existsUnique_neder_decomp {s : ℕ → ℕ} (hs : ∀ n, 1 ≤ s n) (m : ℕ) :
    ∃! p : ℕ × ℕ, p.2 < s p.1 ∧ m = nederPrefix s p.1 + p.2 := by
  let S : Finset ℕ := (Finset.range (m + 1)).filter (fun n ↦ nederPrefix s n ≤ m)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩⟩
  let n : ℕ := S.max' hS
  have hn_mem : n ∈ S := Finset.max'_mem S hS
  have hn_le : nederPrefix s n ≤ m := (Finset.mem_filter.mp hn_mem).2
  have hn_lt_succ : m < nederPrefix s (n + 1) := by
    by_contra hnot
    push Not at hnot
    have hsucc_mem : n + 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := le_nederPrefix hs (n + 1); omega), hnot⟩
    have := Finset.le_max' S (n + 1) hsucc_mem
    omega
  have hn_lt' : m - nederPrefix s n < s n := by
    rw [nederPrefix_succ] at hn_lt_succ; omega
  refine ⟨⟨n, m - nederPrefix s n⟩, ⟨hn_lt', by dsimp only; omega⟩, ?_⟩
  · rintro ⟨n', j'⟩ ⟨hj', hm'⟩
    dsimp only at hj' hm'
    have hlt_ord : ∀ a b ja jb : ℕ, ja < s a → a < b →
        nederPrefix s a + ja < nederPrefix s b + jb := by
      intro a b ja jb hja hab
      have h1 : nederPrefix s a + ja < nederPrefix s (a + 1) := by rw [nederPrefix_succ]; omega
      have h2 : nederPrefix s (a + 1) ≤ nederPrefix s b :=
        (strictMono_nederPrefix hs).monotone (Nat.succ_le_of_lt hab)
      omega
    have hn_eq : n' = n := by
      rcases lt_trichotomy n' n with hlt | rfl | hgt
      · exfalso; have := hlt_ord n' n j' (m - nederPrefix s n) hj' hlt; omega
      · rfl
      · exfalso; have := hlt_ord n n' (m - nederPrefix s n) j' hn_lt' hgt; omega
    subst hn_eq
    exact Prod.ext rfl (by omega)

/-- The increasingly ordered frequency $\eta$ obtained by subdividing each interval
$[\lambda_n, \lambda_{n+1}]$ into $s_n$ equidistant parts (`main.tex:757–759`). -/
noncomputable def nederFreq (lam : ℕ → ℝ) (s : ℕ → ℕ) (m : ℕ) : ℝ :=
  let S : Finset ℕ := (Finset.range (m + 1)).filter (fun n ↦ nederPrefix s n ≤ m)
  let n : ℕ := S.max' ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩⟩
  let j : ℕ := m - nederPrefix s n
  lam n + ((j : ℝ) / (s n : ℝ)) * (lam (n + 1) - lam n)

lemma nederFreq_apply_add {lam : ℕ → ℝ} {s : ℕ → ℕ} (hs : ∀ n, 1 ≤ s n) {n j : ℕ} (hj : j < s n) :
    nederFreq lam s (nederPrefix s n + j) =
      lam n + ((j : ℝ) / (s n : ℝ)) * (lam (n + 1) - lam n) := by
  set m : ℕ := nederPrefix s n + j
  let S : Finset ℕ := (Finset.range (m + 1)).filter (fun k ↦ nederPrefix s k ≤ m)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩⟩
  set n' : ℕ := S.max' hS
  have hn'_mem : n' ∈ S := Finset.max'_mem S hS
  have hn'_le : nederPrefix s n' ≤ m := (Finset.mem_filter.mp hn'_mem).2
  have hn'_lt_succ : m < nederPrefix s (n' + 1) := by
    by_contra hnot
    push Not at hnot
    have hsucc_mem : n' + 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := le_nederPrefix hs (n' + 1); omega), hnot⟩
    have := Finset.le_max' S (n' + 1) hsucc_mem
    omega
  have hu : (n', m - nederPrefix s n') = (n, j) := (existsUnique_neder_decomp hs m).unique
    ⟨by dsimp only; rw [nederPrefix_succ] at hn'_lt_succ; omega, by dsimp only; omega⟩ ⟨hj, rfl⟩
  have hn_eq : n' = n := congrArg Prod.fst hu
  have hj_eq : m - nederPrefix s n' = j := congrArg Prod.snd hu
  dsimp [nederFreq]
  change lam n' + (((m - nederPrefix s n' : ℕ) : ℝ) / (s n' : ℝ)) * (lam (n' + 1) - lam n') = _
  rw [hj_eq, hn_eq]

lemma strictMono_nederFreq {lam : ℕ → ℝ} (hlam : IsFrequency lam) {s : ℕ → ℕ} (hs : ∀ n, 1 ≤ s n) :
    StrictMono (nederFreq lam s) := by
  intro m₁ m₂ hm12
  obtain ⟨⟨n₁, j₁⟩, ⟨hj₁, hm₁⟩, _⟩ := existsUnique_neder_decomp hs m₁
  obtain ⟨⟨n₂, j₂⟩, ⟨hj₂, hm₂⟩, _⟩ := existsUnique_neder_decomp hs m₂
  dsimp at hj₁ hm₁ hj₂ hm₂
  rw [hm₁, hm₂, nederFreq_apply_add hs hj₁, nederFreq_apply_add hs hj₂]
  have hs1 : (0 : ℝ) < (s n₁ : ℝ) := Nat.cast_pos.mpr (by have := hs n₁; omega)
  have hs2 : (0 : ℝ) < (s n₂ : ℝ) := Nat.cast_pos.mpr (by have := hs n₂; omega)
  have hgap1 : 0 < lam (n₁ + 1) - lam n₁ := sub_pos.mpr (hlam.strictMono (Nat.lt_succ_self n₁))
  have hgap2 : 0 < lam (n₂ + 1) - lam n₂ := sub_pos.mpr (hlam.strictMono (Nat.lt_succ_self n₂))
  rcases lt_trichotomy n₁ n₂ with hn_lt | rfl | hn_gt
  · have h_upper : lam n₁ + ((j₁ : ℝ) / (s n₁ : ℝ)) * (lam (n₁ + 1) - lam n₁) < lam (n₁ + 1) := by
      have hlt1 : (j₁ : ℝ) / (s n₁ : ℝ) < 1 := (div_lt_one hs1).mpr (Nat.cast_lt.mpr hj₁)
      nlinarith
    have h_mid : lam (n₁ + 1) ≤ lam n₂ := hlam.strictMono.monotone (Nat.succ_le_of_lt hn_lt)
    have h_lower : lam n₂ ≤ lam n₂ + ((j₂ : ℝ) / (s n₂ : ℝ)) * (lam (n₂ + 1) - lam n₂) := by
      have : 0 ≤ ((j₂ : ℝ) / (s n₂ : ℝ)) * (lam (n₂ + 1) - lam n₂) := by positivity
      linarith
    linarith
  · have hj12 : (j₁ : ℝ) < (j₂ : ℝ) := Nat.cast_lt.mpr (by omega)
    have hdiv : (j₁ : ℝ) / (s n₁ : ℝ) < (j₂ : ℝ) / (s n₁ : ℝ) := div_lt_div_of_pos_right hj12 hs1
    nlinarith
  · exfalso
    have h1 : nederPrefix s n₂ + j₂ < nederPrefix s (n₂ + 1) := by rw [nederPrefix_succ]; omega
    have h2 : nederPrefix s (n₂ + 1) ≤ nederPrefix s n₁ :=
      (strictMono_nederPrefix hs).monotone (Nat.succ_le_of_lt hn_gt)
    omega

lemma isFrequency_nederFreq {lam : ℕ → ℝ} (hlam : IsFrequency lam) {s : ℕ → ℕ} (hs : ∀ n, 1 ≤ s n) :
    IsFrequency (nederFreq lam s) := by
  refine ⟨strictMono_nederFreq hlam hs, ?_, ?_⟩
  · have h0 := nederFreq_apply_add (lam := lam) hs (n := 0) (j := 0) (by have := hs 0; omega)
    rw [nederPrefix_zero, add_zero] at h0
    rw [h0]
    simpa using hlam.zero_nonneg
  · refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hlam.tendsto_atTop B
    refine ⟨nederPrefix s N, fun m hm ↦ ?_⟩
    have h0 := nederFreq_apply_add (lam := lam) hs (n := N) (j := 0) (by have := hs N; omega)
    rw [add_zero] at h0
    have hle : lam N ≤ nederFreq lam s m := by
      have h1 := (strictMono_nederFreq hlam hs).monotone hm
      rw [h0] at h1
      simpa using h1
    exact (hN N le_rfl).trans hle

lemma range_nederFreq {lam : ℕ → ℝ} {s : ℕ → ℕ} (hs : ∀ n, 1 ≤ s n) :
    Set.range (nederFreq lam s) =
      {x : ℝ | ∃ n : ℕ, ∃ j < s n, x = lam n + ((j : ℝ) / (s n : ℝ)) * (lam (n + 1) - lam n)} := by
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, rfl⟩
    obtain ⟨⟨n, j⟩, ⟨hj, hm⟩, _⟩ := existsUnique_neder_decomp hs m
    dsimp at hj hm
    exact ⟨n, j, hj, by rw [hm, nederFreq_apply_add hs hj]⟩
  · rintro ⟨n, j, hj, rfl⟩
    exact ⟨nederPrefix s n + j, nederFreq_apply_add hs hj⟩

-- Push-forward of a coefficient sequence along a strictly increasing index map `φ`.
private noncomputable def pushCoeff (φ : ℕ → ℕ) (a : ℕ → ℂ) (m : ℕ) : ℂ :=
  @dite ℂ (∃ k, φ k = m) (Classical.propDecidable _) (fun h ↦ a (Classical.choose h)) fun _ ↦ 0

private lemma pushCoeff_apply {φ : ℕ → ℕ} (hφ : StrictMono φ) (a : ℕ → ℂ) (k : ℕ) :
    pushCoeff φ a (φ k) = a k := by
  have hex : ∃ j, φ j = φ k := ⟨k, rfl⟩
  simp only [pushCoeff, dite_eq_left hex]
  congr 1
  exact hφ.injective (Classical.choose_spec hex)

private lemma pushCoeff_eq_zero_of_not_mem_range {φ : ℕ → ℕ} (a : ℕ → ℂ) {m : ℕ}
    (hm : m ∉ Set.range φ) : pushCoeff φ a m = 0 := by
  have hnot : ¬ ∃ k, φ k = m := hm
  rw [pushCoeff, dite_eq_right hnot]

private lemma partialSum_pushCoeff_eq {lam1 lam2 : ℕ → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    [DecidablePred (· ∈ Set.range φ)] (hlam_eq : ∀ k, lam1 (φ k) = lam2 k) (a : ℕ → ℂ)
    (M : ℕ) (s : ℂ) :
    partialSum lam1 (pushCoeff φ a) M s =
      ∑ k ∈ Finset.range ((Finset.range (M + 1)).filter (fun m ↦ m ∈ Set.range φ)).card,
        dirichletTerm lam2 a k s := by
  set F : Finset ℕ := (Finset.range (M + 1)).filter (fun m ↦ m ∈ Set.range φ)
  have hsum_F : ∑ m ∈ Finset.range (M + 1), dirichletTerm lam1 (pushCoeff φ a) m s =
      ∑ m ∈ F, dirichletTerm lam1 (pushCoeff φ a) m s := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs with hm
    · rfl
    · simp [dirichletTerm_def, pushCoeff_eq_zero_of_not_mem_range a hm]
  have h_eq_p : partialSum lam1 (pushCoeff φ a) M s =
      ∑ m ∈ Finset.range (M + 1), dirichletTerm lam1 (pushCoeff φ a) m s := rfl
  rw [h_eq_p, hsum_F]
  have hbij : ∀ k < F.card, φ k ∈ F := by
    intro k hk
    by_contra hnot
    simp only [F, Finset.mem_filter, Finset.mem_range, Set.mem_range, exists_apply_eq_apply,
      and_true] at hnot
    have hsub : F ⊆ Finset.image φ (Finset.range k) := by
      intro m hm
      simp only [F, Finset.mem_filter, Finset.mem_range, Set.mem_range] at hm
      rcases hm.2 with ⟨j, rfl⟩
      refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, rfl⟩
      by_contra hjk
      push Not at hjk
      have := hφ.monotone hjk
      omega
    have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_range] at hcard
    omega
  symm
  refine Finset.sum_bij (fun k _ ↦ φ k)
    (fun k hk ↦ hbij k (Finset.mem_range.mp hk))
    (fun k₁ _ k₂ _ h ↦ hφ.injective h)
    (fun m hm ↦ ?_)
    (fun k _ ↦ ?_)
  · have hm' := hm
    simp only [F, Finset.mem_filter, Finset.mem_range, Set.mem_range] at hm'
    rcases hm'.2 with ⟨k, rfl⟩
    refine ⟨k, Finset.mem_range.mpr ?_, rfl⟩
    by_contra hkc
    push Not at hkc
    have hsub : Finset.image φ (Finset.range (k + 1)) ⊆ F := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      simp only [Finset.mem_range] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ⟨j, rfl⟩⟩
      exact lt_of_le_of_lt (hφ.monotone (Nat.lt_succ_iff.mp hj)) hm'.1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hφ.injective, Finset.card_range] at hcard
    omega
  · simp [dirichletTerm_def, hlam_eq k, pushCoeff_apply hφ a k]

private lemma partialSum_pushCoeff_at {lam1 lam2 : ℕ → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlam_eq : ∀ k, lam1 (φ k) = lam2 k) (a : ℕ → ℂ) (K : ℕ) (s : ℂ) :
    partialSum lam1 (pushCoeff φ a) (φ K) s = partialSum lam2 a K s := by
  classical
  rw [partialSum_pushCoeff_eq hφ hlam_eq]
  have heq : (Finset.range (φ K + 1)).filter (fun m ↦ m ∈ Set.range φ) =
      Finset.image φ (Finset.range (K + 1)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Set.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hm, ⟨j, rfl⟩⟩
      refine ⟨j, ?_, rfl⟩
      by_contra hjk
      push Not at hjk
      have := hφ.monotone hjk
      have hlt : φ K < φ (K + 1) := hφ (Nat.lt_succ_self K)
      omega
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Nat.lt_succ_of_le (hφ.monotone (Nat.lt_succ_iff.mp hj)), ⟨j, rfl⟩⟩
  rw [heq, Finset.card_image_of_injective _ hφ.injective, Finset.card_range, partialSum_def]
  rfl

private lemma convergesAt_pushCoeff_iff {lam1 lam2 : ℕ → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlam_eq : ∀ k, lam1 (φ k) = lam2 k) (a : ℕ → ℂ) (s : ℂ) :
    ConvergesAt lam2 a s ↔ ConvergesAt lam1 (pushCoeff φ a) s := by
  classical
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hL ε hε
    refine ⟨φ K, fun M hM ↦ ?_⟩
    rw [partialSum_pushCoeff_eq hφ hlam_eq]
    have hsub : Finset.image φ (Finset.range (K + 1)) ⊆
        (Finset.range (M + 1)).filter (fun m ↦ m ∈ Set.range φ) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      simp only [Finset.mem_range] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ⟨j, rfl⟩⟩
      have := hφ.monotone (Nat.lt_succ_iff.mp hj)
      omega
    have hcard : K + 1 ≤ ((Finset.range (M + 1)).filter (fun m ↦ m ∈ Set.range φ)).card := by
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ hφ.injective, Finset.card_range] at hc
    set c : ℕ := ((Finset.range (M + 1)).filter (fun m ↦ m ∈ Set.range φ)).card
    have hc_eq : c = (c - 1) + 1 := by omega
    have hp : (∑ k ∈ Finset.range c, dirichletTerm lam2 a k s) = partialSum lam2 a (c - 1) s := by
      rw [partialSum_def, hc_eq]; rfl
    rw [hp]
    exact hK (c - 1) (by omega)
  · rintro ⟨L, hL⟩
    refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hL ε hε
    refine ⟨M₀, fun K hK ↦ ?_⟩
    rw [← partialSum_pushCoeff_at hφ hlam_eq a K s]
    exact hM₀ (φ K) (hK.trans (hφ.id_le K))

private lemma seriesSum_pushCoeff {lam1 lam2 : ℕ → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlam_eq : ∀ k, lam1 (φ k) = lam2 k) (a : ℕ → ℂ) {s : ℂ} (hconv : ConvergesAt lam2 a s) :
    seriesSum lam1 (pushCoeff φ a) s = seriesSum lam2 a s := by
  have h1 := ((convergesAt_pushCoeff_iff hφ hlam_eq a s).mp hconv).tendsto_partialSum
  have h2 := hconv.tendsto_partialSum
  refine tendsto_nhds_unique (h1.comp hφ.tendsto_atTop) ?_
  simpa [Function.comp_def, partialSum_pushCoeff_at hφ hlam_eq] using h2

private lemma inDInfty_pushCoeff_iff {lam1 lam2 : ℕ → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlam_eq : ∀ k, lam1 (φ k) = lam2 k) (a : ℕ → ℂ) :
    InDInfty lam2 a ↔ InDInfty lam1 (pushCoeff φ a) := by
  constructor
  · rintro ⟨hconv, M, hM0, hM⟩
    refine ⟨fun s hs ↦ (convergesAt_pushCoeff_iff hφ hlam_eq a s).mp (hconv s hs), M, hM0,
      fun s hs ↦ ?_⟩
    rw [seriesSum_pushCoeff hφ hlam_eq a (hconv s hs)]
    exact hM s hs
  · rintro ⟨hconv, M, hM0, hM⟩
    refine ⟨fun s hs ↦ (convergesAt_pushCoeff_iff hφ hlam_eq a s).mpr (hconv s hs), M, hM0,
      fun s hs ↦ ?_⟩
    have hconv2 := (convergesAt_pushCoeff_iff hφ hlam_eq a s).mpr (hconv s hs)
    rw [← seriesSum_pushCoeff hφ hlam_eq a hconv2]
    exact hM s hs

private lemma seriesSum_sub {lam : ℕ → ℝ} {a b : ℕ → ℂ} {s : ℂ}
    (ha : ConvergesAt lam a s) (hb : ConvergesAt lam b s) :
    seriesSum lam (fun m ↦ a m - b m) s = seriesSum lam a s - seriesSum lam b s :=
  ConvergesAt.seriesSum_eq ((ha.tendsto_partialSum.sub hb.tendsto_partialSum).congr fun N ↦ by
    simp [partialSum_def, sub_mul, Finset.sum_sub_distrib])

private lemma partialSum_eq_of_support {lam : ℕ → ℝ} {a : ℕ → ℂ} {N₀ M : ℕ}
    (hsupp : ∀ m ≥ N₀, a m = 0) (hM : N₀ ≤ M) (s : ℂ) :
    partialSum lam a M s = partialSum lam a N₀ s := by
  simp only [partialSum_def]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hM))]
  · intro m hm hmN
    have hm' : N₀ < m := by
      by_contra hle; push Not at hle
      exact hmN (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    simp [hsupp m hm'.le]

private lemma inDInfty_finset_trunc {lam : ℕ → ℝ} (hlam : IsFrequency lam) (a : ℕ → ℂ)
    (N₀ : ℕ) (hsupp : ∀ m ≥ N₀, a m = 0) : InDInfty lam a := by
  refine ⟨fun s _ ↦ ⟨partialSum lam a N₀ s, tendsto_atTop_of_eventually_const fun M hM ↦
    partialSum_eq_of_support hsupp hM s⟩, ∑ m ∈ Finset.range (N₀ + 1), ‖a m‖, by positivity,
    fun s hs ↦ ?_⟩
  have hsum : seriesSum lam a s = partialSum lam a N₀ s :=
    ConvergesAt.seriesSum_eq (tendsto_atTop_of_eventually_const fun M hM ↦
      partialSum_eq_of_support hsupp hM s)
  rw [hsum]
  simpa [Real.exp_zero] using norm_partialSum_le_on_shiftedRightHalfPlane hlam a N₀ hs

private lemma seriesSum_eq_partialSum_of_support {lam : ℕ → ℝ} (_hlam : IsFrequency lam)
    (a : ℕ → ℂ) (N₀ : ℕ) (hsupp : ∀ m ≥ N₀, a m = 0) (s : ℂ) :
    seriesSum lam a s = partialSum lam a N₀ s :=
  ConvergesAt.seriesSum_eq (tendsto_atTop_of_eventually_const fun _ hM ↦
    partialSum_eq_of_support hsupp hM s)

/-- Subsequence completeness inheritance (`main.tex:763`): if $\eta_2$ is a subsequence of $\eta_1$
($\eta_1(\varphi(k)) = \eta_2(k)$ for strictly increasing $\varphi$), then completeness of
$\mathcal{D}_\infty(\eta_1)$ implies completeness of $\mathcal{D}_\infty(\eta_2)$. -/
lemma not_completeSpace_dInfty_of_subseq {lam1 lam2 : ℕ → ℝ} (hlam1 : IsFrequency lam1)
    (hlam2 : IsFrequency lam2) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlam_eq : ∀ k, lam1 (φ k) = lam2 k)
    (hnot : let := normedAddCommGroupDInfty hlam2; ¬ CompleteSpace (DInfty lam2)) :
    let := normedAddCommGroupDInfty hlam1
    ¬ CompleteSpace (DInfty lam1) := by
  intro _ hcomp1
  exfalso
  refine hnot ?_
  let := normedAddCommGroupDInfty hlam1
  let := normedAddCommGroupDInfty hlam2
  refine Metric.complete_of_cauchySeq_tendsto fun D_seq hCauchy ↦ ?_
  let push : DInfty lam2 → DInfty lam1 := fun D ↦
    ⟨pushCoeff φ D.1, (inDInfty_pushCoeff_iff hφ hlam_eq D.1).mp D.2⟩
  have hpush_dist : ∀ D₁ D₂ : DInfty lam2, dist (push D₁) (push D₂) = dist D₁ D₂ := by
    intro D₁ D₂
    rw [dist_eq_norm, dist_eq_norm]
    change DInfty.norm hlam1 (push D₁ - push D₂) = DInfty.norm hlam2 (D₁ - D₂)
    rw [DInfty.norm_def, DInftyExt.norm_def, DInfty.norm_def, DInftyExt.norm_def,
      supNormOn_def, supNormOn_def]
    congr 1
    ext ⟨s, hs⟩
    rw [DInfty.toDInftyExt_eqOn_seriesSum hlam1 (push D₁ - push D₂) hs,
      DInfty.toDInftyExt_eqOn_seriesSum hlam2 (D₁ - D₂) hs]
    have hsub_coeff : (push D₁ - push D₂).1 = pushCoeff φ (D₁ - D₂).1 := by
      ext m
      change pushCoeff φ D₁.1 m - pushCoeff φ D₂.1 m = pushCoeff φ (fun k ↦ D₁.1 k - D₂.1 k) m
      by_cases hm : ∃ k, φ k = m
      · rcases hm with ⟨k, rfl⟩
        simp [pushCoeff_apply hφ]
      · simp [pushCoeff_eq_zero_of_not_mem_range _ hm]
    rw [hsub_coeff, seriesSum_pushCoeff hφ hlam_eq (D₁ - D₂).1 ((D₁ - D₂).2.1 s hs)]
  have hCauchy1 : CauchySeq (fun j ↦ push (D_seq j)) := by
    rw [Metric.cauchySeq_iff] at hCauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hCauchy ε hε
    exact ⟨N, fun i hi j hj ↦ by rw [hpush_dist]; exact hN i hi j hj⟩
  obtain ⟨D_lim1, hlim1⟩ := cauchySeq_tendsto_of_complete hCauchy1
  have hvanish : ∀ m : ℕ, m ∉ Set.range φ → D_lim1.1 m = 0 := by
    intro m hm
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    rw [Metric.tendsto_atTop] at hlim1
    obtain ⟨N, hN⟩ := hlim1 ε hε
    have h1 := norm_coeff_le_norm hlam1 ((push (D_seq N) - D_lim1).toDInftyExt hlam1) m
    rw [← DInfty.norm_def] at h1
    have h0 : (push (D_seq N)).1 m = 0 := pushCoeff_eq_zero_of_not_mem_range _ hm
    change ‖(push (D_seq N)).1 m - D_lim1.1 m‖ ≤ _ at h1
    rw [h0, zero_sub, norm_neg] at h1
    rw [dist_zero_right]
    have hNd : dist (push (D_seq N)) D_lim1 ≤ ε := (hN N le_rfl).le
    rw [dist_eq_norm] at hNd
    exact h1.trans hNd
  let a_lim2 : ℕ → ℂ := fun k ↦ D_lim1.1 (φ k)
  have hpush_lim : pushCoeff φ a_lim2 = D_lim1.1 := by
    ext m
    by_cases hm : ∃ k, φ k = m
    · rcases hm with ⟨k, rfl⟩
      rw [pushCoeff_apply hφ]
    · rw [pushCoeff_eq_zero_of_not_mem_range _ hm, hvanish m hm]
  have ha_lim2 : InDInfty lam2 a_lim2 :=
    (inDInfty_pushCoeff_iff hφ hlam_eq a_lim2).mpr (hpush_lim ▸ D_lim1.2)
  let D_lim2 : DInfty lam2 := ⟨a_lim2, ha_lim2⟩
  refine ⟨D_lim2, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  rw [Metric.tendsto_atTop] at hlim1
  obtain ⟨N, hN⟩ := hlim1 ε hε
  refine ⟨N, fun j hj ↦ ?_⟩
  have hpush_eq : push D_lim2 = D_lim1 := Subtype.ext hpush_lim
  rw [← hpush_dist, hpush_eq]
  exact hN j hj

/-- Integral comparison bound $\log r \le \sum_{i=1}^{r-1} \frac{1}{i}$ for $r \ge 1$. -/
private lemma real_log_le_sum_inv {r : ℕ} (hr : 1 ≤ r) :
    Real.log (r : ℝ) ≤ ∑ i ∈ Finset.Ico 1 r, (i : ℝ)⁻¹ := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ (k : ℝ)⁻¹ := by
      rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      have h2 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = (k : ℝ)⁻¹ := by
        push_cast; field_simp [hk_pos.ne']; ring
      linarith
    linarith

/-- **Neder's incompleteness construction for bounded-gap frequencies (`main.tex:764–788`)**:
if $\sup_n (\lambda_{n+1} - \lambda_n) \le 1$, there exists a strictly increasing sequence $(s_n)$
of natural numbers such that $\mathcal{D}_\infty(\eta)$ is not complete. -/
theorem exists_neder_incomplete_of_gap_le_one {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (hgap : ∀ n, lam (n + 1) - lam n ≤ 1) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ n, 1 ≤ s n) ∧
      ∃ hη : IsFrequency (nederFreq lam s),
        let := normedAddCommGroupDInfty hη
        ¬ CompleteSpace (DInfty (nederFreq lam s)) := by
  let kIdx : ℕ → ℕ := fun n ↦ ⌊lam n⌋₊
  have hkIdx_le : ∀ n, (kIdx n : ℝ) ≤ lam n := fun n ↦ Nat.floor_le (hlam.nonneg n)
  have hlt_kIdx : ∀ n, lam n < (kIdx n : ℝ) + 1 := fun n ↦ Nat.lt_floor_add_one (lam n)
  let bucket : ℕ → Finset ℕ := fun k ↦
    (Finset.range (rieszIndexBound lam ((k : ℝ) + 1))).filter (fun n ↦ kIdx n = k)
  have hmem_bucket : ∀ n, n ∈ bucket (kIdx n) := by
    intro n
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, rfl⟩
    exact rieszIndexBound_spec hlam ((kIdx n : ℝ) + 1) (hlt_kIdx n)
  have hbucket_pos : ∀ n, 1 ≤ (bucket (kIdx n)).card := fun n ↦
    Finset.card_pos.mpr ⟨n, hmem_bucket n⟩
  let targetR : ℕ → ℕ := fun n ↦
    ⌈Real.exp (Real.exp (2 * lam n) * ((bucket (kIdx n)).card : ℝ))⌉₊
  let rSeq : ℕ → ℕ := Nat.rec (max 2 (targetR 0)) fun n prev ↦ max (prev + 1) (targetR (n + 1))
  have hrSeq_strict : StrictMono rSeq := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    dsimp [rSeq]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hrSeq_ge_two : ∀ n, 2 ≤ rSeq n := by
    intro n
    induction n with
    | zero => exact le_max_left 2 _
    | succ n ih => exact le_trans (by omega) (le_max_left (rSeq n + 1) _)
  have hrSeq_ge_target : ∀ n, targetR n ≤ rSeq n := by
    intro n
    cases n with
    | zero => exact le_max_right _ _
    | succ n => exact le_max_right _ _
  let s : ℕ → ℕ := fun n ↦ 2 * rSeq n
  have hs_strict : StrictMono s := fun a b hab ↦
    Nat.mul_lt_mul_of_pos_left (hrSeq_strict hab) two_pos
  have hs_pos : ∀ n, 1 ≤ s n := fun n ↦ by have := hrSeq_ge_two n; dsimp [s]; omega
  let hη : IsFrequency (nederFreq lam s) := isFrequency_nederFreq hlam hs_pos
  refine ⟨s, hs_strict, hs_pos, hη, ?_⟩
  let eta : ℕ → ℝ := nederFreq lam s
  let bCoeff : ℕ → ℝ := fun k ↦
    if (bucket k).card = 0 then 0 else Real.exp (-(k : ℝ)) / ((bucket k).card : ℝ)
  have hbCoeff_nonneg : ∀ k, 0 ≤ bCoeff k := fun k ↦ by
    dsimp [bCoeff]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)
  let aTarget : ℕ → ℂ := fun m ↦
    let S : Finset ℕ := (Finset.range (m + 1)).filter (fun n ↦ nederPrefix s n ≤ m)
    let n : ℕ := S.max' ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩⟩
    let j : ℕ := m - nederPrefix s n
    if 1 ≤ j then ((bCoeff (kIdx n) * (((Nat.cast (rSeq n) : ℝ) - (j : ℝ))⁻¹) : ℝ) : ℂ) else 0
  have haTarget_block : ∀ n j : ℕ, j < s n →
      aTarget (nederPrefix s n + j) =
        if 1 ≤ j then ((bCoeff (kIdx n) * (((Nat.cast (rSeq n) : ℝ) - (j : ℝ))⁻¹) : ℝ) : ℂ)
        else 0 := by
    intro n j hj
    set m : ℕ := nederPrefix s n + j
    let S : Finset ℕ := (Finset.range (m + 1)).filter (fun k ↦ nederPrefix s k ≤ m)
    have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩⟩
    set n' : ℕ := S.max' hS
    have hn'_mem : n' ∈ S := Finset.max'_mem S hS
    have hn'_le : nederPrefix s n' ≤ m := (Finset.mem_filter.mp hn'_mem).2
    have hn'_lt_succ : m < nederPrefix s (n' + 1) := by
      by_contra hnot
      push Not at hnot
      have hsucc_mem : n' + 1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := le_nederPrefix hs_pos (n' + 1); omega), hnot⟩
      have := Finset.le_max' S (n' + 1) hsucc_mem
      omega
    have hu : (n', m - nederPrefix s n') = (n, j) := (existsUnique_neder_decomp hs_pos m).unique
      ⟨by dsimp only; rw [nederPrefix_succ] at hn'_lt_succ; omega, by dsimp only; omega⟩ ⟨hj, rfl⟩
    have hn_eq : n' = n := congrArg Prod.fst hu
    have hj_eq : m - nederPrefix s n' = j := congrArg Prod.snd hu
    dsimp [aTarget]
    change (if 1 ≤ m - nederPrefix s n' then
      ((bCoeff (kIdx n') * (((Nat.cast (rSeq n') : ℝ) - ((m - nederPrefix s n' : ℕ) : ℝ))⁻¹) :
        ℝ) : ℂ)
      else 0) = _
    rw [hj_eq, hn_eq]
  have hnot_conv_one : ¬ ConvergesAt eta aTarget 1 := by
    rintro ⟨L, hL⟩
    rw [Metric.tendsto_atTop] at hL
    obtain ⟨N₀, hN₀⟩ := hL (Real.exp (-1) / 4) (by positivity)
    set n : ℕ := N₀
    have hM1 : N₀ ≤ nederPrefix s n := le_nederPrefix hs_pos n
    have hM2 : N₀ ≤ nederPrefix s n + rSeq n := by omega
    have hdist : ‖partialSum eta aTarget (nederPrefix s n + rSeq n) 1 -
        partialSum eta aTarget (nederPrefix s n) 1‖ < Real.exp (-1) / 2 := by
      calc ‖partialSum eta aTarget (nederPrefix s n + rSeq n) 1 -
              partialSum eta aTarget (nederPrefix s n) 1‖
          ≤ ‖partialSum eta aTarget (nederPrefix s n + rSeq n) 1 - L‖ +
              ‖L - partialSum eta aTarget (nederPrefix s n) 1‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ L _
        _ < Real.exp (-1) / 4 + Real.exp (-1) / 4 :=
            add_lt_add (by rw [← dist_eq_norm]; exact hN₀ _ hM2)
              (by rw [← dist_eq_norm, dist_comm]; exact hN₀ _ hM1)
        _ = Real.exp (-1) / 2 := by ring
    have hdiff_eq : partialSum eta aTarget (nederPrefix s n + rSeq n) 1 -
        partialSum eta aTarget (nederPrefix s n) 1 =
        ∑ j ∈ Finset.Ico 1 (rSeq n),
          ((bCoeff (kIdx n) * (((Nat.cast (rSeq n) : ℝ) - (j : ℝ))⁻¹) *
            Real.exp (-eta (nederPrefix s n + j)) : ℝ) : ℂ) := by
      have hp1 : partialSum eta aTarget (nederPrefix s n + rSeq n) 1 =
          ∑ m ∈ Finset.range (nederPrefix s n + rSeq n), dirichletTerm eta aTarget m 1 := by
        rw [partialSum_def, Finset.sum_range_succ]
        have hr_lt : rSeq n < s n := by dsimp [s]; have := hrSeq_ge_two n; omega
        have ha_end : aTarget (nederPrefix s n + rSeq n) = 0 := by
          rw [haTarget_block n (rSeq n) hr_lt]
          simp [show 1 ≤ rSeq n by have := hrSeq_ge_two n; omega]
        rw [ha_end, zero_mul, add_zero]
        rfl
      have hp0 : partialSum eta aTarget (nederPrefix s n) 1 =
          ∑ m ∈ Finset.range (nederPrefix s n), dirichletTerm eta aTarget m 1 := by
        rw [partialSum_def, Finset.sum_range_succ]
        have ha0 : aTarget (nederPrefix s n) = 0 := by simpa using haTarget_block n 0 (hs_pos n)
        rw [ha0, zero_mul, add_zero]
        rfl
      rw [hp1, hp0,
        ← Finset.sum_Ico_eq_sub _ (by omega : nederPrefix s n ≤ nederPrefix s n + rSeq n)]
      have hshift : ∑ m ∈ Finset.Ico (nederPrefix s n) (nederPrefix s n + rSeq n),
          dirichletTerm eta aTarget m 1 =
          ∑ j ∈ Finset.range (rSeq n),
            dirichletTerm eta aTarget (nederPrefix s n + j) 1 := by
        refine Finset.sum_bij (fun m _ ↦ m - nederPrefix s n) (fun m hm ↦ ?_)
          (fun m₁ hm₁ m₂ hm₂ h ↦ ?_) (fun j hj ↦ ?_) (fun m hm ↦ ?_)
        · simp only [Finset.mem_Ico] at hm; exact Finset.mem_range.mpr (by omega)
        · simp only [Finset.mem_Ico] at hm₁ hm₂; omega
        · simp only [Finset.mem_range] at hj
          exact ⟨nederPrefix s n + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · simp only [Finset.mem_Ico] at hm; congr 1; omega
      have hsplit_ico : Finset.range (rSeq n) = insert 0 (Finset.Ico 1 (rSeq n)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        have := hrSeq_ge_two n; omega
      rw [hshift, hsplit_ico, Finset.sum_insert (by simp)]
      have hzero : dirichletTerm eta aTarget (nederPrefix s n + 0) 1 = 0 := by
        rw [dirichletTerm_def, haTarget_block n 0 (by have := hs_pos n; omega)]
        simp
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Ico] at hj
      have hj_lt : j < s n := by dsimp [s]; have := hrSeq_ge_two n; omega
      rw [dirichletTerm_def, haTarget_block n j hj_lt]
      simp only [hj.1, ↓reduceIte]
      rw [mul_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    have hre_ge : Real.exp (-1) ≤
        (partialSum eta aTarget (nederPrefix s n + rSeq n) 1 -
          partialSum eta aTarget (nederPrefix s n) 1).re := by
      rw [hdiff_eq]
      simp only [Complex.re_sum, Complex.ofReal_re]
      have hcard_ne : (bucket (kIdx n)).card ≠ 0 := by have := hbucket_pos n; omega
      have hb_eq :
          bCoeff (kIdx n) = Real.exp (-((kIdx n : ℕ) : ℝ)) / ((bucket (kIdx n)).card : ℝ) := by
        dsimp [bCoeff]; simp only [hcard_ne, ↓reduceIte]
      have hb_pos : 0 < bCoeff (kIdx n) := by
        rw [hb_eq]
        exact div_pos (Real.exp_pos _) (Nat.cast_pos.mpr (hbucket_pos n))
      have hexp_term : ∀ j ∈ Finset.Ico 1 (rSeq n),
          Real.exp (-1) * Real.exp (-lam n) ≤ Real.exp (-eta (nederPrefix s n + j)) := by
        intro j hj
        simp only [Finset.mem_Ico] at hj
        have hj_lt : j < s n := by dsimp [s]; have := hrSeq_ge_two n; omega
        rw [← Real.exp_add, Real.exp_le_exp]
        have heta_eq := nederFreq_apply_add (lam := lam) hs_pos hj_lt
        change eta (nederPrefix s n + j) = _ at heta_eq
        rw [heta_eq]
        have hs_pos' : (0 : ℝ) < (s n : ℝ) := Nat.cast_pos.mpr (hs_pos n)
        have hfrac : (j : ℝ) / (s n : ℝ) ≤ 1 :=
          (div_le_one hs_pos').mpr (Nat.cast_le.mpr (le_of_lt hj_lt))
        have hgap_nn : 0 ≤ lam (n + 1) - lam n :=
          sub_nonneg.mpr (hlam.strictMono.monotone (Nat.le_succ n))
        have hmul_le : ((j : ℝ) / (s n : ℝ)) * (lam (n + 1) - lam n) ≤ 1 :=
          (mul_le_mul_of_nonneg_right hfrac hgap_nn).trans ((one_mul _).trans_le (hgap n))
        linarith
      have hsum_ge : bCoeff (kIdx n) * (Real.exp (-1) * Real.exp (-lam n)) *
          ∑ j ∈ Finset.Ico 1 (rSeq n), (((Nat.cast (rSeq n) : ℝ) - (j : ℝ))⁻¹) ≤
          ∑ j ∈ Finset.Ico 1 (rSeq n),
            bCoeff (kIdx n) * (((Nat.cast (rSeq n) : ℝ) - (j : ℝ))⁻¹) *
              Real.exp (-eta (nederPrefix s n + j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        simp only [Finset.mem_Ico] at hj
        have hsub_pos : 0 < (Nat.cast (rSeq n) : ℝ) - (j : ℝ) :=
          sub_pos.mpr (Nat.cast_lt.mpr hj.2)
        calc bCoeff (kIdx n) * (Real.exp (-1) * Real.exp (-lam n)) *
              (((Nat.cast (rSeq n) : ℝ) - (j : ℝ))⁻¹)
            = bCoeff (kIdx n) * (((Nat.cast (rSeq n) : ℝ) - (j : ℝ))⁻¹) *
                (Real.exp (-1) * Real.exp (-lam n)) := by ring
          _ ≤ bCoeff (kIdx n) * (((Nat.cast (rSeq n) : ℝ) - (j : ℝ))⁻¹) *
                Real.exp (-eta (nederPrefix s n + j)) :=
              mul_le_mul_of_nonneg_left (hexp_term j (Finset.mem_Ico.mpr hj))
                (mul_nonneg (hbCoeff_nonneg _) (inv_nonneg.mpr hsub_pos.le))
      have hharm : Real.log (Nat.cast (rSeq n) : ℝ) ≤
          ∑ j ∈ Finset.Ico 1 (rSeq n), (((Nat.cast (rSeq n) : ℝ) - (j : ℝ))⁻¹) := by
        have hbij : ∑ j ∈ Finset.Ico 1 (rSeq n), (((Nat.cast (rSeq n) : ℝ) - (j : ℝ))⁻¹) =
            ∑ i ∈ Finset.Ico 1 (rSeq n), (i : ℝ)⁻¹ := by
          refine Finset.sum_bij (fun j _ ↦ rSeq n - j) (fun j hj ↦ ?_)
            (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun i hi ↦ ?_) (fun j hj ↦ ?_)
          · simp only [Finset.mem_Ico] at hj ⊢; omega
          · simp only [Finset.mem_Ico] at hj₁ hj₂; omega
          · simp only [Finset.mem_Ico] at hi
            refine ⟨rSeq n - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · simp only [Finset.mem_Ico] at hj
            rw [Nat.cast_sub (by omega)]
        rw [hbij]
        exact real_log_le_sum_inv (by have := hrSeq_ge_two n; omega)
      have hlog_ge :
          Real.exp (2 * lam n) * ((bucket (kIdx n)).card : ℝ) ≤
            Real.log (Nat.cast (rSeq n) : ℝ) := by
        have h1 : Real.exp (Real.exp (2 * lam n) * ((bucket (kIdx n)).card : ℝ)) ≤
            (Nat.cast (rSeq n) : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (hrSeq_ge_target n))
        calc Real.exp (2 * lam n) * ((bucket (kIdx n)).card : ℝ)
            = Real.log (Real.exp (Real.exp (2 * lam n) * ((bucket (kIdx n)).card : ℝ))) :=
              (Real.log_exp _).symm
          _ ≤ Real.log (Nat.cast (rSeq n) : ℝ) := Real.log_le_log (Real.exp_pos _) h1
      have hcard_pos : (0 : ℝ) < ((bucket (kIdx n)).card : ℝ) := Nat.cast_pos.mpr (hbucket_pos n)
      have hexp_prod : bCoeff (kIdx n) * (Real.exp (-1) * Real.exp (-lam n)) *
          (Real.exp (2 * lam n) * ((bucket (kIdx n)).card : ℝ)) ≥ Real.exp (-1) := by
        rw [hb_eq]
        have hcancel : (Real.exp (-((kIdx n : ℕ) : ℝ)) / ((bucket (kIdx n)).card : ℝ)) *
            (Real.exp (-1) * Real.exp (-lam n)) *
            (Real.exp (2 * lam n) * ((bucket (kIdx n)).card : ℝ)) =
            Real.exp (-1) * (Real.exp (-((kIdx n : ℕ) : ℝ)) *
              (Real.exp (-lam n) * Real.exp (2 * lam n))) := by
          field_simp [hcard_pos.ne']
        rw [hcancel, ← Real.exp_add, ← Real.exp_add]
        have hge1 : 1 ≤ Real.exp (-((kIdx n : ℕ) : ℝ) + (-lam n + 2 * lam n)) :=
          Real.one_le_exp (by linarith [hkIdx_le n])
        nlinarith [Real.exp_pos (-1)]
      exact hexp_prod.trans ((mul_le_mul_of_nonneg_left (hlog_ge.trans hharm)
        (mul_nonneg (hbCoeff_nonneg _)
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))).trans hsum_ge)
    have habs_ge : Real.exp (-1) ≤
        ‖partialSum eta aTarget (nederPrefix s n + rSeq n) 1 -
          partialSum eta aTarget (nederPrefix s n) 1‖ :=
      hre_ge.trans (Complex.re_le_norm _)
    linarith [Real.exp_pos (-1)]
  have hnot_in : ¬ InDInfty eta aTarget := fun h ↦
    hnot_conv_one (h.1 1 (by rw [mem_shiftedRightHalfPlane]; simp))
  -- Approximating sequence `D_seq K` given by truncating at `nederPrefix s K`
  let aApprox : ℕ → ℕ → ℂ := fun K m ↦ if m < nederPrefix s K then aTarget m else 0
  let D_seq : ℕ → DInfty eta := fun K ↦
    ⟨aApprox K, inDInfty_finset_trunc hη (aApprox K) (nederPrefix s K) fun m hm ↦ by
      simp [aApprox, not_lt.mpr hm]⟩
  have hseries_diff : ∀ {L K : ℕ} (hLK : L ≤ K) (z : ℂ),
      seriesSum eta (aApprox K) z - seriesSum eta (aApprox L) z =
        ∑ n ∈ Finset.Ico L K,
          ((bCoeff (kIdx n) : ℝ) : ℂ) * Complex.exp (-(lam n : ℂ) * z) *
            fejerPoly (rSeq n)
              (Complex.exp (-z * (((lam (n + 1) - lam n) / (s n : ℝ) : ℝ) : ℂ))) := by
    intro L K hLK z
    have h_approx_eq : ∀ N : ℕ, seriesSum eta (aApprox N) z =
        ∑ m ∈ Finset.range (nederPrefix s N), dirichletTerm eta aTarget m z := by
      intro N
      rw [seriesSum_eq_partialSum_of_support hη (aApprox N) (nederPrefix s N)
        (fun m hm ↦ by simp [aApprox, not_lt.mpr hm]), partialSum_def, Finset.sum_range_succ]
      have ha_end : aApprox N (nederPrefix s N) = 0 := by simp [aApprox]
      rw [ha_end, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt : m < nederPrefix s N := Finset.mem_range.mp hm
      have ha_eq : aApprox N m = aTarget m := by simp only [aApprox, hm_lt, ↓reduceIte]
      change aApprox N m * Complex.exp (-(eta m : ℂ) * z) = dirichletTerm eta aTarget m z
      rw [ha_eq, dirichletTerm_def]
    rw [h_approx_eq K, h_approx_eq L]
    induction K, hLK using Nat.le_induction with
    | base => simp
    | succ K hLK ih =>
      have hsplit : (∑ m ∈ Finset.range (nederPrefix s (K + 1)), dirichletTerm eta aTarget m z) -
          (∑ m ∈ Finset.range (nederPrefix s L), dirichletTerm eta aTarget m z) =
          ((∑ m ∈ Finset.range (nederPrefix s K), dirichletTerm eta aTarget m z) -
            (∑ m ∈ Finset.range (nederPrefix s L), dirichletTerm eta aTarget m z)) +
          ((∑ m ∈ Finset.range (nederPrefix s (K + 1)), dirichletTerm eta aTarget m z) -
            (∑ m ∈ Finset.range (nederPrefix s K), dirichletTerm eta aTarget m z)) := by ring
      rw [hsplit, ih, Finset.sum_Ico_succ_top hLK]
      congr 1
      rw [nederPrefix_succ,
        ← Finset.sum_Ico_eq_sub _ (by omega : nederPrefix s K ≤ nederPrefix s K + s K)]
      have hshift : ∑ m ∈ Finset.Ico (nederPrefix s K) (nederPrefix s K + s K),
          dirichletTerm eta aTarget m z =
          ∑ j ∈ Finset.range (s K), dirichletTerm eta aTarget (nederPrefix s K + j) z := by
        refine Finset.sum_bij (fun m _ ↦ m - nederPrefix s K) (fun m hm ↦ ?_)
          (fun m₁ hm₁ m₂ hm₂ h ↦ ?_) (fun j hj ↦ ?_) (fun m hm ↦ ?_)
        · simp only [Finset.mem_Ico] at hm; exact Finset.mem_range.mpr (by omega)
        · simp only [Finset.mem_Ico] at hm₁ hm₂; omega
        · simp only [Finset.mem_range] at hj
          exact ⟨nederPrefix s K + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · simp only [Finset.mem_Ico] at hm; congr 1; omega
      have hsplit_ico : Finset.range (s K) = insert 0 (Finset.Ico 1 (s K)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        have := hs_pos K; omega
      rw [hshift, hsplit_ico, Finset.sum_insert (by simp)]
      have hzero : dirichletTerm eta aTarget (nederPrefix s K + 0) z = 0 := by
        rw [dirichletTerm_def, haTarget_block K 0 (hs_pos K)]
        simp
      rw [hzero, zero_add]
      rw [fejerPoly_def]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Ico] at hj
      have hj_lt : j < s K := hj.2
      rw [dirichletTerm_def, haTarget_block K j hj_lt]
      simp only [hj.1, ↓reduceIte]
      have heta_eq := nederFreq_apply_add (lam := lam) hs_pos hj_lt
      change eta (nederPrefix s K + j) = _ at heta_eq
      rw [heta_eq, ← Complex.exp_nat_mul]
      have hexp_split :
          Complex.exp (-((lam K + ((j : ℝ) / (s K : ℝ)) * (lam (K + 1) - lam K) : ℝ) : ℂ) * z) =
          Complex.exp (-(lam K : ℂ) * z) *
            Complex.exp ((j : ℂ) * (-z * (((lam (K + 1) - lam K) / (s K : ℝ) : ℝ) : ℂ))) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp_split]
      push_cast
      ring
  let := normedAddCommGroupDInfty hη
  have hCauchy : CauchySeq D_seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set C_fejer : ℝ := 4 * Real.pi + 2
    have hC_pos : 0 < C_fejer := by have := Real.pi_pos; positivity
    have h1m : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hexp_lim : Tendsto (fun κ : ℕ ↦ Real.exp (-(κ : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    obtain ⟨M_k, hMk⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp hexp_lim).2 (ε * (1 - Real.exp (-1)) / C_fejer) (by positivity))
    obtain ⟨L₀, hL₀⟩ := tendsto_atTop_atTop.mp hlam.tendsto_atTop ((M_k : ℝ) + 1)
    refine ⟨L₀, fun L hL K hK ↦ ?_⟩
    suffices h_ord : ∀ L₁ K₁ : ℕ, L₀ ≤ L₁ → L₁ ≤ K₁ → dist (D_seq L₁) (D_seq K₁) < ε from by
      rcases le_total L K with hLK | hKL
      · exact h_ord L K hL hLK
      · rw [dist_comm]; exact h_ord K L hK hKL
    intro L₁ K₁ hL₁ hLK₁
    rw [dist_eq_norm]
    have hnorm_le : ‖D_seq K₁ - D_seq L₁‖ ≤
        C_fejer * (Real.exp (-(kIdx L₁ : ℝ)) / (1 - Real.exp (-1))) := by
      change DInfty.norm hη (D_seq K₁ - D_seq L₁) ≤ _
      rw [DInfty.norm_def, DInftyExt.norm_def]
      refine supNormOn_le_of_forall_norm_le
        (mul_nonneg hC_pos.le (div_nonneg (Real.exp_pos _).le h1m.le)) fun z hz ↦ ?_
      rw [DInfty.toDInftyExt_eqOn_seriesSum hη (D_seq K₁ - D_seq L₁) hz]
      have hsub_c : (D_seq K₁ - D_seq L₁).1 = fun m ↦ aApprox K₁ m - aApprox L₁ m := rfl
      have hsum_sub : seriesSum eta (D_seq K₁ - D_seq L₁).1 z =
          seriesSum eta (aApprox K₁) z - seriesSum eta (aApprox L₁) z := by
        rw [hsub_c]
        exact seriesSum_sub ((D_seq K₁).2.1 z hz) ((D_seq L₁).2.1 z hz)
      rw [hsum_sub, hseries_diff hLK₁ z]
      set S_k : Finset ℕ := (Finset.Ico L₁ K₁).image kIdx
      have hterm_le : ∀ n ∈ Finset.Ico L₁ K₁,
          ‖((bCoeff (kIdx n) : ℝ) : ℂ) * Complex.exp (-(lam n : ℂ) * z) *
            fejerPoly (rSeq n)
              (Complex.exp (-z * (((lam (n + 1) - lam n) / (s n : ℝ) : ℝ) : ℂ)))‖ ≤
          C_fejer * bCoeff (kIdx n) := by
        intro n _
        have hb_nn : 0 ≤ bCoeff (kIdx n) := hbCoeff_nonneg (kIdx n)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb_nn, Complex.norm_exp]
        have hre_lam : (-(lam n : ℂ) * z).re ≤ 0 := by
          have : (-(lam n : ℂ) * z).re = -lam n * z.re := by simp
          rw [this]; nlinarith [hlam.nonneg n, show 0 < z.re from hz]
        have hw_lt : ‖Complex.exp (-z * (((lam (n + 1) - lam n) / (s n : ℝ) : ℝ) : ℂ))‖ < 1 := by
          rw [Complex.norm_exp, Real.exp_lt_one_iff]
          have hre_w : (-z * (((lam (n + 1) - lam n) / (s n : ℝ) : ℝ) : ℂ)).re =
              -z.re * ((lam (n + 1) - lam n) / (s n : ℝ)) := by simp
          rw [hre_w]
          have hgap_pos : 0 < lam (n + 1) - lam n :=
            sub_pos.mpr (hlam.strictMono (Nat.lt_succ_self n))
          have hs_pos' : (0 : ℝ) < (s n : ℝ) := Nat.cast_pos.mpr (hs_pos n)
          have : 0 < z.re * ((lam (n + 1) - lam n) / (s n : ℝ)) :=
            mul_pos hz (div_pos hgap_pos hs_pos')
          linarith
        calc bCoeff (kIdx n) * Real.exp (-(lam n : ℂ) * z).re *
              ‖fejerPoly (rSeq n) _‖
            ≤ bCoeff (kIdx n) * 1 * C_fejer :=
              mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hre_lam) hb_nn)
                (norm_fejerPoly_le_of_norm_lt_one (rSeq n) hw_lt) (norm_nonneg _)
                (mul_nonneg hb_nn zero_le_one)
          _ = C_fejer * bCoeff (kIdx n) := by ring
      have hgroup : ∑ n ∈ Finset.Ico L₁ K₁, bCoeff (kIdx n) ≤
          ∑ κ ∈ Finset.Ico (kIdx L₁) (kIdx K₁ + 1), Real.exp (-(κ : ℝ)) := by
        have hfiber : ∑ n ∈ Finset.Ico L₁ K₁, bCoeff (kIdx n) =
            ∑ κ ∈ S_k, ∑ _n ∈ (Finset.Ico L₁ K₁).filter (fun n ↦ kIdx n = κ), bCoeff κ := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := kIdx) (t := S_k)
            (fun n hn ↦ Finset.mem_image_of_mem kIdx hn)]
          refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun n hn ↦ ?_
          rw [(Finset.mem_filter.mp hn).2]
        rw [hfiber]
        have hS_sub : S_k ⊆ Finset.Ico (kIdx L₁) (kIdx K₁ + 1) := by
          intro κ hκ
          rcases Finset.mem_image.mp hκ with ⟨n, hn, rfl⟩
          simp only [Finset.mem_Ico] at hn ⊢
          exact ⟨Nat.floor_mono (hlam.strictMono.monotone hn.1),
            Nat.lt_succ_of_le (Nat.floor_mono (hlam.strictMono.monotone (Nat.le_of_lt hn.2)))⟩
        calc ∑ κ ∈ S_k, ∑ _n ∈ (Finset.Ico L₁ K₁).filter (fun n ↦ kIdx n = κ), bCoeff κ
            ≤ ∑ κ ∈ S_k, Real.exp (-(κ : ℝ)) := by
              refine Finset.sum_le_sum fun κ _ ↦ ?_
              simp only [Finset.sum_const, nsmul_eq_mul]
              have hsub_b : (Finset.Ico L₁ K₁).filter (fun n ↦ kIdx n = κ) ⊆ bucket κ := by
                intro n hn
                have hkn : kIdx n = κ := (Finset.mem_filter.mp hn).2
                refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hkn⟩
                have hlt : lam n < (κ : ℝ) + 1 := hkn ▸ hlt_kIdx n
                exact rieszIndexBound_spec hlam ((κ : ℝ) + 1) hlt
              by_cases hcard0 : (bucket κ).card = 0
              · have hb0 : bCoeff κ = 0 := by dsimp [bCoeff]; simp only [hcard0, ↓reduceIte]
                rw [hb0, mul_zero]
                exact (Real.exp_pos _).le
              · have hcle : (((Finset.Ico L₁ K₁).filter (fun n ↦ kIdx n = κ)).card : ℝ) ≤
                    ((bucket κ).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub_b)
                have hpos : (0 : ℝ) < ((bucket κ).card : ℝ) :=
                  Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard0)
                dsimp [bCoeff]
                simp only [hcard0, ↓reduceIte]
                calc (((Finset.Ico L₁ K₁).filter (fun n ↦ kIdx n = κ)).card : ℝ) *
                      (Real.exp (-(κ : ℝ)) / ((bucket κ).card : ℝ))
                    ≤ ((bucket κ).card : ℝ) * (Real.exp (-(κ : ℝ)) / ((bucket κ).card : ℝ)) :=
                      mul_le_mul_of_nonneg_right hcle
                        (div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
                  _ = Real.exp (-(κ : ℝ)) := mul_div_cancel₀ _ hpos.ne'
          _ ≤ ∑ κ ∈ Finset.Ico (kIdx L₁) (kIdx K₁ + 1), Real.exp (-(κ : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ Real.exp_nonneg _
      have hgeom : ∑ κ ∈ Finset.Ico (kIdx L₁) (kIdx K₁ + 1), Real.exp (-(κ : ℝ)) ≤
          Real.exp (-(kIdx L₁ : ℝ)) / (1 - Real.exp (-1)) := by
        rw [le_div_iff₀ h1m]
        have hle : kIdx L₁ ≤ kIdx K₁ + 1 :=
          Nat.le_succ_of_le (Nat.floor_mono (hlam.strictMono.monotone hLK₁))
        have htel : (∑ κ ∈ Finset.Ico (kIdx L₁) (kIdx K₁ + 1), Real.exp (-(κ : ℝ))) *
            (1 - Real.exp (-1)) =
            Real.exp (-(kIdx L₁ : ℝ)) - Real.exp (-((kIdx K₁ + 1 : ℕ) : ℝ)) := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
          rw [hd]
          clear hd
          induction d with
          | zero => simp
          | succ d ih =>
            have h1 : kIdx L₁ + (d + 1) = (kIdx L₁ + d) + 1 := by omega
            rw [h1, Finset.sum_Ico_succ_top (by omega), add_mul, ih]
            have hexp_s : Real.exp (-((kIdx L₁ + d : ℕ) : ℝ)) * Real.exp (-1) =
                Real.exp (-((kIdx L₁ + d + 1 : ℕ) : ℝ)) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring
            linarith
        linarith [Real.exp_pos (-((kIdx K₁ + 1 : ℕ) : ℝ))]
      calc ‖∑ n ∈ Finset.Ico L₁ K₁, _‖
          ≤ ∑ n ∈ Finset.Ico L₁ K₁, ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Ico L₁ K₁, C_fejer * bCoeff (kIdx n) := Finset.sum_le_sum hterm_le
        _ = C_fejer * ∑ n ∈ Finset.Ico L₁ K₁, bCoeff (kIdx n) := (Finset.mul_sum _ _ _).symm
        _ ≤ C_fejer * (Real.exp (-(kIdx L₁ : ℝ)) / (1 - Real.exp (-1))) :=
            mul_le_mul_of_nonneg_left (hgroup.trans hgeom) hC_pos.le
    rw [norm_sub_rev]
    refine hnorm_le.trans_lt ?_
    have hkL_ge : M_k ≤ kIdx L₁ := by
      have h1 : (M_k : ℝ) ≤ (kIdx L₁ : ℝ) := by linarith [hL₀ L₁ hL₁, hlt_kIdx L₁]
      exact Nat.cast_le.mp h1
    have hexp_lt : Real.exp (-(kIdx L₁ : ℝ)) < ε * (1 - Real.exp (-1)) / C_fejer :=
      hMk (kIdx L₁) hkL_ge
    calc C_fejer * (Real.exp (-(kIdx L₁ : ℝ)) / (1 - Real.exp (-1)))
        < C_fejer * ((ε * (1 - Real.exp (-1)) / C_fejer) / (1 - Real.exp (-1))) :=
          mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hexp_lt h1m) (by positivity)
      _ = ε := by field_simp [show (C_fejer : ℝ) ≠ 0 by positivity, h1m.ne']
  intro _ hcomp
  exfalso
  have : CompleteSpace (DInfty eta) := hcomp
  obtain ⟨D_lim, hlim⟩ := cauchySeq_tendsto_of_complete hCauchy
  have ha_eq : D_lim.1 = aTarget := by
    ext m
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim ε hε
    set K : ℕ := max N (m + 1)
    have hmK : m < nederPrefix s K :=
      (Nat.lt_succ_self m).trans_le ((le_max_right N (m + 1)).trans (le_nederPrefix hs_pos K))
    have h1 := norm_coeff_le_norm hη ((D_seq K - D_lim).toDInftyExt hη) m
    rw [← DInfty.norm_def] at h1
    have h0 : (D_seq K).1 m = aTarget m := by simp [D_seq, aApprox, hmK]
    change ‖(D_seq K).1 m - D_lim.1 m‖ ≤ _ at h1
    rw [h0] at h1
    rw [dist_comm, dist_eq_norm]
    have hNd : dist (D_seq K) D_lim ≤ ε := (hN K (le_max_left _ _)).le
    rw [dist_eq_norm] at hNd
    exact h1.trans hNd
  exact hnot_in (ha_eq ▸ D_lim.2)

/-- **Theorem 5.2 (Eq. (29), `main.tex:755–761`)**:
For every frequency $\lambda$, there exists a strictly increasing sequence $(s_n)$ of natural
numbers such that $\mathcal{D}_\infty(\eta)$, where $\eta$ is the ordered Neder subdivision
$$\left\{\lambda_n + \frac{j}{s_n}(\lambda_{n+1} - \lambda_n) \;\middle|\;
  n \in \mathbb{N},\; j = 0, \dots, s_n - 1\right\},$$
is not complete. -/
theorem exists_neder_incomplete {lam : ℕ → ℝ} (hlam : IsFrequency lam) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ n, 1 ≤ s n) ∧
      ∃ hη : IsFrequency (nederFreq lam s),
        let := normedAddCommGroupDInfty hη
        ¬ CompleteSpace (DInfty (nederFreq lam s)) := by
  let q : ℕ → ℕ := fun n ↦ max 1 ⌈lam (n + 1) - lam n⌉₊
  have hq_pos : ∀ n, 1 ≤ q n := fun n ↦ le_max_left 1 _
  let lam_tilde : ℕ → ℝ := nederFreq lam q
  have hlam_tilde : IsFrequency lam_tilde := isFrequency_nederFreq hlam hq_pos
  have hgap_tilde : ∀ m, lam_tilde (m + 1) - lam_tilde m ≤ 1 := by
    intro m
    obtain ⟨⟨n, j⟩, ⟨hj, hm⟩, _⟩ := existsUnique_neder_decomp hq_pos m
    dsimp at hj hm
    have hq_pos' : (0 : ℝ) < (q n : ℝ) := Nat.cast_pos.mpr (hq_pos n)
    have hgap_le_q : lam (n + 1) - lam n ≤ (q n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    by_cases hj1 : j + 1 < q n
    · have hm1 : m + 1 = nederPrefix q n + (j + 1) := by omega
      have h_m : lam_tilde m = lam n + ((j : ℝ) / (q n : ℝ)) * (lam (n + 1) - lam n) := by
        dsimp [lam_tilde]; rw [hm, nederFreq_apply_add hq_pos hj]
      have h_m1 : lam_tilde (m + 1) =
          lam n + (((j + 1 : ℕ) : ℝ) / (q n : ℝ)) * (lam (n + 1) - lam n) := by
        dsimp [lam_tilde]; rw [hm1, nederFreq_apply_add hq_pos hj1]
      rw [h_m1, h_m]
      have hdiff : ((j + 1 : ℕ) : ℝ) / (q n : ℝ) - (j : ℝ) / (q n : ℝ) = ((q n : ℝ))⁻¹ := by
        push_cast; field_simp [hq_pos'.ne']; ring
      calc (lam n + ((j + 1 : ℕ) : ℝ) / (q n : ℝ) * (lam (n + 1) - lam n)) -
              (lam n + (j : ℝ) / (q n : ℝ) * (lam (n + 1) - lam n))
          = (((j + 1 : ℕ) : ℝ) / (q n : ℝ) - (j : ℝ) / (q n : ℝ)) * (lam (n + 1) - lam n) := by ring
        _ = (lam (n + 1) - lam n) / (q n : ℝ) := by rw [hdiff, div_eq_mul_inv]; ring
        _ ≤ 1 := (div_le_one hq_pos').mpr hgap_le_q
    · have hj_last : j + 1 = q n := by omega
      have hm1 : m + 1 = nederPrefix q (n + 1) + 0 := by rw [nederPrefix_succ]; omega
      have h_m : lam_tilde m = lam n + ((j : ℝ) / (q n : ℝ)) * (lam (n + 1) - lam n) := by
        dsimp [lam_tilde]; rw [hm, nederFreq_apply_add hq_pos hj]
      have h_m1 : lam_tilde (m + 1) = lam (n + 1) := by
        dsimp [lam_tilde]
        rw [hm1, nederFreq_apply_add hq_pos (Nat.succ_le_iff.mp (hq_pos (n + 1)))]
        simp
      rw [h_m1, h_m]
      have hdiff : 1 - (j : ℝ) / (q n : ℝ) = ((q n : ℝ))⁻¹ := by
        have hq_eq : (q n : ℝ) = (j : ℝ) + 1 := by exact_mod_cast hj_last.symm
        rw [hq_eq]; field_simp; ring
      calc lam (n + 1) - (lam n + (j : ℝ) / (q n : ℝ) * (lam (n + 1) - lam n))
          = (1 - (j : ℝ) / (q n : ℝ)) * (lam (n + 1) - lam n) := by ring
        _ = (lam (n + 1) - lam n) / (q n : ℝ) := by rw [hdiff, div_eq_mul_inv]; ring
        _ ≤ 1 := (div_le_one hq_pos').mpr hgap_le_q
  obtain ⟨s_tilde, _, hs_tilde_pos, hη_tilde, hnot_tilde⟩ :=
    exists_neder_incomplete_of_gap_le_one hlam_tilde hgap_tilde
  let prodBlock : ℕ → ℕ := fun n ↦ ∏ i ∈ Finset.range (q n), s_tilde (nederPrefix q n + i)
  have hprod_pos : ∀ n, 1 ≤ prodBlock n := fun n ↦
    Finset.one_le_prod fun i _ ↦ hs_tilde_pos _
  let M : ℕ → ℕ := Nat.rec (prodBlock 0) fun n prev ↦ (q n * prev + 1) * prodBlock (n + 1)
  have hM_pos : ∀ n, 1 ≤ M n := by
    intro n
    cases n with
    | zero => exact hprod_pos 0
    | succ n =>
      dsimp [M]
      exact Nat.mul_pos (Nat.succ_pos _) (hprod_pos (n + 1))
  have hdvd_M : ∀ n i : ℕ, i < q n → s_tilde (nederPrefix q n + i) ∣ M n := by
    intro n i hi
    have hdvd_p : s_tilde (nederPrefix q n + i) ∣ prodBlock n :=
      Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)
    cases n with
    | zero => exact hdvd_p
    | succ n => exact dvd_mul_of_dvd_right hdvd_p _
  let s : ℕ → ℕ := fun n ↦ q n * M n
  have hs_pos : ∀ n, 1 ≤ s n := fun n ↦ Nat.mul_pos (hq_pos n) (hM_pos n)
  have hs_strict : StrictMono s := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    dsimp [s, M]
    have hq1 := hq_pos (n + 1)
    have hp1 := hprod_pos (n + 1)
    have h1 : q n * M n + 1 ≤ (q n * M n + 1) * prodBlock (n + 1) :=
      Nat.le_mul_of_pos_right _ hp1
    have h2 : (q n * M n + 1) * prodBlock (n + 1) ≤
        q (n + 1) * ((q n * M n + 1) * prodBlock (n + 1)) :=
      Nat.le_mul_of_pos_left _ hq1
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (h1.trans h2)
  let hη : IsFrequency (nederFreq lam s) := isFrequency_nederFreq hlam hs_pos
  refine ⟨s, hs_strict, hs_pos, hη, ?_⟩
  let decomp : (ℕ → ℕ) → ℕ → ℕ × ℕ := fun seq x ↦
    let S := (Finset.range (x + 1)).filter (fun a ↦ nederPrefix seq a ≤ x)
    let a := S.max' ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩⟩
    ⟨a, x - nederPrefix seq a⟩
  have hdecomp_spec : ∀ {seq : ℕ → ℕ} (hseq : ∀ a, 1 ≤ seq a) (x : ℕ),
      (decomp seq x).2 < seq (decomp seq x).1 ∧
        x = nederPrefix seq (decomp seq x).1 + (decomp seq x).2 := by
    intro seq hseq x
    dsimp [decomp]
    set S := (Finset.range (x + 1)).filter (fun a ↦ nederPrefix seq a ≤ x)
    have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩⟩
    set a := S.max' hS
    have ha_le : nederPrefix seq a ≤ x := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have ha_lt : x < nederPrefix seq (a + 1) := by
      by_contra hnot
      push Not at hnot
      have hmem : a + 1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := le_nederPrefix hseq (a + 1); omega), hnot⟩
      have := Finset.le_max' S (a + 1) hmem
      omega
    rw [nederPrefix_succ] at ha_lt
    exact ⟨by omega, by omega⟩
  let φ : ℕ → ℕ := fun k ↦
    let p1 := decomp s_tilde k
    let p2 := decomp q p1.1
    let c := M p2.1 / s_tilde p1.1
    nederPrefix s p2.1 + (p2.2 * s_tilde p1.1 + p1.2) * c
  have hφ_eq : ∀ k, nederFreq lam s (φ k) = nederFreq lam_tilde s_tilde k := by
    intro k
    obtain ⟨hr, hk_eq⟩ := hdecomp_spec hs_tilde_pos k
    set m := (decomp s_tilde k).1
    set r := (decomp s_tilde k).2
    obtain ⟨hi, hm_eq⟩ := hdecomp_spec hq_pos m
    set n := (decomp q m).1
    set i := (decomp q m).2
    have hdvd : s_tilde m ∣ M n := by
      have h1 := hdvd_M n i hi
      rwa [← hm_eq] at h1
    set c := M n / s_tilde m
    have hc_mul : s_tilde m * c = M n := Nat.mul_div_cancel' hdvd
    have hs_eq : s n = q n * s_tilde m * c := by
      dsimp [s]; rw [← hc_mul]; ring
    have hj_lt : (i * s_tilde m + r) * c < s n := by
      rw [hs_eq]
      have hc_pos : 0 < c := Nat.div_pos (Nat.le_of_dvd (hM_pos n) hdvd) (hs_tilde_pos m)
      have h_lin : i * s_tilde m + r < q n * s_tilde m := by
        calc i * s_tilde m + r < i * s_tilde m + s_tilde m := by omega
          _ = (i + 1) * s_tilde m := by ring
          _ ≤ q n * s_tilde m := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi)
      exact Nat.mul_lt_mul_of_pos_right h_lin hc_pos
    have hφ_val : φ k = nederPrefix s n + (i * s_tilde m + r) * c := rfl
    rw [hφ_val, nederFreq_apply_add hs_pos hj_lt]
    conv_rhs => rw [hk_eq, nederFreq_apply_add hs_tilde_pos hr]
    have hgap_m : lam_tilde (m + 1) - lam_tilde m = (lam (n + 1) - lam n) / (q n : ℝ) := by
      have hq_pos' : (0 : ℝ) < (q n : ℝ) := Nat.cast_pos.mpr (hq_pos n)
      by_cases hi1 : i + 1 < q n
      · have hm1 : m + 1 = nederPrefix q n + (i + 1) := by omega
        have h_m : lam_tilde m = lam n + ((i : ℝ) / (q n : ℝ)) * (lam (n + 1) - lam n) := by
          dsimp [lam_tilde]; rw [hm_eq, nederFreq_apply_add hq_pos hi]
        have h_m1 : lam_tilde (m + 1) =
            lam n + (((i + 1 : ℕ) : ℝ) / (q n : ℝ)) * (lam (n + 1) - lam n) := by
          dsimp [lam_tilde]; rw [hm1, nederFreq_apply_add hq_pos hi1]
        rw [h_m1, h_m]
        have hdiff : ((i + 1 : ℕ) : ℝ) / (q n : ℝ) - (i : ℝ) / (q n : ℝ) = ((q n : ℝ))⁻¹ := by
          push_cast; field_simp [hq_pos'.ne']; ring
        calc (lam n + ((i + 1 : ℕ) : ℝ) / (q n : ℝ) * (lam (n + 1) - lam n)) -
                (lam n + (i : ℝ) / (q n : ℝ) * (lam (n + 1) - lam n))
            = (((i + 1 : ℕ) : ℝ) / (q n : ℝ) - (i : ℝ) / (q n : ℝ)) *
                (lam (n + 1) - lam n) := by ring
          _ = (lam (n + 1) - lam n) / (q n : ℝ) := by rw [hdiff, div_eq_mul_inv]; ring
      · have hi_last : i + 1 = q n := by omega
        have hm1 : m + 1 = nederPrefix q (n + 1) + 0 := by rw [nederPrefix_succ]; omega
        have h_m : lam_tilde m = lam n + ((i : ℝ) / (q n : ℝ)) * (lam (n + 1) - lam n) := by
          dsimp [lam_tilde]; rw [hm_eq, nederFreq_apply_add hq_pos hi]
        have h_m1 : lam_tilde (m + 1) = lam (n + 1) := by
          dsimp [lam_tilde]
          rw [hm1, nederFreq_apply_add hq_pos (Nat.succ_le_iff.mp (hq_pos (n + 1)))]
          simp
        rw [h_m1, h_m]
        have hdiff : 1 - (i : ℝ) / (q n : ℝ) = ((q n : ℝ))⁻¹ := by
          have hq_eq : (q n : ℝ) = (i : ℝ) + 1 := by exact_mod_cast hi_last.symm
          rw [hq_eq]; field_simp; ring
        calc lam (n + 1) - (lam n + (i : ℝ) / (q n : ℝ) * (lam (n + 1) - lam n))
            = (1 - (i : ℝ) / (q n : ℝ)) * (lam (n + 1) - lam n) := by ring
          _ = (lam (n + 1) - lam n) / (q n : ℝ) := by rw [hdiff, div_eq_mul_inv]; ring
    have hlam_m : lam_tilde m = lam n + ((i : ℝ) / (q n : ℝ)) * (lam (n + 1) - lam n) := by
      dsimp [lam_tilde]; rw [hm_eq, nederFreq_apply_add hq_pos hi]
    rw [hgap_m, hlam_m]
    have hq_ne : (q n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq_pos n; omega)
    have hst_ne : (s_tilde m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hs_tilde_pos m; omega)
    have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (hM_pos n) hdvd) (hs_tilde_pos m)))
    have hs_cast : (s n : ℝ) = (q n : ℝ) * (s_tilde m : ℝ) * (c : ℝ) := by exact_mod_cast hs_eq
    rw [hs_cast]
    push_cast
    field_simp [hq_ne, hst_ne, hc_ne]
    ring
  have hφ_strict : StrictMono φ := by
    intro k₁ k₂ hk12
    have hlt : nederFreq lam_tilde s_tilde k₁ < nederFreq lam_tilde s_tilde k₂ :=
      strictMono_nederFreq hlam_tilde hs_tilde_pos hk12
    rw [← hφ_eq k₁, ← hφ_eq k₂] at hlt
    exact (strictMono_nederFreq hlam hs_pos).lt_iff_lt.mp hlt
  exact not_completeSpace_dInfty_of_subseq hη hη_tilde hφ_strict hφ_eq hnot_tilde

end Papers.arxiv_1812_04925

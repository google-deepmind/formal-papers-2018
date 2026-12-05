module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, Nikita Sivukhin,
   "Compressed Multiple Pattern Matching", arXiv:1811.01248, https://arxiv.org/abs/1811.01248.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_01248.SuccinctBitVectorSparseLargeBuckets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-Popcount Sparse Regime Existence Theorem (Lemma 2)

This module constructs the multi-table MPHF and assembles the full `SparseLargeData` structure
for the large-popcount sparse regime of Lemma 2 (`lemma:rrr`, `main.tex:171-174`) in Dmitry
Kosolobov and Nikita Sivukhin, *Compressed Multiple Pattern Matching* (`arXiv:1811.01248`).

## Main results

* `Papers.arxiv_1811_01248.exists_sparseLargeData`: existence of a valid `SparseLargeData`
  satisfying all lookup invariants and the sharp entropy-plus-overhead space bound.
-/

public section

namespace Papers.arxiv_1811_01248

/-- Existence of a valid `SparseLargeData` for any large-popcount sparse bitvector
(`denseThresholdL ≤ Nat.log 2 (popcount f)` and
`popcount f * (Nat.log 2 (popcount f) + 2) ^ 18 < n`), together with the sharp space bound
`sparseLargePayloadBits D ≤ log₂ C(n, m) + 6·10⁸ · m · (log₂(L + 4))² / √(L + 4) + 10·C₀`. -/
theorem exists_sparseLargeData {n : ℕ} (f : Fin n → Bool)
    (hm_large : denseThresholdL ≤ Nat.log 2 (popcount f))
    (hn_gt : popcount f * (Nat.log 2 (popcount f) + 2) ^ 18 < n) :
    ∃ D : SparseLargeData n (popcount f),
      SparseLargeValid f D ∧
      ((sparseLargePayloadBits D : ℝ) ≤
        Real.logb 2 (Nat.choose n (popcount f) : ℝ) +
          600000000 * (popcount f : ℝ) *
            (Real.logb 2 ((Nat.log 2 (popcount f) : ℝ) + 4)) ^ 2 /
            Real.sqrt ((Nat.log 2 (popcount f) : ℝ) + 4) +
          10 * (denseSmallConst : ℝ)) := by
  classical
  set m := popcount f
  set L := Nat.log 2 m
  have hL : 2 ^ 26 ≤ L := by rwa [denseThresholdL_eq] at hm_large
  have hm_pos : 1 ≤ m := by
    by_contra h; have h0 : m = 0 := by omega
    have hL0 : L = 0 := by simp [L, h0]
    omega
  have hm_lt_pow : m < 2 ^ (L + 1) := lt_two_pow_log_succ m
  obtain ⟨B⟩ := exists_sparseBucketDecomp f hm_large hn_gt
  obtain ⟨Low⟩ := exists_sparseLowData f B
  set q := B.q
  set M := B.M
  set m' := B.m'
  set H := B.H
  set cExt := B.cExt
  have h2q_pos : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have hq_ge := B.hq_ge
  have hmK2q_le := B.hmK2q_le
  have hn_le_M2q := B.hn_le_M2q
  have hM2q_lt := B.hM2q_lt
  have hM_le_18 := B.hM_le_18
  have hm_le_M := B.hm_le_M
  have hm'_eq := B.hm'_eq
  have hm'_pos := B.hm'_pos
  have hm'_le_m := B.hm'_le_m
  have hcExt_len : cExt.length = m + 1 := B.hcExt_len
  have hcExt_cnt : cExt.count true = m' + 1 := B.hcExt_cnt
  have hcExt_pop : popcount (listToFinBoolNE cExt) = m' + 1 := by
    rw [popcount_listToFinBoolNE, hcExt_cnt]
  let xOf : ℕ → ℕ := fun i => selPos f (i + 1)
  let hOf : ℕ → ℕ := fun i => xOf i / 2 ^ q
  let st : ℕ → ℕ := fun r => selPos (listToFinBoolNE cExt) (r + 1)
  let cOf : ℕ → ℕ := fun r => st (r + 1) - st r
  have hx_lt_n : ∀ i < m, xOf i < n := B.hx_lt_n
  have hh_lt_M : ∀ i < m, hOf i < M := B.hh_lt_M
  have hx_strict : ∀ i j, i < j → j < m → xOf i < xOf j := B.hx_strict
  have hH_true_iff : ∀ b (hb : b < M), H ⟨b, hb⟩ = true ↔ ∃ i < m, hOf i = b := B.hH_true_iff
  have hst_strict : ∀ r < m', st r < st (r + 1) := B.hst_strict
  have hst_le_m : ∀ r ≤ m', st r ≤ m := B.hst_le_m
  have hrk_cExt_eq : ∀ i < m, rank1 (listToFinBoolNE cExt) i = rank1 H (hOf i) := B.hrk_cExt_eq
  have hselH_eq : ∀ i < m, selPos H (rank1 H (hOf i)) = hOf i := B.hselH_eq
  have hmem_bucket_iff : ∀ i < m, ∀ r < m',
      (st r ≤ i ∧ i < st (r + 1)) ↔ rank1 (listToFinBoolNE cExt) i = r + 1 := B.hmem_bucket_iff
  have hcOf_pos : ∀ r < m', 1 ≤ cOf r := B.hcOf_pos
  have hsum_cOf : ((List.range m').map cOf).sum = m := B.hsum_cOf
  set isBig := Low.isBig
  set bigBuckets := Low.bigBuckets
  set nBig := isBig.count true
  have hisBig_def : isBig = (List.range m').map fun r => decide (L ^ 2 ≤ cOf r) := Low.hisBig_def
  have hbigBuckets_def : bigBuckets = (List.range m').filter fun r => decide (L ^ 2 ≤ cOf r) :=
    Low.hbigBuckets_def
  have hisBig_len : isBig.length = m' := Low.hisBig_len
  have hnBig_eq : nBig = bigBuckets.length := Low.hnBig_eq
  have hbig_elem_le : (bigBuckets.map cOf).sum ≤ m := Low.hbig_elem_le
  have hnBig_L2_le : nBig * L ^ 2 ≤ m := Low.hnBig_L2_le
  have hju_le_L : ∀ r < m', Nat.log 2 (cOf r) ≤ L := Low.hju_le_L
  have huBig_len_le : Low.uBig.length ≤ 2 * (bigBuckets.map cOf).sum := Low.huBig_len_le
  have huBig_len_le_2m : Low.uBig.length ≤ 2 * m := Low.huBig_len_le_2m
  have hlow_cancel : Low.nonBigLow.length + Low.bigLow.length +
      (bigBuckets.map fun r => cOf r * (Nat.log 2 (cOf r) + 1)).sum =
      m * q + (bigBuckets.map cOf).sum := Low.hlow_cancel
  -- Global universe reduction `p`, `a₀`, and Bertrand prime `p₂`
  set U := m ^ 2 + 1
  set S : Finset ℕ := (Finset.range m).image xOf
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj heq
    have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd heq (hx_strict i j hlt hj').ne
    · rfl
    · exact absurd heq.symm (hx_strict j i hgt hi').ne
  have hS_lt : ∀ x ∈ S, x < n := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hx_lt_n i (Finset.mem_range.mp hi)
  obtain ⟨p, hp_prime, hp_le, hp_inj⟩ := exists_injective_prime S hS_lt
  rw [hS_card] at hp_le
  set Smod : Finset ℕ := S.image (· % p)
  have hSmod_card : Smod.card = m := by
    rw [Finset.card_image_of_injOn hp_inj, hS_card]
  have hSmod_lt : ∀ y ∈ Smod, y < p := by
    intro y hy; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy; exact Nat.mod_lt x hp_prime.pos
  obtain ⟨a₀, ha₀1, ha₀p, ha₀_inj⟩ :=
    exists_fks_level1_inj Smod hp_prime hSmod_lt (by omega : 1 ≤ U) (by rw [hSmod_card]; omega)
  let zOf : ℕ → ℕ := fun x => ((a₀ * (x % p)) % p) % U
  have hz_lt_U : ∀ x, zOf x < U := fun x => Nat.mod_lt _ (by omega)
  have hz_inj : Set.InjOn zOf (S : Set ℕ) := by
    intro x hx y hy heq
    have hmod := ha₀_inj (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy) heq
    exact hp_inj hx hy hmod
  obtain ⟨p₂, hp₂_prime, hUp₂, hp₂_le⟩ := exists_bertrand_prime (N := U) (by omega)
  -- Build `MphfSpec U` list: table `0` = small colliding buckets, table `1 + u` = big bucket `u`
  let smallCollPairs : List (ℕ × ℕ) :=
    ((List.range m').filter fun r => decide (2 ≤ cOf r ∧ cOf r < L ^ 2)).flatMap fun r =>
      (List.range (cOf r)).map fun δ => (zOf (xOf (st r + δ)), δ)
  have hsmall_nodup : (smallCollPairs.map Prod.fst).Nodup := by
    -- `(r, δ) ↦ st r + δ` is injective on `[0, m)` and `zOf ∘ xOf` is injective on `[0, m)`
    let smallIdxs : List ℕ :=
      ((List.range m').filter fun r => decide (2 ≤ cOf r ∧ cOf r < L ^ 2)).flatMap fun r =>
        (List.range (cOf r)).map fun δ => st r + δ
    have hmap_eq : smallCollPairs.map Prod.fst = smallIdxs.map (fun i => zOf (xOf i)) := by
      dsimp only [smallCollPairs, smallIdxs]
      rw [List.map_flatMap, List.map_flatMap]
      congr 1; funext r; rw [List.map_map, List.map_map]; rfl
    rw [hmap_eq]
    have hidx_strict : smallIdxs.Pairwise (· < ·) := by
      dsimp only [smallIdxs]
      rw [List.pairwise_flatMap]
      refine ⟨fun r hr => ?_, ?_⟩
      · rw [List.pairwise_map]; exact List.pairwise_lt_range.imp (by intro a b h; omega)
      · exact (pairwise_filter List.pairwise_lt_range _).imp_of_mem (by
          intro r₁ r₂ hr₁ hr₂ hlt a ha b hb
          have hr₁' : r₁ < m' := List.mem_range.mp (List.mem_filter.mp hr₁).1
          have hr₂' : r₂ < m' := List.mem_range.mp (List.mem_filter.mp hr₂).1
          rw [List.mem_map] at ha hb
          obtain ⟨δ₁, hδ₁, rfl⟩ := ha; obtain ⟨δ₂, hδ₂, rfl⟩ := hb
          rw [List.mem_range] at hδ₁ hδ₂
          have hstep : st (r₁ + 1) ≤ st r₂ := by
            rcases eq_or_lt_of_le (show r₁ + 1 ≤ r₂ by omega) with heq | hlt'
            · rw [heq]
            · exact (selPos_strictMono (listToFinBoolNE cExt) (by omega) (by omega)
                (by rw [hcExt_pop]; omega)).le
          dsimp [cOf] at hδ₁; omega)
    have hidx_nodup : smallIdxs.Nodup := hidx_strict.imp (fun h => h.ne)
    have hidx_lt : ∀ i ∈ smallIdxs, i < m := by
      intro i hi; dsimp only [smallIdxs] at hi
      rw [List.mem_flatMap] at hi; obtain ⟨r, hr, hi'⟩ := hi
      have hr' := List.mem_range.mp (List.mem_filter.mp hr).1
      rw [List.mem_map] at hi'; obtain ⟨δ, hδ, rfl⟩ := hi'
      rw [List.mem_range] at hδ
      have := hst_le_m (r + 1) (by omega); dsimp [cOf] at hδ; omega
    exact hidx_nodup.map_on fun i hi j hj heq => by
      have hi_m := hidx_lt i hi; have hj_m := hidx_lt j hj
      have hx_eq := hz_inj (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi_m, rfl⟩)
        (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_m, rfl⟩) heq
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd hx_eq (hx_strict i j hlt hj_m).ne
      · rfl
      · exact absurd hx_eq.symm (hx_strict j i hgt hi_m).ne
  let specSmall : MphfSpec U :=
    { valW := 2 * (Nat.log 2 L + 1)
      pairs := smallCollPairs
      keys_nodup := hsmall_nodup
      keys_lt := fun kv hkv => by
        dsimp only [smallCollPairs] at hkv
        rw [List.mem_flatMap] at hkv; obtain ⟨r, _, hkv'⟩ := hkv
        rw [List.mem_map] at hkv'; obtain ⟨δ, _, rfl⟩ := hkv'
        exact hz_lt_U _
      vals_lt := fun kv hkv => by
        dsimp only [smallCollPairs] at hkv
        rw [List.mem_flatMap] at hkv; obtain ⟨r, hr, hkv'⟩ := hkv
        have hr_c : cOf r < L ^ 2 := (of_decide_eq_true (List.mem_filter.mp hr).2).2
        rw [List.mem_map] at hkv'; obtain ⟨δ, hδ, rfl⟩ := hkv'
        rw [List.mem_range] at hδ
        have hL_lt : L < 2 ^ (Nat.log 2 L + 1) := lt_two_pow_log_succ L
        have hL2 : L ^ 2 < 2 ^ (2 * (Nat.log 2 L + 1)) := by
          have := Nat.pow_lt_pow_left hL_lt (by norm_num : 2 ≠ 0)
          rwa [← Nat.pow_mul, Nat.mul_comm] at this
        omega }
  let specBigOf : ℕ → MphfSpec U := fun r =>
    if hr : r < m' then
      { valW := Nat.log 2 (cOf r) + 1
        pairs := (List.range (cOf r)).map fun δ => (zOf (xOf (st r + δ)), δ)
        keys_nodup := by
          rw [List.map_map]
          exact List.nodup_range.map_on fun δ₁ hδ₁ δ₂ hδ₂ heq => by
            rw [List.mem_range] at hδ₁ hδ₂
            have h1 : st r + δ₁ < m := by
              have := hst_le_m (r + 1) (by omega); dsimp [cOf] at hδ₁; omega
            have h2 : st r + δ₂ < m := by
              have := hst_le_m (r + 1) (by omega); dsimp [cOf] at hδ₂; omega
            have hx_eq := hz_inj
              (Finset.mem_image.mpr ⟨st r + δ₁, Finset.mem_range.mpr h1, rfl⟩)
              (Finset.mem_image.mpr ⟨st r + δ₂, Finset.mem_range.mpr h2, rfl⟩) heq
            rcases lt_trichotomy δ₁ δ₂ with hlt | rfl | hgt
            · exact absurd hx_eq (hx_strict _ _ (by omega) h2).ne
            · rfl
            · exact absurd hx_eq.symm (hx_strict _ _ (by omega) h1).ne
        keys_lt := fun kv hkv => by
          rw [List.mem_map] at hkv; obtain ⟨δ, _, rfl⟩ := hkv; exact hz_lt_U _
        vals_lt := fun kv hkv => by
          rw [List.mem_map] at hkv; obtain ⟨δ, hδ, rfl⟩ := hkv
          rw [List.mem_range] at hδ
          exact lt_trans hδ (lt_two_pow_log_succ (cOf r)) }
    else
      { valW := 1, pairs := [], keys_nodup := by simp,
        keys_lt := by simp, vals_lt := by simp }
  let specs : List (MphfSpec U) := specSmall :: bigBuckets.map specBigOf
  have hlogU : Nat.log 2 U + 1 ≤ 2 * L + 3 := by
    have hm2 : m ^ 2 < 2 ^ (2 * L + 2) := by
      have := Nat.pow_lt_pow_left hm_lt_pow (by norm_num : 2 ≠ 0)
      rwa [← Nat.pow_mul, show (L + 1) * 2 = 2 * L + 2 by ring] at this
    have hU_lt : U < 2 ^ (2 * L + 3) := by
      dsimp only [U]
      have h1 : 2 ^ (2 * L + 3) = 2 * 2 ^ (2 * L + 2) := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2 : 1 ≤ 2 ^ (2 * L + 2) := Nat.one_le_two_pow
      omega
    have := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hU_lt
    omega
  have hex_tbl : ∀ spec : MphfSpec U, ∃ d : SingleMphfData, SingleMphfValid U p₂ L spec d :=
    fun spec => exists_singleMphfData hp₂_prime hUp₂ hm_large hlogU spec
  let tables : List SingleMphfData := specs.map fun spec => (hex_tbl spec).choose
  have hvalid_tbl : ∀ t (ht : t < tables.length),
      SingleMphfValid U p₂ L (specs[t]'(by simpa [tables] using ht)) tables[t] := by
    intro t ht
    simp only [tables, List.getElem_map]
    exact (hex_tbl _).choose_spec
  let Mmphf := mkMultiMphfData tables
  -- Total elements in `tables` (`S_coll = ∑ s_t ≤ 2 * d` and `≤ m`)
  set d := m - m'
  have hsmall_len : specSmall.pairs.length =
      (((List.range m').filter fun r => decide (2 ≤ cOf r ∧ cOf r < L ^ 2)).map cOf).sum := by
    dsimp only [specSmall, smallCollPairs]
    rw [List.length_flatMap]; congr 1; apply List.map_congr_left; intro r _; simp
  have hbig_len : ∀ r ∈ bigBuckets, (specBigOf r).pairs.length = cOf r := by
    intro r hr
    have hr' := List.mem_range.mp (List.mem_filter.mp (hbigBuckets_def ▸ hr)).1
    simp [specBigOf, hr']
  have hScoll_eq : (tables.map SingleMphfData.size).sum =
      specSmall.pairs.length + (bigBuckets.map cOf).sum := by
    have h1 : tables.map SingleMphfData.size = specs.map fun sp => sp.pairs.length := by
      apply List.ext_getElem (by simp [tables])
      intro t ht1 ht2
      simp only [List.getElem_map]
      exact (hvalid_tbl t (by simpa using ht1)).1
    rw [h1]
    simp only [specs, List.map_cons, List.sum_cons, List.map_map]
    congr 1; congr 1
    apply List.map_congr_left; intro r hr; exact hbig_len r hr
  -- Bound `S_coll ≤ m` AND `S_coll ≤ 2 * d`!
  have hcoll_disj_le : specSmall.pairs.length + (bigBuckets.map cOf).sum ≤
      (((List.range m').filter fun r => decide (2 ≤ cOf r)).map cOf).sum := by
    rw [hsmall_len]
    let L2 := (List.range m').filter fun r => decide (2 ≤ cOf r)
    have hfilt1 : ((List.range m').filter fun r => decide (2 ≤ cOf r ∧ cOf r < L ^ 2)) =
        L2.filter (fun r => decide (cOf r < L ^ 2)) := by
      dsimp only [L2]; rw [List.filter_filter]; congr 1; funext r
      by_cases h1 : 2 ≤ cOf r <;> by_cases h2 : cOf r < L ^ 2 <;> simp [h1, h2]
    have hfilt2 : bigBuckets = L2.filter (fun r => !decide (cOf r < L ^ 2)) := by
      rw [hbigBuckets_def]; dsimp only [L2]; rw [List.filter_filter]; congr 1; funext r
      have hL2 : 2 ≤ L ^ 2 := by nlinarith only [hL]
      by_cases h2 : cOf r < L ^ 2
      · simp [h2, show ¬ L ^ 2 ≤ cOf r by omega]
      · simp [h2, show L ^ 2 ≤ cOf r by omega, show 2 ≤ cOf r by omega]
    rw [hfilt1, hfilt2, list_sum_filter_add_not]
  have hcoll_le_m : (((List.range m').filter fun r => decide (2 ≤ cOf r)).map cOf).sum ≤ m := by
    rw [← hsum_cOf]; exact list_sum_filter_le _ _ _
  have hcoll_le_2d : (((List.range m').filter fun r => decide (2 ≤ cOf r)).map cOf).sum ≤
    2 * d := by
    have hsum_sub : ((List.range m').map fun r => cOf r - 1).sum = d := by
      have hadd : ∀ l : List ℕ, (∀ r ∈ l, 1 ≤ cOf r) →
          (l.map fun r => cOf r - 1).sum + l.length = (l.map cOf).sum := by
        intro l hl; induction l with
        | nil => simp
        | cons a l ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have ha := hl a (by simp)
          have hl' := ih (fun x hx => hl x (by simp [hx]))
          omega
      have h := hadd (List.range m') (fun r hr => hcOf_pos r (List.mem_range.mp hr))
      rw [List.length_range, hsum_cOf] at h; omega
    have h1 : (((List.range m').filter fun r => decide (2 ≤ cOf r)).map cOf).sum ≤
        (((List.range m').filter fun r => decide (2 ≤ cOf r)).map fun r => 2 * (cOf r - 1)).sum :=
      list_sum_map_le_sum_map _ _ _ (fun r hr => by
        have h2 := of_decide_eq_true (List.mem_filter.mp hr).2; omega)
    have h2 : (((List.range m').filter fun r => decide (2 ≤ cOf r)).map fun r =>
        2 * (cOf r - 1)).sum =
        2 * (((List.range m').filter fun r => decide (2 ≤ cOf r)).map fun r =>
          cOf r - 1).sum := by
      generalize ((List.range m').filter fun r => decide (2 ≤ cOf r)) = l
      induction l with | nil => simp | cons a l ih => simp [ih]; ring
    have h3 : (((List.range m').filter fun r => decide (2 ≤ cOf r)).map
        fun r => cOf r - 1).sum ≤
        ((List.range m').map fun r => cOf r - 1).sum := list_sum_filter_le _ _ _
    omega
  set Scoll := (tables.map SingleMphfData.size).sum
  have hScoll_le_m : Scoll ≤ m := by rw [hScoll_eq]; exact hcoll_disj_le.trans hcoll_le_m
  have hScoll_le_2d : Scoll ≤ 2 * d := by rw [hScoll_eq]; exact hcoll_disj_le.trans hcoll_le_2d
  -- Bound lengths of `Mmphf` arrays
  have hMocc_le : Mmphf.occBits.length ≤ 2 * Scoll := by
    simp only [Mmphf, mkMultiMphfData_occBits, List.length_flatten, List.map_map]
    have h1 : ∀ t (ht : t < tables.length), tables[t].occBits.length ≤ 2 * tables[t].size := by
      intro t ht; have := (hvalid_tbl t ht).occBits_length_le; omega
    have hsum : ∀ (l : List SingleMphfData),
        (∀ t (ht : t < l.length), l[t].occBits.length ≤ 2 * l[t].size) →
        (l.map fun x => x.occBits.length).sum ≤ 2 * (l.map SingleMphfData.size).sum := by
      intro l hl; induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons]
        have ha := hl 0 (by simp); simp only [List.getElem_cons_zero] at ha
        have hl' := ih (fun t ht => hl (t + 1) (by simp; omega))
        omega
    exact hsum tables h1
  have hMoff_le : Mmphf.offBits.length ≤ 6 * Scoll + (1 + nBig) := by
    simp only [Mmphf, mkMultiMphfData_offBits, List.length_flatten, List.map_map]
    have h1 : ∀ t (ht : t < tables.length),
        tables[t].offBits.length ≤ 6 * tables[t].size + 1 := by
      intro t ht; have h1 := (hvalid_tbl t ht).offBits_length_le; split_ifs at h1 <;> omega
    have hsum : ∀ (l : List SingleMphfData),
        (∀ t (ht : t < l.length), l[t].offBits.length ≤ 6 * l[t].size + 1) →
        (l.map fun x => x.offBits.length).sum ≤
          6 * (l.map SingleMphfData.size).sum + l.length := by
      intro l hl; induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have ha := hl 0 (by simp); simp only [List.getElem_cons_zero] at ha
        have hl' := ih (fun t ht => hl (t + 1) (by simp; omega))
        omega
    have hlen_t : tables.length = 1 + nBig := by
      simp only [tables, specs, List.length_map, List.length_cons]; omega
    exact (hsum tables h1).trans (by rw [hlen_t])
  have hMhp_eq : Mmphf.hasPair.length = 4 * Scoll := by
    simp only [Mmphf, mkMultiMphfData_hasPair, List.length_flatten, List.map_map]
    have hsum : ∀ (l : List SingleMphfData),
        (∀ t (ht : t < l.length), l[t].hasPair.length = 4 * l[t].size) →
        (l.map fun x => x.hasPair.length).sum = 4 * (l.map SingleMphfData.size).sum := by
      intro l hl; induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons]
        have ha := hl 0 (by simp); simp only [List.getElem_cons_zero] at ha
        have hl' := ih (fun t ht => hl (t + 1) (by simp; omega))
        omega
    exact hsum tables (fun t ht => (hvalid_tbl t ht).2.2.2.2.2.2.2.2.2.1)
  have hMih_eq : Mmphf.isHeavy.length = 4 * Scoll := by
    simp only [Mmphf, mkMultiMphfData_isHeavy, List.length_flatten, List.map_map]
    have hsum : ∀ (l : List SingleMphfData),
        (∀ t (ht : t < l.length), l[t].isHeavy.length = 4 * l[t].size) →
        (l.map fun x => x.isHeavy.length).sum = 4 * (l.map SingleMphfData.size).sum := by
      intro l hl; induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons]
        have ha := hl 0 (by simp); simp only [List.getElem_cons_zero] at ha
        have hl' := ih (fun t ht => hl (t + 1) (by simp; omega))
        omega
    exact hsum tables (fun t ht => (hvalid_tbl t ht).2.2.2.2.2.2.2.2.2.2.2.1)
  have hMss_le : Mmphf.smallSeeds.length * 4 ≤ Scoll := by
    simp only [Mmphf, mkMultiMphfData_smallSeeds, List.length_flatten, List.map_map]
    have hsum : ∀ (l : List SingleMphfData),
        (∀ t (ht : t < l.length), l[t].smallSeeds.length * 4 ≤ l[t].size) →
        (l.map fun x => x.smallSeeds.length).sum * 4 ≤ (l.map SingleMphfData.size).sum := by
      intro l hl; induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, Nat.add_mul]
        have ha := hl 0 (by simp); simp only [List.getElem_cons_zero] at ha
        have hl' := ih (fun t ht => hl (t + 1) (by simp; omega))
        omega
    exact hsum tables (fun t ht => by
      have h1 := (hvalid_tbl t ht).smallSeeds_length; have h2 :=
        (hvalid_tbl t ht).hasPair_count_le; omega)
  have hMhs_le : Mmphf.heavySeeds.length * (2 * L ^ 2) ≤ Scoll := by
    simp only [Mmphf, mkMultiMphfData_heavySeeds, List.length_flatten, List.map_map]
    have hsum : ∀ (l : List SingleMphfData),
        (∀ t (ht : t < l.length), l[t].heavySeeds.length * (2 * L ^ 2) ≤ l[t].size) →
        (l.map fun x => x.heavySeeds.length).sum * (2 * L ^ 2) ≤
          (l.map SingleMphfData.size).sum := by
      intro l hl; induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, Nat.add_mul]
        have ha := hl 0 (by simp); simp only [List.getElem_cons_zero] at ha
        have hl' := ih (fun t ht => hl (t + 1) (by simp; omega))
        omega
    exact hsum tables (fun t ht => by
      have hv1 := (hvalid_tbl t ht).heavySeeds_length; have hv2 :=
        (hvalid_tbl t ht).isHeavy_count_le
      have h1 : tables[t].heavySeeds.length ≤ tables[t].size / (2 * L ^ 2) := by omega
      exact (Nat.mul_le_mul_right _ h1).trans (Nat.div_mul_le_self _ _))
  have hMdelta_eq : Mmphf.deltaAll.length =
      specSmall.pairs.length * (2 * (Nat.log 2 L + 1)) +
        (bigBuckets.map fun r => cOf r * (Nat.log 2 (cOf r) + 1)).sum := by
    simp only [Mmphf, mkMultiMphfData_deltaAll, List.length_flatten, List.map_map]
    have h1 : tables.map (fun x => x.deltaBits.length) =
        specs.map (fun sp => sp.pairs.length * sp.valW) := by
      apply List.ext_getElem (by simp [tables])
      intro t ht1 ht2
      simp only [List.getElem_map]
      have hv := hvalid_tbl t (by simpa using ht1)
      rw [hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.1, hv.2.1]
    change (tables.map fun x => x.deltaBits.length).sum = _
    rw [h1]
    simp only [specs, List.map_cons, List.sum_cons, List.map_map]
    congr 1; congr 1
    apply List.map_congr_left; intro r hr
    have hr' := List.mem_range.mp (List.mem_filter.mp (hbigBuckets_def ▸ hr)).1
    simp [Function.comp_apply, specBigOf, hr']
  -- Assemble the `SparseLargeData` structure
  let D : SparseLargeData n m :=
    { L := L, q := q, M := M, m' := m', H := H, cExt := cExt, isBig := isBig,
      uBig := Low.uBig, nonBigLow := Low.nonBigLow, bigLow := Low.bigLow,
      bigPrefCount := Low.bigPrefCount, bigSaved := Low.bigSaved, bigUOff := Low.bigUOff,
      bigJ := Low.bigJ, p := p, a₀ := a₀, p₂ := p₂, specs := specs, tables := tables }
  -- Prove `SparseLargeValid f D` AND the space bound
  refine ⟨D, ?_, ?_⟩
  · -- Part 1: `SparseLargeValid f D`
    have hnBig_le_m : nBig ≤ m := by
      have h1 : nBig ≤ nBig * L ^ 2 := Nat.le_mul_of_pos_right _ (by nlinarith only [hL])
      exact h1.trans hnBig_L2_le
    have h2L5_m : 16 * m + 1 < 2 ^ (2 * L + 5) := by
      have h1 : 2 ^ (2 * L + 5) = 16 * 2 ^ (L + 1) * 2 ^ L := by
        rw [show 2 * L + 5 = 4 + (L + 1) + L by omega, Nat.pow_add, Nat.pow_add]
      have h2 : 16 * m < 16 * 2 ^ (L + 1) := Nat.mul_lt_mul_of_pos_left hm_lt_pow (by norm_num)
      have h3 : 2 ≤ 2 ^ L :=
        le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
      nlinarith only [h1, h2, h3]
    have hp2_lt_dir : p₂ < 2 ^ (2 * L + 5) := by
      have hm2 : m ^ 2 < 2 ^ (2 * L + 2) := by
        have := Nat.pow_lt_pow_left hm_lt_pow (by norm_num : 2 ≠ 0)
        rwa [← Nat.pow_mul, show (L + 1) * 2 = 2 * L + 2 by ring] at this
      have h1 : 2 ^ (2 * L + 5) = 8 * 2 ^ (2 * L + 2) := by
        rw [show 2 * L + 5 = 3 + (2 * L + 2) by omega, Nat.pow_add]
      have h2 : 1 ≤ 2 ^ (2 * L + 2) := Nat.one_le_two_pow
      omega
    have hdeltaAll_lt_dir : Mmphf.deltaAll.length < 2 ^ (2 * L + 5) := by
      have h1 : specSmall.pairs.length * (2 * (Nat.log 2 L + 1)) ≤ m * L := by
        have hs_le : specSmall.pairs.length ≤ m := by omega
        have hlogL : 2 * (Nat.log 2 L + 1) ≤ L := by
          have := Nat.log_le_self 2 L
          have hpow : 2 * (Nat.log 2 L + 1) ≤ L := by
            have hlt : 2 ^ 6 ≤ L := by omega
            have h2 : Nat.log 2 L + 1 ≤ L / 2 := by
              have h3 : 2 ^ (Nat.log 2 L) ≤ L := two_pow_log_le (by omega)
              have h4 : 2 * (Nat.log 2 L + 1) < 2 ^ Nat.log 2 L := by
                have hlg : 26 ≤ Nat.log 2 L :=
                  (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hL
                have hpow2 : 2 ^ Nat.log 2 L = 4 * 2 ^ (Nat.log 2 L - 2) := by
                  rw [show Nat.log 2 L = 2 + (Nat.log 2 L - 2) by omega, Nat.pow_add]; norm_num
                have hlt2 : Nat.log 2 L - 2 < 2 ^ (Nat.log 2 L - 2) := Nat.lt_two_pow_self
                omega
              omega
            omega
          exact hpow
        exact Nat.mul_le_mul hs_le hlogL
      have h2 : (bigBuckets.map fun r => cOf r * (Nat.log 2 (cOf r) + 1)).sum ≤ m * (L + 1) := by
        have ha := list_sum_map_le_sum_map bigBuckets
          (fun r => cOf r * (Nat.log 2 (cOf r) + 1)) (fun r => cOf r * (L + 1))
          (fun r hr => Nat.mul_le_mul_left _
            (Nat.succ_le_succ (hju_le_L r
              (List.mem_range.mp (List.mem_filter.mp (hbigBuckets_def ▸ hr)).1))))
        have hb : (bigBuckets.map fun r => cOf r * (L + 1)).sum =
            (bigBuckets.map cOf).sum * (L + 1) := by
          generalize bigBuckets = l; induction l with
          | nil => simp
          | cons a l ih => simp [ih]; ring
        exact ha.trans (hb.le.trans (Nat.mul_le_mul_right _ hbig_elem_le))
      have hmL_lt : m * (2 * L + 1) < 2 ^ (2 * L + 5) := by
        have hL_lt : 2 * L + 1 < 2 ^ (L + 3) := by
          have : L < 2 ^ L := Nat.lt_two_pow_self
          have : 2 ^ (L + 3) = 8 * 2 ^ L := by rw [Nat.pow_add, Nat.mul_comm]
          omega
        have := Nat.mul_lt_mul'' hm_lt_pow hL_lt
        rw [← Nat.pow_add, show L + 1 + (L + 3) = 2 * L + 4 by ring] at this
        have h2 : 2 ^ (2 * L + 4) ≤ 2 ^ (2 * L + 5) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      rw [hMdelta_eq]; linarith
    have hMoff_16 : (mkMultiMphfData D.tables).offBits.length ≤ 16 * m := by
      change Mmphf.offBits.length ≤ 16 * m; omega
    have hMocc_16 : (mkMultiMphfData D.tables).occBits.length ≤ 16 * m := by
      change Mmphf.occBits.length ≤ 16 * m; omega
    have hMhp_16 : (mkMultiMphfData D.tables).hasPair.length ≤ 16 * m := by
      change Mmphf.hasPair.length ≤ 16 * m; omega
    have hMih_16 : (mkMultiMphfData D.tables).isHeavy.length ≤ 16 * m := by
      change Mmphf.isHeavy.length ≤ 16 * m; omega
    refine ⟨rfl, hm_large, hq_ge, hmK2q_le, hn_le_M2q, hM2q_lt, hM_le_18, hm'_pos, hm'_le_m,
      hm_le_M, hm'_eq, hcExt_len, hcExt_cnt, hisBig_len, huBig_len_le_2m,
      Low.hbigPref_len, Low.hbigSaved_len, Low.hbigUOff_len, Low.hbigJ_len,
      Low.hbigPref_le, Low.hbigSaved_le, Low.hbigUOff_le, Low.hbigJ_le,
      hp_prime, hp_le, ha₀1, ha₀p, hp₂_prime, hUp₂, hp₂_le,
      by dsimp only [D]; simp only [tables, specs, List.length_map, List.length_cons]; omega,
      by dsimp only [D]; simp only [specs, List.length_map, List.length_cons]; omega,
      fun t ht => hvalid_tbl t ht,
      hMoff_16, hMocc_16, hMhp_16, hMih_16,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Low.hselect, ?_⟩
    · -- `dirSize < 2^(2L + 5)`
      intro x hx; simp only [D, mkMultiMphfData_dirSize] at hx ⊢
      rw [List.mem_map] at hx; obtain ⟨d', hd', rfl⟩ := hx
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hd'
      have hle : tables[t].size ≤ Scoll := by
        have := list_sum_take_add_le tables ht SingleMphfData.size; omega
      omega
    · -- `dirMult < 2^(2L + 5)`
      intro x hx; simp only [D, mkMultiMphfData_dirMult] at hx ⊢
      rw [List.mem_map] at hx; obtain ⟨d', hd', rfl⟩ := hx
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hd'
      exact lt_trans (hvalid_tbl t ht).2.2.2.1 hp2_lt_dir
    · -- `dirOffOneBase < 2^(2L + 5)`
      intro x hx; simp only [D, mkMultiMphfData_dirOffOneBase] at hx ⊢
      rw [List.mem_map] at hx; obtain ⟨t, _, rfl⟩ := hx
      have h1 : ((tables.take t).map fun x => x.offBits.count true).sum ≤
          Mmphf.offBits.length := by
        have ha : ((tables.take t).map fun x => x.offBits.count true).sum ≤
            ((tables.take t).map fun x => x.offBits.length).sum :=
          list_sum_map_le_sum_map _ _ _ (fun _ _ => List.count_le_length)
        have hb : ((tables.take t).map fun x => x.offBits.length).sum ≤ Mmphf.offBits.length := by
          simp only [Mmphf, mkMultiMphfData_offBits, List.length_flatten, List.map_map]
          exact list_sum_take_le tables t (fun x => x.offBits.length)
        exact ha.trans hb
      omega
    · -- `dirOccRankBase < 2^(2L + 5)`
      intro x hx; simp only [D, mkMultiMphfData_dirOccRankBase] at hx ⊢
      rw [List.mem_map] at hx; obtain ⟨t, _, rfl⟩ := hx
      have h1 : ((tables.take t).map fun x => x.occBits.count true).sum ≤
          Mmphf.occBits.length := by
        have ha : ((tables.take t).map fun x => x.occBits.count true).sum ≤
            ((tables.take t).map fun x => x.occBits.length).sum :=
          list_sum_map_le_sum_map _ _ _ (fun _ _ => List.count_le_length)
        have hb : ((tables.take t).map fun x => x.occBits.length).sum ≤ Mmphf.occBits.length := by
          simp only [Mmphf, mkMultiMphfData_occBits, List.length_flatten, List.map_map]
          exact list_sum_take_le tables t (fun x => x.occBits.length)
        exact ha.trans hb
      omega
    · -- `dirBucketBase < 2^(2L + 5)`
      intro x hx; simp only [D, mkMultiMphfData_dirBucketBase] at hx ⊢
      rw [List.mem_map] at hx; obtain ⟨t, _, rfl⟩ := hx
      have h1 : ((tables.take t).map fun x => x.hasPair.length).sum ≤ Mmphf.hasPair.length := by
        simp only [Mmphf, mkMultiMphfData_hasPair, List.length_flatten, List.map_map]
        exact list_sum_take_le tables t (fun x => x.hasPair.length)
      omega
    · -- `dirDeltaOff < 2^(2L + 5)`
      intro x hx; simp only [D, mkMultiMphfData_dirDeltaOff] at hx ⊢
      rw [List.mem_map] at hx; obtain ⟨t, _, rfl⟩ := hx
      have h1 : ((tables.take t).map fun x => x.deltaBits.length).sum ≤
          Mmphf.deltaAll.length := by
        simp only [Mmphf, mkMultiMphfData_deltaAll, List.length_flatten, List.map_map]
        exact list_sum_take_le tables t (fun x => x.deltaBits.length)
      omega
    · -- `dirDeltaW ≤ 2 * L + 2`
      intro x hx; simp only [D, mkMultiMphfData_dirDeltaW] at hx ⊢
      rw [List.mem_map] at hx; obtain ⟨d', hd', rfl⟩ := hx
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hd'
      have hvalW := (hvalid_tbl t ht).2.1
      have hle_w : (specs[t]'(by simpa [tables] using ht)).valW ≤ 2 * L + 2 := by
        cases t with
        | zero =>
          simp only [specs, List.getElem_cons_zero, specSmall]
          have : Nat.log 2 L ≤ L := Nat.log_le_self 2 L; omega
        | succ u =>
          simp only [specs, List.getElem_cons_succ, List.getElem_map]
          have hu_lt : u < bigBuckets.length := by simp [tables, specs] at ht; omega
          set r0 := bigBuckets[u]'hu_lt
          have hmem_b : r0 ∈ bigBuckets := List.getElem_mem hu_lt
          rw [hbigBuckets_def] at hmem_b
          have hr' := List.mem_range.mp (List.mem_filter.mp hmem_b).1
          have hj := hju_le_L r0 hr'
          simp only [specBigOf, hr', ↓reduceDIte]; omega
      omega
    · -- `nonBigLow + bigLow + deltaAll ≤ m * q + 8 * m * (L + 1)`
      dsimp only [D]; change Low.nonBigLow.length + Low.bigLow.length + Mmphf.deltaAll.length ≤ _
      rw [hMdelta_eq]
      have h1 : specSmall.pairs.length * (2 * (Nat.log 2 L + 1)) ≤ 2 * m * (L + 1) := by
        have ha : specSmall.pairs.length ≤ m := by omega
        have hb : 2 * (Nat.log 2 L + 1) ≤ 2 * (L + 1) := by
          have := Nat.log_le_self 2 L; omega
        calc specSmall.pairs.length * (2 * (Nat.log 2 L + 1))
            ≤ m * (2 * (L + 1)) := Nat.mul_le_mul ha hb
          _ = 2 * m * (L + 1) := by ring
      have h2 : (bigBuckets.map cOf).sum ≤ 2 * m * (L + 1) := by
        have : m ≤ 2 * m * (L + 1) := by nlinarith only [hm_pos, hL]
        omega
      nlinarith only [h1, h2, hlow_cancel]
    · -- (B) `partialRank` bucket-membership & MPHF spec for every `pos < n`
      intro pos hpos
      have hh_lt : pos / 2 ^ q < M :=
        (Nat.div_lt_iff_lt_mul h2q_pos).mpr (lt_of_lt_of_le hpos hn_le_M2q)
      refine ⟨hh_lt, ?_, ?_⟩
      · intro hpr0
        have hHf : H ⟨pos / 2 ^ q, hh_lt⟩ = false := by
          have hnone := ((partialRankVal_eq_iff H ⟨pos / 2 ^ q, hh_lt⟩ 0).2).mpr hpr0
          rw [partialRank1_apply] at hnone
          cases h : H ⟨pos / 2 ^ q, hh_lt⟩ <;> simp_all
        by_contra hft
        have hft' : f ⟨pos, hpos⟩ = true := by cases h : f ⟨pos, hpos⟩ <;> simp_all
        have hrk1 : 1 ≤ rank1 f pos := rank1_pos_of_true f hft'
        have hrk2 : rank1 f pos ≤ m := rank1_le_popcount f pos
        have hs1 : select1 f (rank1 f pos) = some ⟨pos, hpos⟩ :=
          (select1_eq_some_iff f _ _).mpr ⟨hft', rfl⟩
        have hs2 := select1_eq_some_selPos f hrk1 hrk2
        have hsel_eq : selPos f (rank1 f pos) = pos :=
          congrArg Fin.val (Option.some.inj (hs2.symm.trans hs1))
        have hHt : H ⟨pos / 2 ^ q, hh_lt⟩ = true :=
          (hH_true_iff _ _).mpr ⟨rank1 f pos - 1, by omega, by
            dsimp only [hOf, xOf]; rw [show rank1 f pos - 1 + 1 = rank1 f pos by omega, hsel_eq]⟩
        simp [hHf] at hHt
      · intro r1 hpr1 hr1_pos
        have hpr_some := ((partialRankVal_eq_iff H ⟨pos / 2 ^ q, hh_lt⟩ r1).1).mpr
          ⟨by omega, hpr1⟩
        rw [partialRank1_apply] at hpr_some
        have hHt : H ⟨pos / 2 ^ q, hh_lt⟩ = true := by
          cases h : H ⟨pos / 2 ^ q, hh_lt⟩ <;> simp_all
        simp only [hHt, ↓reduceIte, Option.some.injEq] at hpr_some
        have hr1_le : r1 ≤ m' := by
          have h := rank1_le_popcount H (pos / 2 ^ q)
          rw [hpr_some, hm'_eq] at h; exact h
        set r := r1 - 1
        have hr_lt : r < m' := by omega
        have hsel_H : selPos H r1 = pos / 2 ^ q := by
          have hs1 : select1 H r1 = some ⟨pos / 2 ^ q, hh_lt⟩ :=
            (select1_eq_some_iff H r1 _).mpr ⟨hHt, hpr_some⟩
          have hs2 := select1_eq_some_selPos H hr1_pos (hm'_eq.symm ▸ hr1_le)
          exact congrArg Fin.val (Option.some.inj (hs2.symm.trans hs1))
        have hst_r : selPos (listToFinBoolNE cExt) r1 = st r := by dsimp [st]; congr 1; omega
        have hen_r : selPos (listToFinBoolNE cExt) (r1 + 1) = st (r + 1) := by
          dsimp [st]; congr 1; omega
        rw [hst_r, hen_r]
        refine ⟨hr1_le, hst_strict r hr_lt, hst_le_m (r + 1) (by omega), ?_, ?_, ?_, ?_⟩
        · intro i hge hlt
          have hi_m : i < m := lt_of_lt_of_le hlt (hst_le_m (r + 1) (by omega))
          have hrk := (hmem_bucket_iff i hi_m r hr_lt).mp ⟨hge, hlt⟩
          rw [hrk_cExt_eq i hi_m] at hrk
          have hs := hselH_eq i hi_m
          rw [hrk, show r + 1 = r1 by omega, hsel_H] at hs
          exact hs.symm
        · intro hft
          have hrk1 : 1 ≤ rank1 f pos := rank1_pos_of_true f hft
          have hrk2 : rank1 f pos ≤ m := rank1_le_popcount f pos
          have hs1 : select1 f (rank1 f pos) = some ⟨pos, hpos⟩ :=
            (select1_eq_some_iff f _ _).mpr ⟨hft, rfl⟩
          have hs2 := select1_eq_some_selPos f hrk1 hrk2
          have hsel_eq : selPos f (rank1 f pos) = pos :=
            congrArg Fin.val (Option.some.inj (hs2.symm.trans hs1))
          set i := rank1 f pos - 1
          have hi_m : i < m := by omega
          have hxi : xOf i = pos := by
            dsimp [xOf, i]; rw [show rank1 f pos - 1 + 1 = rank1 f pos by omega, hsel_eq]
          have hhi : hOf i = pos / 2 ^ q := by dsimp [hOf]; rw [hxi]
          have hmem := (hmem_bucket_iff i hi_m r hr_lt).mpr (by
            rw [hrk_cExt_eq i hi_m, hhi, hpr_some]; omega)
          exact ⟨i - st r, by omega,
            by rw [show st r + (i - st r) + 1 = i + 1 by omega]; exact hxi⟩
        · -- Small colliding bucket `2 ≤ cOf r < L ^ 2`: table `0`
          intro hc2 hc_lt
          have hc2' : 2 ≤ cOf r := hc2
          have hc_lt' : cOf r < L ^ 2 := hc_lt
          have hr_in : r ∈ (List.range m').filter
              (fun r' => decide (2 ≤ cOf r' ∧ cOf r' < L ^ 2)) :=
            List.mem_filter.mpr ⟨List.mem_range.mpr hr_lt, by simp [hc2', hc_lt']⟩
          refine ⟨?_, ?_⟩
          · dsimp only [D]
            have hsz := (hvalid_tbl 0 (by simp [tables, specs])).1
            rw [hsz]; simp only [specs, List.getElem_cons_zero]
            have hle : cOf r ≤ specSmall.pairs.length := by
              rw [hsmall_len]
              obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hr_in
              have h2 := list_sum_take_add_le
                ((List.range m').filter fun r' => decide (2 ≤ cOf r' ∧ cOf r' < L ^ 2)) hidx cOf
              rw [hget] at h2; omega
            omega
          · intro δ hδ hpos_eq
            dsimp only [D]
            simp only [specs, List.getElem_cons_zero, specSmall, smallCollPairs]
            rw [List.mem_flatMap]
            refine ⟨r, hr_in, List.mem_map.mpr ⟨δ, List.mem_range.mpr hδ, ?_⟩⟩
            dsimp only [zOf, xOf]; rw [hpos_eq]
        · -- Big bucket `L ^ 2 ≤ cOf r`: table `1 + u`
          intro hc_ge
          have hc_ge' : L ^ 2 ≤ cOf r := hc_ge
          have his_t : isBig[r]'(by omega) = true := by simp [hisBig_def, hc_ge']
          have hrkB_eq : rank1 (listToFinBoolNE isBig) r =
              ((List.range r).filter fun r' => decide (L ^ 2 ≤ cOf r')).length + 1 := by
            rw [rank1_listToFinBoolNE isBig (by omega), list_count_true_take_succ isBig (by omega),
              his_t]
            simp only [↓reduceIte]
            have htk : isBig.take r = (List.range r).map fun r' => decide (L ^ 2 ≤ cOf r') := by
              rw [hisBig_def, ← List.map_take, take_range_of_le hr_lt.le]
            rw [htk, count_true_map_range]
          set u := rank1 (listToFinBoolNE isBig) r - 1
          have hu_eq : u = ((List.range r).filter fun r' => decide (L ^ 2 ≤ cOf r')).length := by
            omega
          have hu_lt : u < bigBuckets.length := by
            rw [hu_eq]
            have h1 : List.range m' = List.range r ++ r :: (List.range m').drop (r + 1) := by
              have h2 := (List.take_append_drop r (List.range m')).symm
              rw [take_range_of_le hr_lt.le] at h2
              have h3 : (List.range m').drop r = r :: (List.range m').drop (r + 1) := by
                rw [List.drop_eq_getElem_cons (by simp [hr_lt]), List.getElem_range]
              rwa [h3] at h2
            rw [hbigBuckets_def, h1, List.filter_append, List.filter_cons,
              show decide (L ^ 2 ≤ cOf r) = true by simp [hc_ge']]
            simp
          have hbig_u : bigBuckets[u]'hu_lt = r := by
            have hu_lt' : u < ((List.range m').filter fun r' => decide (L ^ 2 ≤ cOf r')).length :=
              hbigBuckets_def ▸ hu_lt
            have hg := getElem_filter_at_count (List.range m') (fun r' => decide (L ^ 2 ≤ cOf r'))
              (r := r) (by simp [hr_lt]) (by simp [hc_ge'])
              (by simpa only [take_range_of_le hr_lt.le, ← hu_eq] using hu_lt')
            have hget : bigBuckets[u]'hu_lt =
                ((List.range m').filter fun r' => decide (L ^ 2 ≤ cOf r'))[u]'hu_lt' := by
              simp only [hbigBuckets_def]
            rw [hget]
            simpa only [take_range_of_le hr_lt.le, ← hu_eq, List.getElem_range] using hg
          have hnBig_cnt : isBig.count true = bigBuckets.length := hnBig_eq
          refine ⟨show 1 ≤ rank1 (listToFinBoolNE isBig) r by omega,
            show rank1 (listToFinBoolNE isBig) r - 1 < isBig.count true by omega, ?_, ?_⟩
          · dsimp only [D]
            change 1 ≤ (tables[1 + u]'(by simp [tables, specs]; omega)).size
            have hsz := (hvalid_tbl (1 + u) (by simp [tables, specs]; omega)).1
            rw [hsz]
            simp only [specs, show 1 + u = u + 1 by omega, List.getElem_cons_succ,
              List.getElem_map, hbig_u, specBigOf, hr_lt, ↓reduceDIte, List.length_map,
              List.length_range]
            exact hcOf_pos r hr_lt
          · intro δ hδ hpos_eq
            dsimp only [D]
            change (a₀ * (pos % p) % p % (m ^ 2 + 1), δ) ∈
              (specs[1 + u]'(by simp [specs]; omega)).pairs
            simp only [specs, show 1 + u = u + 1 by omega, List.getElem_cons_succ,
              List.getElem_map, hbig_u, specBigOf, hr_lt, ↓reduceDIte, List.mem_map,
              List.mem_range]
            refine ⟨δ, hδ, ?_⟩
            dsimp only [zOf, xOf]; rw [hpos_eq]
  · -- Part 2: Master space bound via `sparseLarge_space_bound`
    have hnBig_le_m : nBig ≤ m :=
      (Nat.le_mul_of_pos_right _ (by nlinarith only [hL])).trans hnBig_L2_le
    have hdir_len : D.bigPrefCount.length + D.bigSaved.length + D.bigUOff.length + D.bigJ.length +
        ((mkMultiMphfData D.tables).dirSize.length + (mkMultiMphfData D.tables).dirMult.length +
          (mkMultiMphfData D.tables).dirOffOneBase.length +
          (mkMultiMphfData D.tables).dirOccRankBase.length +
          (mkMultiMphfData D.tables).dirBucketBase.length +
          (mkMultiMphfData D.tables).dirDeltaOff.length +
          (mkMultiMphfData D.tables).dirDeltaW.length) = 11 * nBig + 8 := by
      simp only [D, Low.hbigPref_len, Low.hbigSaved_len, Low.hbigUOff_len, Low.hbigJ_len,
        mkMultiMphfData_dirSize, mkMultiMphfData_dirMult, mkMultiMphfData_dirOffOneBase,
          mkMultiMphfData_dirOccRankBase, mkMultiMphfData_dirBucketBase,
          mkMultiMphfData_dirDeltaOff, mkMultiMphfData_dirDeltaW,
          List.length_map, List.length_range, tables, specs, List.length_cons]
      have hcnt : Low.isBig.count true = nBig := rfl
      omega
    have hMoff_16m : (mkMultiMphfData D.tables).offBits.length ≤ 16 * m := by
      change Mmphf.offBits.length ≤ 16 * m; omega
    have hMocc_16m : (mkMultiMphfData D.tables).occBits.length ≤ 16 * m := by
      change Mmphf.occBits.length ≤ 16 * m; omega
    have hMhp_16m : (mkMultiMphfData D.tables).hasPair.length ≤ 16 * m := by
      change Mmphf.hasPair.length ≤ 16 * m; omega
    have hMih_16m : (mkMultiMphfData D.tables).isHeavy.length ≤ 16 * m := by
      change Mmphf.isHeavy.length ≤ 16 * m; omega
    have hMoff_d : (mkMultiMphfData D.tables).offBits.length ≤ 12 * (m - m') + 1 + nBig := by
      change Mmphf.offBits.length ≤ 12 * d + 1 + nBig; omega
    have hMocc_d : (mkMultiMphfData D.tables).occBits.length ≤ 4 * (m - m') := by
      change Mmphf.occBits.length ≤ 4 * d; omega
    have hMhp_d : (mkMultiMphfData D.tables).hasPair.length ≤ 8 * (m - m') := by
      change Mmphf.hasPair.length ≤ 8 * d; omega
    have hMih_d : (mkMultiMphfData D.tables).isHeavy.length ≤ 8 * (m - m') := by
      change Mmphf.isHeavy.length ≤ 8 * d; omega
    have hlow_d : D.nonBigLow.length + D.bigLow.length +
        (mkMultiMphfData D.tables).deltaAll.length =
        m * q + (bigBuckets.map cOf).sum + specSmall.pairs.length * (2 * (Nat.log 2 L + 1)) := by
      change Low.nonBigLow.length + Low.bigLow.length + Mmphf.deltaAll.length = _
      rw [hMdelta_eq]; omega
    exact sparseLarge_space_bound D rfl hm_large rfl hm_pos hm'_pos hm'_le_m rfl rfl
      hmK2q_le hn_le_M2q hM2q_lt hM_le_18 hm'_eq hcExt_len hcExt_cnt hisBig_len rfl hnBig_L2_le
      huBig_len_le huBig_len_le_2m (by omega) (by omega)
      hMoff_d hMoff_16m hMocc_d hMocc_16m hMhp_d hMhp_16m hMih_d hMih_16m
      (hMss_le.trans hScoll_le_2d) (hMhs_le.trans hScoll_le_m) hdir_len hlow_d


end Papers.arxiv_1811_01248

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Estrada-Moreno, "On the
   $k$-partition dimension of graphs", arXiv:1805.04966, https://arxiv.org/abs/1805.04966.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1805_04966.PartitionBounds

/-!
# Path Graph Partition Dimensions, $\mathrm{pd}_1(G) = 2$ Characterization, and Star Graphs

This module formalizes under standard Lean axioms the exact $k$-partition dimensions of path
graphs $P_n$, the Chartrand--Salehi--Zhang characterization of $\mathrm{pd}_1(G) = 2$, the helper
twin-separation and major-vertex non-path lemmas, and the exact $1$- and $2$-metric/partition
dimensions of star graphs $K_{1, n}$ ($n \ge 3$) from Section 4 of `arXiv:1805.04966v1`.

## Main declarations

* `Papers.arxiv_1805_04966.kPartitionDim_pathGraph_eq_add_one`,
  `Papers.arxiv_1805_04966.kPartitionDim_pathGraph_two_one`,
  `Papers.arxiv_1805_04966.kPartitionDim_pathGraph_one`,
  `Papers.arxiv_1805_04966.kPartitionDim_one_eq_two_iff_iso_pathGraph`
* `Papers.arxiv_1805_04966.not_mem_same_part_of_isTwin`,
  `Papers.arxiv_1805_04966.not_iso_pathGraph_of_exists_majorVertex`
* `Papers.arxiv_1805_04966.kMetricDim_pathGraph_one`,
  `Papers.arxiv_1805_04966.kMetricDim_cycleGraph_one`,
  `Papers.arxiv_1805_04966.kPartitionDim_cycleGraph_one`,
  `Papers.arxiv_1805_04966.kMetricDim_completeGraph_one`
* `Papers.arxiv_1805_04966.not_iso_pathGraph_starGraph`,
  `Papers.arxiv_1805_04966.exteriorMajorSet_starGraph`,
  `Papers.arxiv_1805_04966.globalVarsigma_starGraph`,
  `Papers.arxiv_1805_04966.kMetricDim_starGraph_one`,
  `Papers.arxiv_1805_04966.kPartitionDim_starGraph_one`,
  `Papers.arxiv_1805_04966.kMetricDim_starGraph_two`,
  `Papers.arxiv_1805_04966.kPartitionDim_starGraph_two`

## Source correspondence

Corresponds to `main.tex` (`arXiv:1805.04966v1`), Section 4:
* Chartrand--Salehi--Zhang characterization (`main.tex:289`):
  `kPartitionDim_one_eq_two_iff_iso_pathGraph`.
* Sharpness at `k = 1` for $P_n$, $C_n$, $K_n$, and $K_{1,n}$ (`main.tex:320`):
  `kMetricDim_pathGraph_one`, `kPartitionDim_pathGraph_one`, `kMetricDim_cycleGraph_one`,
  `kPartitionDim_cycleGraph_one`, `kMetricDim_completeGraph_one` (with
  `kPartitionDim_completeGraph_one` proved in `PartitionBounds`), `kMetricDim_starGraph_one`,
  `kPartitionDim_starGraph_one`.
* Proposition 24 (`main.tex:373-376`) and `main.tex:381`: `kPartitionDim_pathGraph_eq_add_one`,
  `kPartitionDim_pathGraph_two_one`, `kPartitionDim_pathGraph_one`.
* Star graph examples (`main.tex:320, 439`): `kMetricDim_starGraph_one`,
  `kPartitionDim_starGraph_one`, `kMetricDim_starGraph_two`, `kPartitionDim_starGraph_two`.
-/

@[expose] public section

namespace Papers.arxiv_1805_04966

open SimpleGraph

/-! ### 1. Path Graph Partition Dimensions & $\mathrm{pd}_1(G) = 2$ Characterization -/

section PathPartitions

private def pathBlockStart (n k j : ℕ) : ℕ := j * (n / (k + 1)) + min j (n % (k + 1))

private lemma pathBlockStart_zero (n k : ℕ) : pathBlockStart n k 0 = 0 := by simp [pathBlockStart]

private lemma pathBlockStart_top (n k : ℕ) : pathBlockStart n k (k + 1) = n := by
  have hle : n % (k + 1) ≤ k + 1 := (Nat.mod_lt n (Nat.succ_pos k)).le
  rw [pathBlockStart, Nat.min_eq_right hle, Nat.div_add_mod]

private lemma pathBlockStart_lt_succ {n k j : ℕ} (hkn : k + 1 ≤ n) :
    pathBlockStart n k j < pathBlockStart n k (j + 1) := by
  have hq : 1 ≤ n / (k + 1) := Nat.div_pos hkn (Nat.succ_pos k)
  rw [pathBlockStart, pathBlockStart, Nat.add_mul, Nat.one_mul]
  have hmin : min j (n % (k + 1)) ≤ min (j + 1) (n % (k + 1)) := by omega
  omega

private lemma pathBlockStart_strictMono {n k : ℕ} (hkn : k + 1 ≤ n) :
    StrictMono (pathBlockStart n k) :=
  strictMono_nat_of_lt_succ fun _ ↦ pathBlockStart_lt_succ hkn

private lemma exists_interval_mem_of_lt :
    ∀ (m : ℕ) (a : ℕ → ℕ), a 0 = 0 → ∀ {v : ℕ}, v < a m → ∃ j < m, a j ≤ v ∧ v < a (j + 1)
  | 0, _, ha0, _, hv => by rw [ha0] at hv; omega
  | m + 1, a, ha0, v, hv => by
    by_cases hmv : a m ≤ v
    · exact ⟨m, Nat.lt_succ_self m, hmv, hv⟩
    · obtain ⟨j, hj, hlo, hhi⟩ := exists_interval_mem_of_lt m a ha0 (by omega : v < a m)
      exact ⟨j, hj.trans (Nat.lt_succ_self m), hlo, hhi⟩

private def pathBlockPart (n k : ℕ) (j : Fin (k + 1)) : Set (Fin n) :=
  {v : Fin n | pathBlockStart n k j.val ≤ v.val ∧ v.val < pathBlockStart n k (j.val + 1)}

private lemma pathBlockPart_nonempty {n k : ℕ} (hkn : k + 1 ≤ n) (j : Fin (k + 1)) :
    (pathBlockPart n k j).Nonempty := by
  have hlt := pathBlockStart_lt_succ hkn (j := j.val)
  have hj1 : j.val + 1 ≤ k + 1 := j.isLt
  have hle := ((pathBlockStart_strictMono hkn).monotone hj1).trans_eq (pathBlockStart_top n k)
  exact ⟨⟨pathBlockStart n k j.val, by omega⟩, le_rfl, hlt⟩

private lemma pathBlockPart_disjoint {n k : ℕ} (hkn : k + 1 ≤ n) {i j : Fin (k + 1)}
    (hij : i ≠ j) : Disjoint (pathBlockPart n k i) (pathBlockPart n k j) := by
  rw [Set.disjoint_left]; intro v hvi hvj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact absurd (hvi.2.trans_le ((pathBlockStart_strictMono hkn).monotone hlt)) (not_lt.mpr hvj.1)
  · exact absurd (hvj.2.trans_le ((pathBlockStart_strictMono hkn).monotone hgt)) (not_lt.mpr hvi.1)

private lemma pathBlockPart_inj {n k : ℕ} (hkn : k + 1 ≤ n) :
    Function.Injective (pathBlockPart n k) := fun i j heq ↦ by
  by_contra hij; obtain ⟨v, hv⟩ := pathBlockPart_nonempty hkn i
  exact (Set.disjoint_left.mp (pathBlockPart_disjoint hkn hij)) hv (heq ▸ hv)

private lemma setDist_pathBlockPart_eq_of_lt {n k : ℕ} (hkn : k + 1 ≤ n) {i j : Fin (k + 1)}
    (hij : i < j) {x : Fin n} (hx : x ∈ pathBlockPart n k i) :
    setDist (pathGraph n) x (pathBlockPart n k j) = pathBlockStart n k j.val - x.val := by
  have hn1 : 1 ≤ n := by omega
  have hj1 : j.val + 1 ≤ k + 1 := j.isLt
  have hL_lt : pathBlockStart n k j.val < n := (pathBlockStart_lt_succ hkn).trans_le
    (((pathBlockStart_strictMono hkn).monotone hj1).trans_eq (pathBlockStart_top n k))
  have hxL := hx.2.trans_le ((pathBlockStart_strictMono hkn).monotone (by exact Fin.lt_def.mp hij))
  refine le_antisymm ((setDist_le_dist_of_connected (connected_pathGraph hn1)
      (a := x) (v := ⟨pathBlockStart n k j.val, hL_lt⟩) (S := pathBlockPart n k j)
      ⟨le_rfl, pathBlockStart_lt_succ hkn⟩).trans_eq (by rw [dist_pathGraph]; dsimp; omega)) ?_
  rw [le_setDist_iff_of_connected (connected_pathGraph hn1) (pathBlockPart_nonempty hkn j)]
  intro z hz; rw [dist_pathGraph]; have := hz.1; omega

private lemma setDist_pathBlockPart_eq_of_gt {n k : ℕ} (hkn : k + 1 ≤ n) {i j : Fin (k + 1)}
    (hji : j < i) {x : Fin n} (hx : x ∈ pathBlockPart n k i) :
    setDist (pathGraph n) x (pathBlockPart n k j) =
      x.val - (pathBlockStart n k (j.val + 1) - 1) := by
  have hn1 : 1 ≤ n := by omega
  have hj_lt := pathBlockStart_lt_succ hkn (j := j.val)
  have hj1 : j.val + 1 ≤ k + 1 := j.isLt
  have hj_le := ((pathBlockStart_strictMono hkn).monotone hj1).trans_eq (pathBlockStart_top n k)
  have hji' : j.val + 1 ≤ i.val := Fin.lt_def.mp hji
  have hle := (pathBlockStart_strictMono hkn).monotone hji'
  have hRx : pathBlockStart n k (j.val + 1) - 1 < x.val := by have := hx.1; omega
  refine le_antisymm ((setDist_le_dist_of_connected (connected_pathGraph hn1)
      (a := x) (v := ⟨pathBlockStart n k (j.val + 1) - 1, by omega⟩) (S := pathBlockPart n k j)
      ⟨by dsimp; omega, by dsimp; omega⟩).trans_eq (by rw [dist_pathGraph]; dsimp; omega)) ?_
  rw [le_setDist_iff_of_connected (connected_pathGraph hn1) (pathBlockPart_nonempty hkn j)]
  intro z hz; rw [dist_pathGraph]; have := hz.2; omega

private lemma pathBlock_bad_card_le_one {n k : ℕ} (hkn : k + 1 ≤ n) {x y : Fin n} (hxy : x < y)
    {ix iy : Fin (k + 1)} (hix : x ∈ pathBlockPart n k ix) (hiy : y ∈ pathBlockPart n k iy) :
    (Finset.univ.filter fun j : Fin (k + 1) ↦
      setDist (pathGraph n) x (pathBlockPart n k j) =
        setDist (pathGraph n) y (pathBlockPart n k j)).card ≤ 1 := by
  have hconn : (pathGraph n).Connected := connected_pathGraph (by omega)
  have hxyv : x.val < y.val := hxy
  have hixy : ix ≤ iy := by
    by_contra! hlt
    have hlt' : iy.val + 1 ≤ ix.val := Fin.lt_def.mp hlt
    have hle := (pathBlockStart_strictMono hkn).monotone hlt'
    have : y.val < x.val := hiy.2.trans_le (hle.trans hix.1); omega
  have hchar : ∀ j : Fin (k + 1),
      setDist (pathGraph n) x (pathBlockPart n k j) =
        setDist (pathGraph n) y (pathBlockPart n k j) →
      (ix = iy ∧ j = ix) ∨ (ix < j ∧ j < iy ∧
        pathBlockStart n k j.val - x.val = y.val - (pathBlockStart n k (j.val + 1) - 1)) := by
    intro j hj
    rcases lt_trichotomy j ix with hjx | rfl | hxj
    · exfalso; rw [setDist_pathBlockPart_eq_of_gt hkn hjx hix,
        setDist_pathBlockPart_eq_of_gt hkn (hjx.trans_le hixy) hiy] at hj
      have hjx' : j.val + 1 ≤ ix.val := Fin.lt_def.mp hjx
      have hle := (pathBlockStart_strictMono hkn).monotone hjx'
      have hj_lt := pathBlockStart_lt_succ hkn (j := j.val); have := hix.1; omega
    · rcases eq_or_lt_of_le hixy with rfl | hlt
      · exact Or.inl ⟨rfl, rfl⟩
      · exfalso
        have h0 := (setDist_eq_zero_iff_of_connected hconn (pathBlockPart_nonempty hkn j)).mpr hix
        have hyj := (setDist_eq_zero_iff_of_connected hconn
          (pathBlockPart_nonempty hkn j)).mp (hj.symm.trans h0)
        exact (Set.disjoint_left.mp (pathBlockPart_disjoint hkn hlt.ne)) hyj hiy
    · rcases lt_trichotomy j iy with hjy | rfl | hyj
      · refine Or.inr ⟨hxj, hjy, ?_⟩
        rwa [setDist_pathBlockPart_eq_of_lt hkn hxj hix,
          setDist_pathBlockPart_eq_of_gt hkn hjy hiy] at hj
      · exfalso
        have h0 := (setDist_eq_zero_iff_of_connected hconn (pathBlockPart_nonempty hkn j)).mpr hiy
        have hxj' := (setDist_eq_zero_iff_of_connected hconn
          (pathBlockPart_nonempty hkn j)).mp (hj.trans h0)
        exact (Set.disjoint_left.mp (pathBlockPart_disjoint hkn hxj.ne)) hix hxj'
      · exfalso; rw [setDist_pathBlockPart_eq_of_lt hkn (hixy.trans_lt hyj) hix,
          setDist_pathBlockPart_eq_of_lt hkn hyj hiy] at hj
        have hyj' : iy.val + 1 ≤ j.val := Fin.lt_def.mp hyj
        have hle := (pathBlockStart_strictMono hkn).monotone hyj'; have := hiy.2; omega
  have hord : ∀ {j₁ j₂ : Fin (k + 1)}, ix < j₁ → j₁ < j₂ → j₂ < iy →
      pathBlockStart n k j₁.val - x.val = y.val - (pathBlockStart n k (j₁.val + 1) - 1) →
      pathBlockStart n k j₂.val - x.val = y.val - (pathBlockStart n k (j₂.val + 1) - 1) →
      False := by
    intro j₁ j₂ h1x h12 h2y he1 he2
    have hs1 := pathBlockStart_lt_succ hkn (j := j₁.val)
    have hs2 := pathBlockStart_lt_succ hkn (j := j₂.val)
    have h12' : j₁.val + 1 ≤ j₂.val := Fin.lt_def.mp h12
    have h1x' : ix.val + 1 ≤ j₁.val := Fin.lt_def.mp h1x
    have h2y' : j₂.val + 1 ≤ iy.val := Fin.lt_def.mp h2y
    have hmid := (pathBlockStart_strictMono hkn).monotone h12'
    have hx1 := hix.2.trans_le ((pathBlockStart_strictMono hkn).monotone h1x')
    have hy2 := ((pathBlockStart_strictMono hkn).monotone h2y').trans hiy.1
    omega
  rw [Finset.card_le_one]; intro j₁ hj₁ j₂ hj₂; rw [Finset.mem_filter] at hj₁ hj₂
  rcases hchar j₁ hj₁.2 with ⟨heq, rfl⟩ | ⟨h1x, h1y, he1⟩ <;>
    rcases hchar j₂ hj₂.2 with ⟨heq', rfl⟩ | ⟨h2x, h2y, he2⟩
  · rfl
  · exfalso; rw [heq] at h2x; exact absurd h2x (not_lt.mpr h2y.le)
  · exfalso; rw [heq'] at h1x; exact absurd h1x (not_lt.mpr h1y.le)
  · by_contra hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · exact hord h1x h12 h2y he1 he2
    · exact hord h2x h21 h1y he2 he1

/-- For `3 ≤ n` and `1 ≤ k ≤ n - 1`, the $k$-partition dimension of the path graph `pathGraph n`
equals `k + 1`. -/
theorem kPartitionDim_pathGraph_eq_add_one {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    kPartitionDim (pathGraph n) k = k + 1 := by
  classical
  have hkn' : k + 1 ≤ n := by omega
  have hconn : (pathGraph n).Connected := connected_pathGraph (by omega)
  have hnt : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have hlower : k + 1 ≤ kPartitionDim (pathGraph n) k := by
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · exact two_le_kPartitionDim_one (pathGraph n)
    · have hmin : k ≤ minDistinguishingCard (pathGraph n) := by
        rw [minDistinguishingCard_pathGraph hn]; exact hkn
      have hge := le_kPartitionDim_of_le hk2 hmin
      have hne : kPartitionDim (pathGraph n) k ≠ k := fun heq ↦ by
        obtain ⟨-, ⟨f⟩⟩ := (kPartitionDim_eq_self_iff hconn).mp heq
        have hc := (Fintype.card_congr f.toEquiv).symm.trans (Fintype.card_fin n)
        rw [Fintype.card_fin] at hc; omega
      omega
  refine le_antisymm ?_ hlower
  let P : Finset (Set (Fin n)) := Finset.univ.image (pathBlockPart n k)
  have hP_card : P.card ≤ k + 1 := Finset.card_image_le.trans_eq (Fintype.card_fin (k + 1))
  have hblock : ∀ v : Fin n, ∃ j : Fin (k + 1), v ∈ pathBlockPart n k j := fun v ↦ by
    have hv : v.val < pathBlockStart n k (k + 1) := by rw [pathBlockStart_top]; exact v.isLt
    obtain ⟨j, hj, hlo, hhi⟩ :=
      exists_interval_mem_of_lt (k + 1) (pathBlockStart n k) (pathBlockStart_zero n k) hv
    exact ⟨⟨j, hj⟩, hlo, hhi⟩
  have hP_part : Setoid.IsPartition (P : Set (Set (Fin n))) := by
    refine ⟨?_, fun v ↦ ?_⟩
    · intro h0
      simp only [P, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at h0
      obtain ⟨j, hj⟩ := h0; obtain ⟨v, hv⟩ := pathBlockPart_nonempty hkn' j
      exact (hj ▸ hv : v ∈ (∅ : Set (Fin n)))
    · obtain ⟨j, hjv⟩ := hblock v
      refine ⟨pathBlockPart n k j,
        ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j)), hjv⟩, ?_⟩
      rintro S ⟨hSP, hvS⟩
      simp only [P, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hSP
      obtain ⟨j', rfl⟩ := hSP; by_contra hne
      exact (Set.disjoint_left.mp (pathBlockPart_disjoint hkn'
        (fun h ↦ hne (congrArg (pathBlockPart n k) h.symm)))) hjv hvS
  have hP_gen_le : ∀ ⦃x y : Fin n⦄, x ≠ y →
      ∃ F : Finset (Set (Fin n)), (F : Set (Set (Fin n))) ⊆ P ∧ k ≤ F.card ∧
        ∀ S ∈ F, setDist (pathGraph n) x S ≠ setDist (pathGraph n) y S := by
    suffices hmain : ∀ ⦃x y : Fin n⦄, x < y →
        ∃ F : Finset (Set (Fin n)), (F : Set (Set (Fin n))) ⊆ P ∧ k ≤ F.card ∧
          ∀ S ∈ F, setDist (pathGraph n) x S ≠ setDist (pathGraph n) y S by
      intro x y hxy; rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact hmain hlt
      · obtain ⟨F, hFP, hFcard, hFdist⟩ := hmain hgt
        exact ⟨F, hFP, hFcard, fun S hS h ↦ hFdist S hS h.symm⟩
    intro x y hxy; obtain ⟨ix, hix⟩ := hblock x; obtain ⟨iy, hiy⟩ := hblock y
    have hbad_le := pathBlock_bad_card_le_one hkn' hxy hix hiy
    let good := Finset.univ.filter fun j : Fin (k + 1) ↦
      setDist (pathGraph n) x (pathBlockPart n k j) ≠
        setDist (pathGraph n) y (pathBlockPart n k j)
    have hsum : good.card + (Finset.univ.filter fun j : Fin (k + 1) ↦
        setDist (pathGraph n) x (pathBlockPart n k j) =
          setDist (pathGraph n) y (pathBlockPart n k j)).card = k + 1 := by
      simpa [good, Fintype.card_fin] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (k + 1))))
        (p := fun j ↦ setDist (pathGraph n) x (pathBlockPart n k j) ≠
          setDist (pathGraph n) y (pathBlockPart n k j))
    refine ⟨good.image (pathBlockPart n k), fun S hS ↦ ?_, ?_, fun S hS ↦ ?_⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS)
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    · rw [Finset.card_image_of_injective good (pathBlockPart_inj hkn')]; omega
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hS; exact (Finset.mem_filter.mp hj).2
  have hP_gen : IsKPartitionGenerator (pathGraph n) k (P : Set (Set (Fin n))) := by
    rw [isKPartitionGenerator_iff_le]; refine ⟨hP_part, fun x y hxy ↦ ?_⟩
    obtain ⟨F, hFP, hFcard, hFdist⟩ := hP_gen_le hxy
    obtain ⟨F', hF'F, hF'card⟩ := Finset.exists_subset_card_eq hFcard
    refine ⟨F', (Finset.coe_subset.mpr hF'F).trans hFP, hF'card.ge, fun S hS ↦ ?_⟩
    have hSne := Setoid.nonempty_of_mem_partition hP_part (hFP (hF'F hS))
    rw [← coe_setDist_eq_setEDist_of_connected hconn x hSne,
      ← coe_setDist_eq_setEDist_of_connected hconn y hSne, Nat.cast_injective.ne_iff]
    exact hFdist S (hF'F hS)
  exact (kPartitionDim_le_of_isKPartitionGenerator hP_gen).trans hP_card

/-- The $1$-partition dimension of the $2$-vertex path graph equals `2`. -/
theorem kPartitionDim_pathGraph_two_one : kPartitionDim (pathGraph 2) 1 = 2 := by
  rw [pathGraph_two_eq_top, ← completeGraph_eq_top (Fin 2)]
  exact kPartitionDim_completeGraph_one (by decide)

/-- For every `2 ≤ n`, the $1$-partition dimension of `pathGraph n` equals `2`. -/
theorem kPartitionDim_pathGraph_one {n : ℕ} (hn : 2 ≤ n) : kPartitionDim (pathGraph n) 1 = 2 := by
  rcases eq_or_lt_of_le hn with rfl | h3
  · exact kPartitionDim_pathGraph_two_one
  · exact kPartitionDim_pathGraph_eq_add_one h3 le_rfl (by omega)

private lemma exists_walk_split {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) (i : ℕ), i ≤ w.length →
      (∃ w₁ : G.Walk u (w.getVert i), w₁.length = i) ∧
      (∃ w₂ : G.Walk (w.getVert i) v, w₂.length = w.length - i)
  | _, _, .nil, 0, _ => ⟨⟨.nil, rfl⟩, ⟨.nil, rfl⟩⟩
  | _, _, .nil, _ + 1, hi => by simp at hi
  | _, _, .cons hadj w', 0, _ => ⟨⟨.nil, rfl⟩, ⟨.cons hadj w', rfl⟩⟩
  | _, _, .cons hadj w', i + 1, hi => by
    obtain ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ := exists_walk_split w' i (by simp at hi; omega)
    exact ⟨⟨.cons hadj w₁, by simp [hw₁]⟩, ⟨w₂, by simp [hw₂]⟩⟩

private lemma dist_triangle_of_connected {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (a b c : V) : G.dist a c ≤ G.dist a b + G.dist b c := by
  obtain ⟨w₁, hw₁⟩ := hG.exists_walk_length_eq_dist a b
  obtain ⟨w₂, hw₂⟩ := hG.exists_walk_length_eq_dist b c
  simpa [Walk.length_append, hw₁, hw₂] using dist_le (w₁.append w₂)

private lemma setDist_walk_getVert_eq {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {B : Set V} {u v : V} (hv : v ∈ B) (w : G.Walk u v) (hw : w.length = setDist G u B)
    {i : ℕ} (hi : i ≤ w.length) : setDist G (w.getVert i) B = w.length - i := by
  obtain ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ := exists_walk_split w i hi
  refine le_antisymm ((setDist_le_dist_of_connected hG hv).trans ((dist_le w₂).trans_eq hw₂)) ?_
  rw [le_setDist_iff_of_connected hG ⟨v, hv⟩]; intro v' hv'
  have htri := dist_triangle_of_connected hG u (w.getVert i) v'
  have htake : G.dist u (w.getVert i) ≤ i := (dist_le w₁).trans_eq hw₁
  have hbd := setDist_le_dist_of_connected hG (a := u) hv'; omega

private lemma resolved_side_props {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {A B : Set V} (hB : B.Nonempty) (hdisj : Disjoint A B) (hcov : ∀ z : V, z ∈ A ∨ z ∈ B)
    (hres : ∀ ⦃x y : V⦄, x ∈ A → y ∈ A → x ≠ y → setDist G x B ≠ setDist G y B) :
    (∀ ⦃x : V⦄, x ∈ A → 1 ≤ setDist G x B ∧ setDist G x B ≤ A.ncard) ∧
    (∀ ⦃x y : V⦄, x ∈ A → y ∈ A → G.Adj x y →
      setDist G x B = setDist G y B + 1 ∨ setDist G y B = setDist G x B + 1) ∧
    (∀ ⦃x y : V⦄, x ∈ A → y ∈ A → setDist G x B = setDist G y B + 1 → G.Adj x y) ∧
    (∀ ⦃x : V⦄, x ∈ A → setDist G x B = 1 → ∃ y ∈ B, G.Adj x y) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let AFin : Finset V := Finset.univ.filter (· ∈ A)
  have hAcard : AFin.card = A.ncard := by
    have hcoe : (AFin : Set V) = A := by ext z; simp [AFin]
    rw [← Set.ncard_coe_finset, hcoe]
  have hbounds : ∀ ⦃x : V⦄, x ∈ A → 1 ≤ setDist G x B ∧ setDist G x B ≤ A.ncard := by
    intro x hx
    have hpos : 1 ≤ setDist G x B := by
      by_contra! h0; have hz : setDist G x B = 0 := by omega
      rw [setDist_eq_zero_iff_of_connected hG hB] at hz; exact (Set.disjoint_left.mp hdisj) hx hz
    obtain ⟨v, hvB, hv_eq⟩ := exists_mem_setDist_eq x hB
    obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist x v
    have hw_len : w.length = setDist G x B := hw.trans hv_eq.symm
    let g : Fin (setDist G x B) → V := fun i ↦ w.getVert i.val
    have hg_A : ∀ i : Fin (setDist G x B), g i ∈ AFin := fun i ↦ by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, (hcov (g i)).resolve_right fun hBmem ↦ ?_⟩
      have hd := setDist_walk_getVert_eq hG hvB w hw_len (i.isLt.le.trans_eq hw_len.symm)
      rw [(setDist_eq_zero_iff_of_connected hG hB).mpr hBmem, hw_len] at hd
      have := i.isLt; omega
    have hg_inj : Function.Injective g := fun i j hij ↦ by
      have hi := setDist_walk_getVert_eq hG hvB w hw_len (i.isLt.le.trans_eq hw_len.symm)
      have hj := setDist_walk_getVert_eq hG hvB w hw_len (j.isLt.le.trans_eq hw_len.symm)
      change setDist G (g i) B = w.length - i.val at hi
      change setDist G (g j) B = w.length - j.val at hj
      rw [hij] at hi; exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
    have hsub : Finset.univ.image g ⊆ AFin := fun z hz ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact hg_A i
    refine ⟨hpos, ?_⟩
    simpa [Fintype.card_fin, hAcard, Finset.card_image_of_injective _ hg_inj] using
      Finset.card_le_card hsub
  have hadj_diff : ∀ ⦃x y : V⦄, x ∈ A → y ∈ A → G.Adj x y →
      setDist G x B = setDist G y B + 1 ∨ setDist G y B = setDist G x B + 1 := by
    intro x y hx hy hadj
    obtain ⟨vy, hvyB, hvy_eq⟩ := exists_mem_setDist_eq y hB
    obtain ⟨vx, hvxB, hvx_eq⟩ := exists_mem_setDist_eq x hB
    have hxy_le : setDist G x B ≤ setDist G y B + 1 := by
      calc setDist G x B ≤ G.dist x vy := setDist_le_dist_of_connected hG hvyB
        _ ≤ G.dist x y + G.dist y vy := dist_triangle_of_connected hG x y vy
        _ = setDist G y B + 1 := by rw [dist_eq_one_iff_adj.mpr hadj, hvy_eq]; omega
    have hyx_le : setDist G y B ≤ setDist G x B + 1 := by
      calc setDist G y B ≤ G.dist y vx := setDist_le_dist_of_connected hG hvxB
        _ ≤ G.dist y x + G.dist x vx := dist_triangle_of_connected hG y x vx
        _ = setDist G x B + 1 := by rw [dist_eq_one_iff_adj.mpr hadj.symm, hvx_eq]; omega
    have hne := hres hx hy hadj.ne; omega
  have hadj_step : ∀ ⦃x y : V⦄, x ∈ A → y ∈ A → setDist G x B = setDist G y B + 1 → G.Adj x y := by
    intro x y hx hy hdiff
    obtain ⟨v, hvB, hv_eq⟩ := exists_mem_setDist_eq x hB
    obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist x v
    have hw_len : w.length = setDist G x B := hw.trans hv_eq.symm
    have h1_lt : 1 < w.length := by have := (hbounds hy).1; omega
    let z := w.getVert 1
    have hxz : G.Adj x z := by simpa [z] using w.adj_getVert_succ (by omega : 0 < w.length)
    have hz_dist : setDist G z B = setDist G y B := by
      have hz := setDist_walk_getVert_eq hG hvB w hw_len h1_lt.le
      change setDist G z B = w.length - 1 at hz; rw [hw_len] at hz; omega
    have hzA : z ∈ A := (hcov z).resolve_right fun hBmem ↦ by
      rw [(setDist_eq_zero_iff_of_connected hG hB).mpr hBmem] at hz_dist
      have := (hbounds hy).1; omega
    have hzy : z = y := by by_contra hne; exact hres hzA hy hne hz_dist
    exact hzy ▸ hxz
  have hbridge : ∀ ⦃x : V⦄, x ∈ A → setDist G x B = 1 → ∃ y ∈ B, G.Adj x y := fun x _ hd1 ↦ by
    obtain ⟨y, hyB, hy_eq⟩ := exists_mem_setDist_eq x hB
    exact ⟨y, hyB, dist_eq_one_iff_adj.mp (hy_eq.symm.trans hd1)⟩
  exact ⟨hbounds, hadj_diff, hadj_step, hbridge⟩

private lemma resolved_of_two_part_gen {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {P : Finset (Set V)} (hP : IsKPartitionGenerator G 1 (P : Set (Set V)))
    {A B : Set V} (hPeq : P = {A, B}) (hAne : A.Nonempty) :
    ∀ ⦃x y : V⦄, x ∈ A → y ∈ A → x ≠ y → setDist G x B ≠ setDist G y B := by
  have hP_dist := (isKPartitionGenerator_iff_setDist_of_connected hG 1 P).mp hP
  intro x y hx hy hxy; obtain ⟨F, hFP, hFcard, hFdist⟩ := hP_dist.2 hxy
  obtain ⟨T, rfl⟩ := Finset.card_eq_one.mp hFcard
  have hTP : T ∈ (P : Set (Set V)) := hFP (Finset.mem_singleton_self T)
  rw [Finset.mem_coe, hPeq, Finset.mem_insert, Finset.mem_singleton] at hTP
  have hd := hFdist T (Finset.mem_singleton_self T)
  rcases hTP with rfl | rfl
  · exact absurd ((setDist_eq_zero_iff_of_connected hG hAne).mpr hx |>.trans
      ((setDist_eq_zero_iff_of_connected hG hAne).mpr hy).symm) hd
  · exact hd

/-- Chartrand--Salehi--Zhang characterization: a finite connected graph `G` of order `n ≥ 2` has
`kPartitionDim G 1 = 2` if and only if `G` is isomorphic to `pathGraph n`. -/
theorem kPartitionDim_one_eq_two_iff_iso_pathGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    kPartitionDim G 1 = 2 ↔ Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  constructor
  · intro hpd
    have h1 : 1 ≤ minDistinguishingCard G := (two_le_minDistinguishingCard G).trans' (by decide)
    obtain ⟨P, hP, hPcard⟩ := exists_finset_card_eq_kPartitionDim h1; rw [hpd] at hPcard
    obtain ⟨S₁, S₂, h12, hPeq⟩ := Finset.card_eq_two.mp hPcard
    have hS₁P : S₁ ∈ (P : Set (Set V)) := by simp [hPeq]
    have hS₂P : S₂ ∈ (P : Set (Set V)) := by simp [hPeq]
    have hS₁ne := Setoid.nonempty_of_mem_partition hP.1 hS₁P
    have hS₂ne := Setoid.nonempty_of_mem_partition hP.1 hS₂P
    have hdisj : Disjoint S₁ S₂ := hP.1.pairwiseDisjoint hS₁P hS₂P h12
    have hcov : ∀ z : V, z ∈ S₁ ∨ z ∈ S₂ := fun z ↦ by
      obtain ⟨S, ⟨hSP, hzS⟩, -⟩ := hP.1.2 z
      rw [Finset.mem_coe, hPeq, Finset.mem_insert, Finset.mem_singleton] at hSP
      rcases hSP with rfl | rfl <;> [exact Or.inl hzS; exact Or.inr hzS]
    have hres₁ := resolved_of_two_part_gen hG hP hPeq hS₁ne
    have hres₂ := resolved_of_two_part_gen hG hP (hPeq.trans (Finset.pair_comm S₁ S₂)) hS₂ne
    obtain ⟨hb₁, hdiff₁, hstep₁, hbridge₁⟩ := resolved_side_props hG hS₂ne hdisj hcov hres₁
    obtain ⟨hb₂, hdiff₂, hstep₂, _⟩ :=
      resolved_side_props hG hS₁ne hdisj.symm (fun z ↦ (hcov z).symm) hres₂
    let a := S₁.ncard; let b := S₂.ncard
    have hab : a + b = Fintype.card V := by
      have h := Set.ncard_union_add_ncard_inter S₁ S₂ (Set.toFinite S₁) (Set.toFinite S₂)
      have h0 : (S₁ ∩ S₂).ncard = 0 := by rw [hdisj.inter_eq, Set.ncard_empty]
      rw [Set.eq_univ_of_forall (s := S₁ ∪ S₂) hcov, Set.ncard_univ, Nat.card_eq_fintype_card,
        h0] at h
      exact h.symm.trans (Nat.add_zero _)
    let idxFun : V → Fin (Fintype.card V) := fun x ↦
      if hx : x ∈ S₁ then ⟨a - setDist G x S₂, by have := (hb₁ hx).1; omega⟩
      else ⟨a + (setDist G x S₁ - 1), by
        have hx2 := (hcov x).resolve_left hx; have h1 := (hb₂ hx2).1; have h2 := (hb₂ hx2).2
        change setDist G x S₁ ≤ b at h2; omega⟩
    have hidx₁ : ∀ {x}, x ∈ S₁ → (idxFun x).val = a - setDist G x S₂ := fun hx ↦ by
      dsimp only [idxFun]; split_ifs; rfl
    have hidx₂ : ∀ {x}, x ∉ S₁ → (idxFun x).val = a + (setDist G x S₁ - 1) := fun hx ↦ by
      dsimp only [idxFun]; split_ifs; rfl
    have hinj : Function.Injective idxFun := fun x y heq ↦ by
      have hval := congrArg Fin.val heq
      by_cases hx : x ∈ S₁ <;> by_cases hy : y ∈ S₁
      · rw [hidx₁ hx, hidx₁ hy] at hval; have := hb₁ hx; have := hb₁ hy
        by_contra hne; exact hres₁ hx hy hne (by omega)
      · have hy2 := (hcov y).resolve_left hy
        rw [hidx₁ hx, hidx₂ hy] at hval; have := hb₁ hx; have := hb₂ hy2; omega
      · have hx2 := (hcov x).resolve_left hx
        rw [hidx₂ hx, hidx₁ hy] at hval; have := hb₂ hx2; have := hb₁ hy; omega
      · have hx2 := (hcov x).resolve_left hx; have hy2 := (hcov y).resolve_left hy
        rw [hidx₂ hx, hidx₂ hy] at hval; have := hb₂ hx2; have := hb₂ hy2
        by_contra hne; exact hres₂ hx2 hy2 hne (by omega)
    let e : V ≃ Fin (Fintype.card V) := Equiv.ofBijective idxFun
      ((Fintype.bijective_iff_injective_and_card idxFun).mpr ⟨hinj, (Fintype.card_fin _).symm⟩)
    have hset1 : ∀ ⦃u v : V⦄, u ∈ S₁ → v ∈ S₂ → G.Adj u v →
        setDist G u S₂ = 1 ∧ setDist G v S₁ = 1 := fun u v hu hv huv ↦ by
      have hdu := setDist_le_dist_of_connected hG hv (a := u)
      have hdv := setDist_le_dist_of_connected hG hu (a := v)
      rw [dist_eq_one_iff_adj.mpr huv] at hdu; rw [dist_eq_one_iff_adj.mpr huv.symm] at hdv
      have := (hb₁ hu).1; have := (hb₂ hv).1; omega
    have hfwd : ∀ ⦃u v : V⦄, G.Adj u v →
        (idxFun u).val + 1 = (idxFun v).val ∨
          (idxFun v).val + 1 = (idxFun u).val := fun u v huv ↦ by
      by_cases hu : u ∈ S₁ <;> by_cases hv : v ∈ S₁
      · rw [hidx₁ hu, hidx₁ hv]; have := hb₁ hu; have := hb₁ hv
        rcases hdiff₁ hu hv huv with hd | hd <;> omega
      · obtain ⟨hd_u, hd_v⟩ := hset1 hu ((hcov v).resolve_left hv) huv
        rw [hidx₁ hu, hidx₂ hv, hd_u, hd_v]; have := (hb₁ hu).2; omega
      · obtain ⟨hd_v, hd_u⟩ := hset1 hv ((hcov u).resolve_left hu) huv.symm
        rw [hidx₂ hu, hidx₁ hv, hd_u, hd_v]; have := (hb₁ hv).2; omega
      · have hu2 := (hcov u).resolve_left hu; have hv2 := (hcov v).resolve_left hv
        rw [hidx₂ hu, hidx₂ hv]; have := hb₂ hu2; have := hb₂ hv2
        rcases hdiff₂ hu2 hv2 huv with hd | hd <;> omega
    have hbwd : ∀ ⦃u v : V⦄, (idxFun u).val + 1 = (idxFun v).val → G.Adj u v := fun u v huv ↦ by
      by_cases hu : u ∈ S₁ <;> by_cases hv : v ∈ S₁
      · rw [hidx₁ hu, hidx₁ hv] at huv; have := hb₁ hu; have := hb₁ hv
        exact hstep₁ hu hv (by omega)
      · have hv2 := (hcov v).resolve_left hv
        rw [hidx₁ hu, hidx₂ hv] at huv; have := hb₁ hu; have := hb₂ hv2
        obtain ⟨v', hv'2, huv'⟩ := hbridge₁ hu (by omega)
        have hdv' := (hset1 hu hv'2 huv').2
        have hv'v : v' = v := by by_contra hne; exact hres₂ hv'2 hv2 hne (by omega)
        exact hv'v ▸ huv'
      · have hu2 := (hcov u).resolve_left hu
        rw [hidx₂ hu, hidx₁ hv] at huv; have := hb₂ hu2; have := hb₁ hv; omega
      · have hu2 := (hcov u).resolve_left hu; have hv2 := (hcov v).resolve_left hv
        rw [hidx₂ hu, hidx₂ hv] at huv; have := hb₂ hu2; have := hb₂ hv2
        exact (hstep₂ hv2 hu2 (by omega)).symm
    refine ⟨⟨e, fun {x y} ↦ ?_⟩⟩; rw [pathGraph_adj]
    exact ⟨fun h ↦ h.elim (fun h' ↦ hbwd h') (fun h' ↦ (hbwd h').symm), fun h ↦ hfwd h⟩
  · rintro ⟨f⟩; rw [kPartitionDim_eq_of_iso f 1]; exact kPartitionDim_pathGraph_one hcard

end PathPartitions

/-! ### 2. Star Graphs $K_{1, n}$ -/

section StarGraphs

private lemma dist_starGraph_center_left {n : ℕ} {v : Fin (n + 1)} (hv : v ≠ 0) :
    (starGraph (0 : Fin (n + 1))).dist 0 v = 1 :=
  dist_eq_one_iff_adj.mpr (starGraph_center_adj hv.symm)

private lemma dist_starGraph_leaf_leaf {n : ℕ} {u v : Fin (n + 1)} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : u ≠ v) : (starGraph (0 : Fin (n + 1))).dist u v = 2 := by
  have hle : (starGraph (0 : Fin (n + 1))).dist u v ≤ 2 :=
    dist_le (Walk.cons (starGraph_center_adj' hu.symm)
      (Walk.cons (starGraph_center_adj hv.symm) .nil))
  have hlt : 1 < (starGraph (0 : Fin (n + 1))).dist u v :=
    (connected_starGraph 0).one_lt_dist_of_ne_of_not_adj huv (by simp [starGraph_adj, hu, hv])
  omega

private lemma isTwin_starGraph_leaves {n : ℕ} {u v : Fin (n + 1)} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : u ≠ v) : (starGraph (0 : Fin (n + 1))).IsTwin u v := by
  rw [isTwin_iff_forall_adj_of_ne]; refine ⟨huv, fun w hwu hwv ↦ ?_⟩
  simp [starGraph_adj, hu, hv, hwu.symm, hwv.symm]

private lemma degree_pathGraph_le_two (m : ℕ) (v : Fin m) : (pathGraph m).degree v ≤ 2 := by
  classical
  by_contra! h3; rw [← card_neighborFinset_eq_degree] at h3
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨a, b, c, hab, hac, hbc, hTeq⟩ := Finset.card_eq_three.mp hTcard
  have ha : (pathGraph m).Adj v a :=
    (mem_neighborFinset _ _ _).mp (hTsub (hTeq ▸ Finset.mem_insert_self a _))
  have hb : (pathGraph m).Adj v b := (mem_neighborFinset _ _ _).mp (hTsub (hTeq ▸ by simp))
  have hc : (pathGraph m).Adj v c := (mem_neighborFinset _ _ _).mp (hTsub (hTeq ▸ by simp))
  rw [pathGraph_adj] at ha hb hc
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
  · exact hab (Fin.ext (by omega))
  · exact hab (Fin.ext (by omega))
  · exact hac (Fin.ext (by omega))
  · exact hbc (Fin.ext (by omega))
  · exact hbc (Fin.ext (by omega))
  · exact hac (Fin.ext (by omega))
  · exact hab (Fin.ext (by omega))
  · exact hab (Fin.ext (by omega))

/-- In any `k`-partition generator with `1 ≤ k`, no part can contain two twin vertices. -/
theorem not_mem_same_part_of_isTwin {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    {P : Set (Set V)} (hP : IsKPartitionGenerator G k P) {S : Set V} (hSP : S ∈ P) {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (htw : G.IsTwin u v) : False := by
  have hP1 := hP.mono_k hk
  obtain ⟨F, hFP, hFcard, hFdist⟩ := hP1.2 htw.ne
  obtain ⟨T, rfl⟩ := Finset.card_eq_one.mp hFcard
  have hTP : T ∈ P := hFP (Finset.mem_singleton_self T)
  have hne := hFdist T (Finset.mem_singleton_self T)
  obtain ⟨z, hzD, hzT⟩ := distinguishingSet_inter_nonempty_of_setEDist_ne hP1 hTP hne
  rw [(isTwin_iff_distinguishingSet_eq_pair htw.ne).mp htw] at hzD
  have hzS : z ∈ S := by rcases hzD with rfl | rfl <;> assumption
  have hTS : T = S := Setoid.eq_of_mem_eqv_class hP.1.2 hTP hzT hSP hzS; subst hTS
  exact hne ((setEDist_eq_zero_of_mem hu).trans (setEDist_eq_zero_of_mem hv).symm)

/-- Any finite graph admitting a major vertex (`3 ≤ degree`) is not isomorphic to `pathGraph n`.
-/
theorem not_iso_pathGraph_of_exists_majorVertex {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (h : ∃ v : V, IsMajorVertex G v) :
    ¬ Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  rintro ⟨f⟩
  obtain ⟨v, hv⟩ := h
  have hdeg_path := degree_pathGraph_le_two (Fintype.card V) (f v)
  have hiso := f.degree_eq v
  rw [isMajorVertex_def] at hv
  omega

/-- For `3 ≤ n`, `starGraph (0 : Fin (n + 1))` is not isomorphic to `pathGraph (n + 1)`. -/
theorem not_iso_pathGraph_starGraph {n : ℕ} (hn : 3 ≤ n) :
    ¬ Nonempty (starGraph (0 : Fin (n + 1)) ≃g pathGraph (n + 1)) := by
  have hmaj : ∃ v : Fin (n + 1), IsMajorVertex (starGraph (0 : Fin (n + 1))) v := by
    refine ⟨0, ?_⟩
    rw [isMajorVertex_def, degree_starGraph_center, Fintype.card_fin]
    omega
  have h := not_iso_pathGraph_of_exists_majorVertex hmaj
  rwa [Fintype.card_fin] at h

/-- For `3 ≤ n`, the exterior major vertex set of `starGraph (0 : Fin (n + 1))` is `{0}`. -/
theorem exteriorMajorSet_starGraph {n : ℕ} (hn : 3 ≤ n) :
    exteriorMajorSet (starGraph (0 : Fin (n + 1))) = {0} := by
  have hmaj : ∀ v : Fin (n + 1), IsMajorVertex (starGraph (0 : Fin (n + 1))) v ↔ v = 0 := by
    intro v; rw [isMajorVertex_def]
    by_cases hv : v = 0
    · subst hv; rw [degree_starGraph_center, Fintype.card_fin]; simp; omega
    · rw [degree_starGraph_of_ne_center hv]; simp [hv]
  have hterm : ∀ u w : Fin (n + 1), IsTerminalOf (starGraph (0 : Fin (n + 1))) u w ↔
      u ≠ 0 ∧ w = 0 := fun u w ↦ by
    rw [isTerminalOf_def]
    refine ⟨fun ⟨hdeg, hmw, _, _⟩ ↦ ⟨fun h ↦ ?_, (hmaj w).mp hmw⟩, ?_⟩
    · subst h; rw [degree_starGraph_center, Fintype.card_fin] at hdeg; omega
    · rintro ⟨hu, rfl⟩
      exact ⟨degree_starGraph_of_ne_center hu, (hmaj 0).mpr rfl,
        connected_starGraph 0 u 0, fun w' hw' hne ↦ absurd ((hmaj w').mp hw') hne⟩
  ext w; rw [mem_exteriorMajorSet_iff, hmaj w]
  refine ⟨fun ⟨rfl, _⟩ ↦ rfl, fun h ↦ ?_⟩; subst h
  have hset : terminalVertices (starGraph (0 : Fin (n + 1))) 0 = ({0}ᶜ : Set (Fin (n + 1))) := by
    ext u; simp [hterm u 0]
  refine ⟨rfl, ?_⟩
  rw [terminalDegree_def, hset, Set.ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin,
    Set.ncard_singleton]; omega

/-- For `3 ≤ n`, the global $\varsigma$-parameter of `starGraph (0 : Fin (n + 1))` equals `2`. -/
theorem globalVarsigma_starGraph {n : ℕ} (hn : 3 ≤ n) :
    globalVarsigma (starGraph (0 : Fin (n + 1))) = 2 := by
  have hM := exteriorMajorSet_starGraph hn
  have hterm : terminalVertices (starGraph (0 : Fin (n + 1))) 0 = ({0}ᶜ : Set (Fin (n + 1))) := by
    ext u; rw [mem_terminalVertices_iff, isTerminalOf_def]; constructor
    · rintro ⟨hdeg, -⟩ hu; subst hu; rw [degree_starGraph_center, Fintype.card_fin] at hdeg; omega
    · intro hu
      refine ⟨degree_starGraph_of_ne_center hu, ?_, connected_starGraph 0 u 0, fun w' hw' hne ↦ ?_⟩
      · rw [isMajorVertex_def, degree_starGraph_center, Fintype.card_fin]; omega
      · rw [isMajorVertex_def, degree_starGraph_of_ne_center hne] at hw'; omega
  have hloc : localVarsigma (starGraph (0 : Fin (n + 1))) 0 = 2 := by
    let u₁ : Fin (n + 1) := ⟨1, by omega⟩; let u₂ : Fin (n + 1) := ⟨2, by omega⟩
    have hu₁ : u₁ ∈ terminalVertices (starGraph (0 : Fin (n + 1))) 0 := by
      rw [hterm]; simp [u₁, Fin.ext_iff]
    have hu₂ : u₂ ∈ terminalVertices (starGraph (0 : Fin (n + 1))) 0 := by
      rw [hterm]; simp [u₂, Fin.ext_iff]
    have hle := localVarsigma_le_add_dist hu₁ hu₂ (by simp [u₁, u₂, Fin.ext_iff])
    rw [SimpleGraph.dist_comm (G := starGraph 0) (u := u₁) (v := 0),
      dist_starGraph_center_left (by simp [u₁, Fin.ext_iff]),
      dist_starGraph_center_left (by simp [u₂, Fin.ext_iff])] at hle
    have hge : 2 ≤ localVarsigma (starGraph (0 : Fin (n + 1))) 0 := by
      obtain ⟨u, hu, v, hv, huv, heq⟩ := exists_mem_terminalVertices_localVarsigma
        (G := starGraph (0 : Fin (n + 1))) (by rw [hM]; rfl)
      rw [hterm] at hu hv; rw [← heq, SimpleGraph.dist_comm (G := starGraph 0) (u := u) (v := 0),
        dist_starGraph_center_left hu, dist_starGraph_center_left hv]
    exact le_antisymm hle hge
  obtain ⟨w, hw, hw_eq⟩ := exists_mem_exteriorMajorSet_globalVarsigma
    (G := starGraph (0 : Fin (n + 1))) (by rw [hM]; exact ⟨0, rfl⟩)
  rw [hM] at hw; cases hw; exact hw_eq.symm.trans hloc

/-- For `3 ≤ n`, `kMetricDim (starGraph (0 : Fin (n + 1))) 1 = n - 1`. -/
theorem kMetricDim_starGraph_one {n : ℕ} (hn : 3 ≤ n) :
    kMetricDim (starGraph (0 : Fin (n + 1))) 1 = n - 1 := by
  have : Nontrivial (Fin (n + 1)) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  let S₀ : Finset (Fin (n + 1)) := (Finset.univ.erase (0 : Fin (n + 1))).erase ⟨1, by omega⟩
  have hS₀card : S₀.card = n - 1 := by
    have h1 : (⟨1, by omega⟩ : Fin (n + 1)) ∈ Finset.univ.erase 0 :=
      Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, Fintype.card_fin]; omega
  have hS₀gen : IsKMetricGenerator (starGraph (0 : Fin (n + 1))) 1 (S₀ : Set (Fin (n + 1))) := by
    rw [isKMetricGenerator_one_iff, (connected_starGraph 0).isMetricGenerator_iff_dist]
    intro x y hxy
    by_cases hx : x ∈ (S₀ : Set (Fin (n + 1)))
    · exact ⟨x, hx, by
        rw [SimpleGraph.dist_self]; exact ((connected_starGraph 0).pos_dist_of_ne hxy).ne⟩
    · by_cases hy : y ∈ (S₀ : Set (Fin (n + 1)))
      · exact ⟨y, hy, by
          rw [SimpleGraph.dist_self]
          exact ((connected_starGraph 0).pos_dist_of_ne hxy.symm).ne.symm⟩
      · let w : Fin (n + 1) := ⟨2, by omega⟩
        have hw : w ∈ (S₀ : Set (Fin (n + 1))) := by simp [S₀, w, Fin.ext_iff]
        have hx01 : x = 0 ∨ x = ⟨1, by omega⟩ := by
          simp only [S₀, Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Finset.mem_univ,
            Set.mem_singleton_iff, not_and, not_not] at hx; tauto
        have hy01 : y = 0 ∨ y = ⟨1, by omega⟩ := by
          simp only [S₀, Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Finset.mem_univ,
            Set.mem_singleton_iff, not_and, not_not] at hy; tauto
        refine ⟨w, hw, ?_⟩
        have hw0 : w ≠ 0 := by simp [w, Fin.ext_iff]
        have hw1 : w ≠ ⟨1, by omega⟩ := by simp [w, Fin.ext_iff]
        rcases hx01 with rfl | rfl <;> rcases hy01 with rfl | rfl
        · exact (hxy rfl).elim
        · rw [SimpleGraph.dist_comm (G := starGraph 0) (u := w) (v := 0),
            dist_starGraph_center_left hw0,
            dist_starGraph_leaf_leaf hw0 (by simp [Fin.ext_iff]) hw1]; decide
        · rw [dist_starGraph_leaf_leaf hw0 (by simp [Fin.ext_iff]) hw1,
            SimpleGraph.dist_comm (G := starGraph 0) (u := w) (v := 0),
            dist_starGraph_center_left hw0]; decide
        · exact (hxy rfl).elim
  refine le_antisymm ((kMetricDim_le_of_isKMetricGenerator hS₀gen).trans_eq hS₀card) ?_
  have h1 : 1 ≤ minDistinguishingCard (starGraph (0 : Fin (n + 1))) :=
    (two_le_minDistinguishingCard _).trans' (by decide)
  obtain ⟨S, hScard, hS⟩ := exists_finset_card_eq_kMetricDim h1
  rw [isKMetricGenerator_one_iff] at hS
  let L := Finset.univ.erase (0 : Fin (n + 1))
  have hLcard : L.card = n := by simp [L]
  have hdiff : (L \ S).card ≤ 1 := by
    rw [Finset.card_le_one]; intro u hu v hv
    rw [Finset.mem_sdiff, Finset.mem_erase] at hu hv; by_contra huv
    obtain ⟨w, hwS, hwu⟩ :=
      hS.inter_pair_nonempty_of_isTwin (isTwin_starGraph_leaves hu.1.1 hv.1.1 huv)
    rcases hwu with rfl | rfl <;> [exact hu.2 hwS; exact hv.2 hwS]
  have hsub : L ⊆ S ∪ (L \ S) := fun x hx ↦ by by_cases hxS : x ∈ S <;> simp [hx, hxS]
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le S (L \ S))
  omega

/-- For `3 ≤ n`, `kPartitionDim (starGraph (0 : Fin (n + 1))) 1 = n`. -/
theorem kPartitionDim_starGraph_one {n : ℕ} (hn : 3 ≤ n) :
    kPartitionDim (starGraph (0 : Fin (n + 1))) 1 = n := by
  classical
  have : Nontrivial (Fin (n + 1)) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have hupper : kPartitionDim (starGraph (0 : Fin (n + 1))) 1 ≤ n := by
    have hbd := kPartitionDim_one_le_kMetricDim_one_add_one (starGraph (0 : Fin (n + 1)))
    rw [kMetricDim_starGraph_one hn] at hbd; omega
  refine le_antisymm hupper ?_
  have h1 : 1 ≤ minDistinguishingCard (starGraph (0 : Fin (n + 1))) :=
    (two_le_minDistinguishingCard _).trans' (by decide)
  obtain ⟨P, hP, hcard⟩ := exists_finset_card_eq_kPartitionDim h1; rw [← hcard]
  let partOf : Fin (n + 1) → Set (Fin (n + 1)) := fun v ↦ Classical.choose (hP.1.2 v).exists
  have hpart_mem : ∀ v, partOf v ∈ P := fun v ↦ (Classical.choose_spec (hP.1.2 v).exists).1
  have hv_mem : ∀ v, v ∈ partOf v := fun v ↦ (Classical.choose_spec (hP.1.2 v).exists).2
  let L := Finset.univ.erase (0 : Fin (n + 1))
  have hinj : Set.InjOn partOf (L : Set (Fin (n + 1))) := fun u hu v hv heq ↦ by
    rw [Finset.mem_coe, Finset.mem_erase] at hu hv; by_contra huv
    exact not_mem_same_part_of_isTwin le_rfl hP (Finset.mem_coe.mpr (hpart_mem u))
      (hv_mem u) (heq ▸ hv_mem v) (isTwin_starGraph_leaves hu.1 hv.1 huv)
  have hsub : L.image partOf ⊆ P := fun S hS ↦ by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hS; exact hpart_mem v
  have hLcard : L.card = n := by simp [L]
  calc n = L.card := hLcard.symm
    _ = (L.image partOf).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ P.card := Finset.card_le_card hsub

/-- For `3 ≤ n`, `kMetricDim (starGraph (0 : Fin (n + 1))) 2 = n`. -/
theorem kMetricDim_starGraph_two {n : ℕ} (hn : 3 ≤ n) :
    kMetricDim (starGraph (0 : Fin (n + 1))) 2 = n := by
  have : Nontrivial (Fin (n + 1)) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  let L := Finset.univ.erase (0 : Fin (n + 1))
  have hLcard : L.card = n := by simp [L]
  have hLgen : IsKMetricGenerator (starGraph (0 : Fin (n + 1))) 2 (L : Set (Fin (n + 1))) := by
    rw [isKMetricGenerator_two_iff,
      (connected_starGraph 0).isFaultTolerantMetricGenerator_iff_exists_two_dist]
    have hzero : ∀ y : Fin (n + 1), 0 ≠ y → ∃ u ∈ (L : Set _), ∃ v ∈ (L : Set _), u ≠ v ∧
        (starGraph (0 : Fin (n + 1))).dist u 0 ≠ (starGraph (0 : Fin (n + 1))).dist u y ∧
        (starGraph (0 : Fin (n + 1))).dist v 0 ≠ (starGraph (0 : Fin (n + 1))).dist v y := by
      intro y h0y; have hy0 := h0y.symm
      have hcard2 : 1 < (L.erase y).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ y⟩), hLcard]; omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard2
      rw [Finset.mem_erase, Finset.mem_erase] at hu hv
      refine ⟨u, Finset.mem_coe.mpr (Finset.mem_erase.mpr hu.2),
        v, Finset.mem_coe.mpr (Finset.mem_erase.mpr hv.2), huv, ?_, ?_⟩
      · rw [SimpleGraph.dist_comm (G := starGraph 0) (u := u) (v := 0),
          dist_starGraph_center_left hu.2.1, dist_starGraph_leaf_leaf hu.2.1 hy0 hu.1]; decide
      · rw [SimpleGraph.dist_comm (G := starGraph 0) (u := v) (v := 0),
          dist_starGraph_center_left hv.2.1, dist_starGraph_leaf_leaf hv.2.1 hy0 hv.1]; decide
    intro x y hxy; by_cases hx0 : x = 0
    · subst hx0; exact hzero y hxy
    · by_cases hy0 : y = 0
      · subst hy0; obtain ⟨u, hu, v, hv, huv, h1, h2⟩ := hzero x hxy.symm
        exact ⟨u, hu, v, hv, huv, h1.symm, h2.symm⟩
      · refine ⟨x, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩),
          y, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ y⟩), hxy, ?_, ?_⟩
        · rw [SimpleGraph.dist_self, dist_starGraph_leaf_leaf hx0 hy0 hxy]; decide
        · rw [dist_starGraph_leaf_leaf hy0 hx0 hxy.symm, SimpleGraph.dist_self]; decide
  refine le_antisymm ((kMetricDim_le_of_isKMetricGenerator hLgen).trans_eq hLcard) ?_
  obtain ⟨F, hFcard, hF⟩ := exists_finset_card_eq_kMetricDim
    (two_le_minDistinguishingCard (starGraph (0 : Fin (n + 1))))
  rw [isKMetricGenerator_two_iff] at hF
  have hLsub : L ⊆ F := fun v hv ↦ by
    rw [Finset.mem_erase] at hv
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr hv), hLcard]; omega)
    rw [Finset.mem_erase, Finset.mem_erase] at hu
    exact hF.twinVertices_subset ⟨u, isTwin_starGraph_leaves hv.1 hu.2.1 hu.1.symm⟩
  have hle := Finset.card_le_card hLsub; omega

/-- For `3 ≤ n`, `kPartitionDim (starGraph (0 : Fin (n + 1))) 2 = n`. -/
theorem kPartitionDim_starGraph_two {n : ℕ} (hn : 3 ≤ n) :
    kPartitionDim (starGraph (0 : Fin (n + 1))) 2 = n := by
  classical
  have : Nontrivial (Fin (n + 1)) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have h2 := two_le_minDistinguishingCard (starGraph (0 : Fin (n + 1)))
  have hlower : n ≤ kPartitionDim (starGraph (0 : Fin (n + 1))) 2 :=
    calc n = kPartitionDim (starGraph (0 : Fin (n + 1))) 1 := (kPartitionDim_starGraph_one hn).symm
      _ ≤ kPartitionDim (starGraph (0 : Fin (n + 1))) 2 := kPartitionDim_mono (by decide) h2
  refine le_antisymm ?_ hlower
  let a1 : Fin (n + 1) := ⟨1, by omega⟩
  let rest := (Finset.univ.erase (0 : Fin (n + 1))).erase a1
  let P : Finset (Set (Fin (n + 1))) :=
    insert ({(0 : Fin (n + 1)), a1} : Set (Fin (n + 1))) (rest.image fun v ↦ ({v} : Set _))
  have hrest_card : rest.card = n - 1 := by
    have h1 : a1 ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
      Finset.mem_erase.mpr ⟨by simp [a1, Fin.ext_iff], Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, Fintype.card_fin]; omega
  have hP_card : P.card ≤ n := by
    have h1 : P.card ≤ (rest.image fun v ↦ ({v} : Set (Fin (n + 1)))).card + 1 :=
      Finset.card_insert_le _ _
    have h2 : (rest.image fun v ↦ ({v} : Set (Fin (n + 1)))).card ≤ rest.card :=
      Finset.card_image_le
    omega
  have hP_part : Setoid.IsPartition (P : Set (Set (Fin (n + 1)))) := by
    refine ⟨?_, fun v ↦ ?_⟩
    · intro h0; simp only [P, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
        Set.mem_image] at h0
      rcases h0 with h0 | ⟨v, -, hv0⟩
      · exact (h0.symm ▸ (by simp) : (0 : Fin (n + 1)) ∈ (∅ : Set (Fin (n + 1))))
      · exact Set.singleton_ne_empty v hv0
    · by_cases hv01 : v = 0 ∨ v = a1
      · refine ⟨{0, a1}, ⟨Finset.mem_coe.mpr (Finset.mem_insert_self _ _), by
            rcases hv01 with rfl | rfl <;> simp⟩, fun S ⟨hSP, hvS⟩ ↦ ?_⟩
        simp only [P, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image] at hSP
        rcases hSP with rfl | ⟨w, hw, rfl⟩
        · rfl
        · have hvw : v = w := Set.mem_singleton_iff.mp hvS; subst hvw
          simp only [rest, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hw
          rcases hv01 with rfl | rfl <;> [exact (hw.2 rfl).elim; exact (hw.1 rfl).elim]
      · push Not at hv01; have hv_rest : v ∈ rest := by simp [rest, hv01.1, hv01.2]
        refine ⟨{v}, ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ hv_rest)), Set.mem_singleton v⟩, fun S ⟨hSP, hvS⟩ ↦ ?_⟩
        simp only [P, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image] at hSP
        rcases hSP with rfl | ⟨w, -, rfl⟩
        · simp [hv01.1, hv01.2] at hvS
        · rw [Set.mem_singleton_iff.mp hvS]
  have hP_gen : IsKPartitionGenerator (starGraph (0 : Fin (n + 1))) 2 (P : Set (Set _)) := by
    rw [isKPartitionGenerator_iff_same_part_of_le_two _ le_rfl]
    refine ⟨hP_part, fun S hSP x y hx hy hxy ↦ ?_⟩
    simp only [P, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image] at hSP
    rcases hSP with rfl | ⟨w, -, rfl⟩
    · let v₂ : Fin (n + 1) := ⟨2, by omega⟩; let v₃ : Fin (n + 1) := ⟨3, by omega⟩
      have hv₂ : v₂ ∈ rest := by simp [rest, v₂, a1, Fin.ext_iff]
      have hv₃ : v₃ ∈ rest := by simp [rest, v₃, a1, Fin.ext_iff]
      have h23 : ({v₂} : Set (Fin (n + 1))) ≠ {v₃} := fun h ↦ by
        have := Set.singleton_eq_singleton_iff.mp h; simp [v₂, v₃, Fin.ext_iff] at this
      have h01 : (x = 0 ∧ y = a1) ∨ (x = a1 ∧ y = 0) := by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact (hxy rfl).elim | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
      refine ⟨{{v₂}, {v₃}}, fun T hT ↦ ?_, Finset.card_pair h23, fun T hT ↦ ?_⟩
      · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hT
        rcases hT with rfl | rfl <;> exact Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by assumption)))
      · have hdist : ∀ v ∈ rest, setEDist (starGraph (0 : Fin (n + 1))) x {v} ≠
            setEDist (starGraph (0 : Fin (n + 1))) y {v} := fun v hv ↦ by
          simp only [rest, Finset.mem_erase, Finset.mem_univ, and_true] at hv
          rw [setEDist_singleton, setEDist_singleton,
            ← (connected_starGraph 0 _ _).coe_dist_eq_edist,
            ← (connected_starGraph 0 _ _).coe_dist_eq_edist, Nat.cast_injective.ne_iff]
          rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [dist_starGraph_center_left hv.2,
              dist_starGraph_leaf_leaf (by simp [a1, Fin.ext_iff]) hv.2 hv.1.symm]; decide
          · rw [dist_starGraph_leaf_leaf (by simp [a1, Fin.ext_iff]) hv.2 hv.1.symm,
              dist_starGraph_center_left hv.2]; decide
        rcases Finset.mem_insert.mp hT with rfl | hT'
        · exact hdist v₂ hv₂
        · rw [Finset.mem_singleton.mp hT']; exact hdist v₃ hv₃
    · exact (hxy ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)).elim
  exact (kPartitionDim_le_of_isKPartitionGenerator hP_gen).trans hP_card

end StarGraphs

/-! ### 3. Sharpness of $\mathrm{pd}_1(G) \le \dim_1(G) + 1$ on $P_n$, $C_n$, and $K_n$ -/

section SharpnessOne

private lemma le_kMetricDim_of_le {V : Type*} [Finite V] [Nontrivial V] {G : SimpleGraph V}
    {k : ℕ} (hk : k ≤ minDistinguishingCard G) : k ≤ kMetricDim G k := by
  obtain ⟨S, hScard, hS⟩ := exists_finset_card_eq_kMetricDim hk
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  obtain ⟨T, hTS, rfl, _⟩ := hS hxy
  exact hScard ▸ Finset.card_le_card (Finset.coe_subset.mp hTS)

/-- For `2 ≤ n`, the $1$-metric dimension of `pathGraph n` equals `1`. -/
theorem kMetricDim_pathGraph_one {n : ℕ} (hn : 2 ≤ n) : kMetricDim (pathGraph n) 1 = 1 := by
  have hnt : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have hconn : (pathGraph n).Connected := connected_pathGraph (by omega)
  let s₀ : Fin n := ⟨0, by omega⟩
  have hgen : IsKMetricGenerator (pathGraph n) 1 (({s₀} : Finset (Fin n)) : Set (Fin n)) := by
    rw [isKMetricGenerator_one_iff, hconn.isMetricGenerator_iff_dist]
    intro x y hxy
    refine ⟨s₀, by simp, ?_⟩
    rw [dist_pathGraph, dist_pathGraph]
    dsimp [s₀]
    intro heq
    exact hxy (Fin.ext (by omega))
  have hle : kMetricDim (pathGraph n) 1 ≤ ({s₀} : Finset (Fin n)).card :=
    kMetricDim_le_of_isKMetricGenerator hgen
  refine le_antisymm (hle.trans_eq (Finset.card_singleton s₀)) ?_
  have h1 : 1 ≤ minDistinguishingCard (pathGraph n) :=
    (two_le_minDistinguishingCard (pathGraph n)).trans' (by decide)
  exact le_kMetricDim_of_le h1

/-- For `2 ≤ n`, the $1$-metric dimension of `completeGraph (Fin n)` equals `n - 1`. -/
theorem kMetricDim_completeGraph_one {n : ℕ} (hn : 2 ≤ n) :
    kMetricDim (completeGraph (Fin n)) 1 = n - 1 := by
  have hnt : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  let S₀ : Finset (Fin n) := Finset.univ.erase ⟨0, by omega⟩
  have hS₀card : S₀.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hgen : IsKMetricGenerator (completeGraph (Fin n)) 1 (S₀ : Set (Fin n)) := by
    rw [isKMetricGenerator_one_iff]
    intro x y hxy
    by_cases hx : x ∈ S₀
    · exact ⟨x, Finset.mem_coe.mpr hx, left_mem_distinguishingSet hxy⟩
    · refine ⟨y, Finset.mem_coe.mpr ?_, right_mem_distinguishingSet hxy⟩
      simp only [S₀, Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hx ⊢
      intro hy
      exact hxy (hx.trans hy.symm)
  refine le_antisymm ((kMetricDim_le_of_isKMetricGenerator hgen).trans_eq hS₀card) ?_
  have h1 : 1 ≤ minDistinguishingCard (completeGraph (Fin n)) :=
    (two_le_minDistinguishingCard (completeGraph (Fin n))).trans' (by decide)
  obtain ⟨S, hScard, hS⟩ := exists_finset_card_eq_kMetricDim h1
  rw [isKMetricGenerator_one_iff] at hS
  have hcompl : (Finset.univ \ S).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_sdiff] at hx hy
    by_contra hxy
    have htw : (completeGraph (Fin n)).IsTwin x y := by
      rw [isTwin_iff_forall_adj_of_ne]
      exact ⟨hxy, fun w hwx hwy ↦ by simp [completeGraph, hwx.symm, hwy.symm]⟩
    obtain ⟨z, hzS, hzx⟩ := hS.inter_pair_nonempty_of_isTwin htw
    rcases hzx with rfl | rfl <;> [exact hx.2 hzS; exact hy.2 hzS]
  have hsub : Finset.univ ⊆ S ∪ (Finset.univ \ S) := fun x hx ↦ by
    by_cases hxS : x ∈ S
    · exact Finset.mem_union_left _ hxS
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le S (Finset.univ \ S))
  rw [Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- For `3 ≤ n`, the $1$-metric dimension of `cycleGraph n` equals `2`. -/
theorem kMetricDim_cycleGraph_one {n : ℕ} (hn : 3 ≤ n) : kMetricDim (cycleGraph n) 1 = 2 := by
  have : NeZero n := ⟨by omega⟩
  have hnt : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  let s₀ : Fin n := ⟨0, by omega⟩
  let s₁ : Fin n := ⟨1, by omega⟩
  have hgen :
      IsKMetricGenerator (cycleGraph n) 1 (({s₀, s₁} : Finset (Fin n)) : Set (Fin n)) := by
    rw [isKMetricGenerator_one_iff]
    intro x y hxy
    by_cases hx0 : s₀ ∈ distinguishingSet (cycleGraph n) x y
    · exact ⟨s₀, by simp, hx0⟩
    · by_cases hx1 : s₁ ∈ distinguishingSet (cycleGraph n) x y
      · exact ⟨s₁, by simp, hx1⟩
      · exfalso
        rw [notMem_distinguishingSet_cycleGraph_iff hxy] at hx0 hx1
        have h02 : s₀ + s₀ = s₁ + s₁ := hx0.trans hx1.symm
        have hval := congrArg Fin.val h02
        simp only [Fin.val_add, s₀, s₁, Nat.add_zero, Nat.zero_mod,
          Nat.mod_eq_of_lt (by omega : 2 < n)] at hval
        omega
  have hupper : kMetricDim (cycleGraph n) 1 ≤ 2 :=
    (kMetricDim_le_of_isKMetricGenerator hgen).trans Finset.card_le_two
  refine le_antisymm hupper ?_
  have h1 : 1 ≤ minDistinguishingCard (cycleGraph n) :=
    (two_le_minDistinguishingCard (cycleGraph n)).trans' (by decide)
  obtain ⟨S, hScard, hS⟩ := exists_finset_card_eq_kMetricDim h1
  rw [isKMetricGenerator_one_iff] at hS
  by_contra! hlt
  have hS_pos : 0 < S.card := by rw [hScard]; exact le_kMetricDim_of_le h1
  have hS_eq1 : S.card = 1 := by omega
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hS_eq1
  let x : Fin n := v + 1
  let y : Fin n := v - 1
  have hxy : x ≠ y := by
    intro heq
    have h2 : (1 : Fin n) + 1 = 0 := by
      calc (1 : Fin n) + 1 = (v + 1) - (v - 1) := by abel
        _ = 0 := sub_eq_zero.mpr heq
    have hval := congrArg Fin.val h2
    rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n),
      Nat.mod_eq_of_lt (by omega : 1 + 1 < n), Fin.val_zero] at hval
    omega
  obtain ⟨z, hzS, hzD⟩ := hS hxy
  rw [Finset.mem_coe, Finset.mem_singleton] at hzS
  subst hzS
  have hnot := (notMem_distinguishingSet_cycleGraph_iff hxy).mpr (by dsimp [x, y]; abel :
    z + z = x + y)
  exact hnot hzD

/-- For `3 ≤ n`, the $1$-partition dimension of `cycleGraph n` equals `3`. -/
theorem kPartitionDim_cycleGraph_one {n : ℕ} (hn : 3 ≤ n) :
    kPartitionDim (cycleGraph n) 1 = 3 := by
  have : NeZero n := ⟨by omega⟩
  have hnt : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have hupper : kPartitionDim (cycleGraph n) 1 ≤ 3 := by
    have hbd := kPartitionDim_one_le_kMetricDim_one_add_one (cycleGraph n)
    rwa [kMetricDim_cycleGraph_one hn] at hbd
  have hlower : 2 ≤ kPartitionDim (cycleGraph n) 1 := two_le_kPartitionDim_one (cycleGraph n)
  have hne2 : kPartitionDim (cycleGraph n) 1 ≠ 2 := by
    intro heq
    rw [kPartitionDim_one_eq_two_iff_iso_pathGraph (connected_cycleGraph (by omega))
      (by simp; omega), Fintype.card_fin] at heq
    obtain ⟨f⟩ := heq
    let c₀ : Fin n := f.symm ⟨0, by omega⟩
    have hdeg_path : (pathGraph n).degree ⟨0, by omega⟩ ≤ 1 := by
      classical
      have hsub :
          (pathGraph n).neighborFinset ⟨0, by omega⟩ ⊆ ({⟨1, by omega⟩} : Finset (Fin n)) :=
        fun w hw ↦ by
          rw [mem_neighborFinset, pathGraph_adj] at hw
          rw [Finset.mem_singleton]
          refine Fin.ext ?_
          rcases hw with h | h <;> dsimp only at h ⊢ <;> omega
      rw [← card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
    have hdeg_cyc : 2 ≤ (cycleGraph n).degree c₀ := by
      classical
      have h12 : c₀ + 1 ≠ c₀ - 1 := by
        intro heq'
        have h2 : (1 : Fin n) + 1 = 0 := by
          calc (1 : Fin n) + 1 = (c₀ + 1) - (c₀ - 1) := by abel
            _ = 0 := sub_eq_zero.mpr heq'
        have hval := congrArg Fin.val h2
        rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt (by omega : 1 + 1 < n), Fin.val_zero] at hval
        omega
      have h1mod : (1 : Fin n).val = 1 := by
        rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)]
      have hneg1 : (-(1 : Fin n)).val = n - 1 := by
        have h1ne0 : (1 : Fin n) ≠ 0 := fun h ↦ by
          have hv := congrArg Fin.val h
          rw [h1mod, Fin.val_zero] at hv
          omega
        simp only [Fin.val_neg, h1ne0, ite_false, h1mod]
      have hadj1 : (cycleGraph n).Adj c₀ (c₀ + 1) := by
        rw [← dist_eq_one_iff_adj, dist_cycleGraph, cycleDist_def]
        have h1 : c₀ + 1 - c₀ = 1 := by abel
        have h2 : c₀ - (c₀ + 1) = -(1 : Fin n) := by abel
        rw [h1, h2, hneg1, h1mod]
        exact Nat.min_eq_left (by omega)
      have hadj2 : (cycleGraph n).Adj c₀ (c₀ - 1) := by
        rw [← dist_eq_one_iff_adj, dist_cycleGraph, cycleDist_def]
        have h1 : c₀ - 1 - c₀ = -(1 : Fin n) := by abel
        have h2 : c₀ - (c₀ - 1) = 1 := by abel
        rw [h1, h2, hneg1, h1mod]
        exact Nat.min_eq_right (by omega)
      have hsub :
          ({c₀ + 1, c₀ - 1} : Finset (Fin n)) ⊆ (cycleGraph n).neighborFinset c₀ := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact (mem_neighborFinset _ _ _).mpr hadj1
        · rw [Finset.mem_singleton.mp hw']; exact (mem_neighborFinset _ _ _).mpr hadj2
      rw [← card_neighborFinset_eq_degree]
      exact (Finset.card_pair h12).symm.trans_le (Finset.card_le_card hsub)
    have hiso : (cycleGraph n).degree c₀ = (pathGraph n).degree ⟨0, by omega⟩ := by
      rw [← f.degree_eq c₀, show f c₀ = ⟨0, by omega⟩ from f.apply_symm_apply _]
    omega
  omega

end SharpnessOne

end Papers.arxiv_1805_04966

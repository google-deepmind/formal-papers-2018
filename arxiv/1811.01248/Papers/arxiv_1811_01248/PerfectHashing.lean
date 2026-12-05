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

public import Papers.arxiv_1811_01248.RamBitArena
public import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chebyshev Primes, FKS Perfect Hashing, and Sharp Binomial Entropy Lower Bounds

This module provides the elementary number-theoretic and hashing primitives supporting the sparse
regime (Regime 2) of Lemma 2 (`lemma:rrr`, `main.tex:171-174`) in Dmitry Kosolobov and Nikita
Sivukhin, *Compressed Multiple Pattern Matching* (`arXiv:1811.01248`).

## Main results

* `Papers.arxiv_1811_01248.two_pow_half_le_primorial`: Chebyshev lower bound
  `2 ^ (N / 2) ≤ primorial N` for `N ≥ 2 ^ 20`.
* `Papers.arxiv_1811_01248.exists_injective_prime`: existence of an injective prime modulus
  `p ≤ max (2 ^ 20) (2 * s ^ 2 * (Nat.log 2 U + 1) + 4)` on any `s`-element subset of `[0, U)`.
* `Papers.arxiv_1811_01248.exists_fks_level1_inj`: 1-level universal multiplicative hashing into
  `tbl ≥ s ^ 2` slots.
* `Papers.arxiv_1811_01248.exists_fks_bucket_mult`: 2-level FKS first-level bucketing with
  `∑ c_u ^ 2 ≤ 3 * m`.
* `Papers.arxiv_1811_01248.logb_two_choose_ge`: sharp lower bound on `log₂ C(n, m)` with
  explicit `m log₂(n / m) + m log₂ e` leading terms.
-/

public section

namespace Papers.arxiv_1811_01248

/-! ## Chebyshev primorial lower bound and injective prime modulus -/

private theorem aux_lin16_le_pow {m : ℕ} (hm : 10 ≤ m) :
    16 * (2 * m + 3) ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h10 : m = 9
    · subst h10; norm_num
    · have := ih (by omega)
      rw [Nat.pow_succ]; omega

/-- Chebyshev primorial lower bound: for every `N ≥ 2 ^ 20`, `2 ^ (N / 2) ≤ primorial N`. -/
theorem two_pow_half_le_primorial {N : ℕ} (hN : 2 ^ 20 ≤ N) :
    2 ^ (N / 2) ≤ primorial N := by
  set k := Nat.log 2 N
  have hk20 : 20 ≤ k := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hN
  have h2k_le : 2 ^ k ≤ N := two_pow_log_le (by omega)
  have hN_lt : N < 2 ^ (k + 1) := lt_two_pow_log_succ N
  have hlog_N1 : Nat.log 2 (N + 1) + 1 ≤ k + 2 := by
    have hlt : N + 1 < 2 ^ (k + 2) := by
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
    have := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt
    omega
  have hsqrtN_le : Real.sqrt (N : ℝ) ≤ (2 : ℝ) ^ (k / 2 + 1) := by
    have hsq : (N : ℝ) ≤ ((2 : ℝ) ^ (k / 2 + 1)) ^ 2 := by
      have hnat : N ≤ (2 ^ (k / 2 + 1)) ^ 2 := by
        rw [← Nat.pow_mul]
        exact hN_lt.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast hnat
    calc Real.sqrt (N : ℝ) ≤ Real.sqrt (((2 : ℝ) ^ (k / 2 + 1)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (2 : ℝ) ^ (k / 2 + 1) := Real.sqrt_sq (by positivity)
  have hlogN_le : Real.log (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
    have h1 : Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (k + 1)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hN_lt.le)
    rwa [Real.log_pow] at h1
  have hlogN1_le : Real.log ((N : ℝ) + 1) ≤ ((k + 2 : ℕ) : ℝ) * Real.log 2 := by
    have hlt : N + 1 ≤ 2 ^ (k + 2) := by
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
    have h1 : Real.log ((N : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (k + 2)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hlt)
    rwa [Real.log_pow] at h1
  have hnat_err : (k + 2) + 2 * 2 ^ (k / 2 + 1) * (k + 1) ≤ N / 2 := by
    have hlin : 16 * (k + 2) ≤ 2 ^ (k / 2) := by
      have h1 := aux_lin16_le_pow (m := k / 2) (by omega)
      have h2 : k + 2 ≤ 2 * (k / 2) + 3 := by omega
      exact (Nat.mul_le_mul_left 16 h2).trans h1
    have hmul : 16 * (k + 2) * 2 ^ (k / 2) ≤ 2 ^ k := by
      calc 16 * (k + 2) * 2 ^ (k / 2)
          ≤ 2 ^ (k / 2) * 2 ^ (k / 2) := Nat.mul_le_mul_right _ hlin
        _ = 2 ^ (k / 2 + k / 2) := (Nat.pow_add _ _ _).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2pow : 2 ^ (k / 2 + 1) = 2 * 2 ^ (k / 2) := by rw [Nat.pow_succ]; ring
    have h1 : (k + 2) + 2 * 2 ^ (k / 2 + 1) * (k + 1) ≤ 8 * (k + 2) * 2 ^ (k / 2) := by
      rw [h2pow]
      have hpos : 1 ≤ 2 ^ (k / 2) := Nat.one_le_two_pow
      have ha : k + 2 ≤ (k + 2) * 2 ^ (k / 2) := Nat.le_mul_of_pos_right _ hpos
      have hb : 2 * (2 * 2 ^ (k / 2)) * (k + 1) ≤ 4 * ((k + 2) * 2 ^ (k / 2)) := by
        have hle : k + 1 ≤ k + 2 := Nat.le_succ _
        calc 2 * (2 * 2 ^ (k / 2)) * (k + 1)
            = 4 * ((k + 1) * 2 ^ (k / 2)) := by ring
          _ ≤ 4 * ((k + 2) * 2 ^ (k / 2)) :=
              Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hle)
      have h8 : 8 * (k + 2) * 2 ^ (k / 2) = 8 * ((k + 2) * 2 ^ (k / 2)) := by ring
      omega
    have h16 : 2 * (8 * (k + 2) * 2 ^ (k / 2)) = 16 * (k + 2) * 2 ^ (k / 2) := by ring
    omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have herr_R : Real.log ((N : ℝ) + 1) + 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤
      ((N / 2 : ℕ) : ℝ) * Real.log 2 := by
    have hterm : 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤
        2 * (2 : ℝ) ^ (k / 2 + 1) * (((k + 1 : ℕ) : ℝ) * Real.log 2) := by
      have h1 : 2 * Real.sqrt (N : ℝ) ≤ 2 * (2 : ℝ) ^ (k / 2 + 1) := by linarith
      exact mul_le_mul h1 hlogN_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
        (by positivity)
    have hnatR : (((k + 2 : ℕ) : ℝ) + 2 * (2 : ℝ) ^ (k / 2 + 1) * ((k + 1 : ℕ) : ℝ)) ≤
        ((N / 2 : ℕ) : ℝ) := by exact_mod_cast hnat_err
    have hmulR := mul_le_mul_of_nonneg_right hnatR hlog2_pos.le
    linarith
  have htheta := Chebyshev.theta_ge N
  have htheta_eq : Chebyshev.theta (N : ℝ) = Real.log (primorial N : ℝ) := by
    simpa [Nat.floor_natCast] using Chebyshev.theta_eq_log_primorial (N : ℝ)
  have hhalf_le : ((N / 2 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (primorial N : ℝ) := by
    have hN2 : ((N / 2 : ℕ) : ℝ) + ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by
      have : N / 2 + N / 2 ≤ N := by omega
      exact_mod_cast this
    have hN_mul : ((N / 2 : ℕ) : ℝ) * Real.log 2 + ((N / 2 : ℕ) : ℝ) * Real.log 2 ≤
        (N : ℝ) * Real.log 2 := by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right hN2 hlog2_pos.le
    rw [← htheta_eq]
    linarith
  have hlog_pow : Real.log ((2 : ℝ) ^ (N / 2)) ≤ Real.log (primorial N : ℝ) := by
    rwa [Real.log_pow]
  have hprim_pos : (0 : ℝ) < (primorial N : ℝ) := by exact_mod_cast primorial_pos N
  have hreal : ((2 : ℝ) ^ (N / 2)) ≤ (primorial N : ℝ) :=
    (Real.log_le_log_iff (by positivity) hprim_pos).mp hlog_pow
  exact_mod_cast hreal

/-- For every `D ≥ 1`, there exists a prime `p ≤ max (2 ^ 20) (2 * (Nat.log 2 D + 2))` not
dividing `D`. -/
theorem exists_prime_not_dvd {D : ℕ} (hD : 1 ≤ D) :
    ∃ p, Nat.Prime p ∧ p ≤ max (2 ^ 20) (2 * (Nat.log 2 D + 2)) ∧ ¬ (p ∣ D) := by
  set N := max (2 ^ 20) (2 * (Nat.log 2 D + 2))
  by_contra hall
  push Not at hall
  have hprim_dvd : primorial N ∣ D := by
    rw [primorial]
    refine Finset.prod_primes_dvd D (fun p hp => (Finset.mem_filter.mp hp).2.prime) ?_
    intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hp_le : p ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_mem.1)
    exact hall p hp_mem.2 hp_le
  have hprim_le : primorial N ≤ D := Nat.le_of_dvd hD hprim_dvd
  have hD_lt : D < 2 ^ (Nat.log 2 D + 1) := lt_two_pow_log_succ D
  have hpow_le : 2 ^ (Nat.log 2 D + 1) ≤ 2 ^ (N / 2) :=
    Nat.pow_le_pow_right (by norm_num)
      (by have : 2 * (Nat.log 2 D + 2) ≤ N := le_max_right _ _; omega)
  have hcheb : 2 ^ (N / 2) ≤ primorial N := two_pow_half_le_primorial (le_max_left _ _)
  omega

/-- For any finite set `S ⊆ [0, U)` of size `s`, there exists a prime
`p ≤ max (2 ^ 20) (2 * (s ^ 2 * (Nat.log 2 U + 1) + 2))` modulo which `S` is injective. -/
theorem exists_injective_prime (S : Finset ℕ) {U : ℕ} (hU : ∀ x ∈ S, x < U) :
    ∃ p, Nat.Prime p ∧ p ≤ max (2 ^ 20) (2 * (S.card ^ 2 * (Nat.log 2 U + 1) + 2)) ∧
      Set.InjOn (fun x => x % p) (S : Set ℕ) := by
  set P : Finset (ℕ × ℕ) := (S ×ˢ S).filter fun xy => xy.2 < xy.1
  set D : ℕ := ∏ xy ∈ P, (xy.1 - xy.2)
  have hD_pos : 1 ≤ D := by
    refine Finset.one_le_prod fun xy hxy => ?_
    have hlt := (Finset.mem_filter.mp hxy).2
    omega
  have hP_card : P.card ≤ S.card ^ 2 := by
    calc P.card ≤ (S ×ˢ S).card := Finset.card_filter_le _ _
      _ = S.card * S.card := Finset.card_product S S
      _ = S.card ^ 2 := (sq _).symm
  have hD_lt : D < 2 ^ (S.card ^ 2 * (Nat.log 2 U + 1)) ∨ D = 1 := by
    by_cases hPe : P = ∅
    · right; simp [D, hPe]
    · left
      have hfactor : ∀ xy ∈ P, xy.1 - xy.2 < 2 ^ (Nat.log 2 U + 1) := by
        intro xy hxy
        have hmem := Finset.mem_filter.mp hxy
        have hx := (Finset.mem_product.mp hmem.1).1
        have hlt := lt_two_pow_log_succ U
        have := hU xy.1 hx
        omega
      have hprod_lt : D < (2 ^ (Nat.log 2 U + 1)) ^ P.card := by
        have hne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hPe
        have haux : ∀ (T : Finset (ℕ × ℕ)), T.Nonempty →
            (∀ xy ∈ T, xy.1 - xy.2 < 2 ^ (Nat.log 2 U + 1)) →
            ∏ xy ∈ T, (xy.1 - xy.2) < (2 ^ (Nat.log 2 U + 1)) ^ T.card := by
          intro T hTne hTlt
          induction hTne using Finset.Nonempty.cons_induction with
          | singleton a => simpa using hTlt a (Finset.mem_singleton_self a)
          | cons a s ha hs ih =>
            rw [Finset.prod_cons, Finset.card_cons, Nat.pow_succ']
            have ha_lt := hTlt a (Finset.mem_cons_self a s)
            have hs_lt := ih (fun xy hxy => hTlt xy (Finset.mem_cons_of_mem hxy))
            exact Nat.mul_lt_mul_of_lt_of_lt ha_lt hs_lt
        exact haux P hne hfactor
      rw [← Nat.pow_mul, Nat.mul_comm] at hprod_lt
      exact lt_of_lt_of_le hprod_lt
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hP_card))
  have hlogD : Nat.log 2 D ≤ S.card ^ 2 * (Nat.log 2 U + 1) := by
    rcases hD_lt with hlt | h1
    · exact Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt)
    · rw [h1, Nat.log_one_right]; exact Nat.zero_le _
  obtain ⟨p, hp, hp_le, hndvd⟩ := exists_prime_not_dvd hD_pos
  refine ⟨p, hp, hp_le.trans (max_le_max_left _ (by omega)), ?_⟩
  intro x hx y hy hmod
  dsimp only at hmod
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : (y, x) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, hlt⟩
    have hdvd_diff : p ∣ (y - x) := by
      have h1 := Nat.div_add_mod y p
      have h2 := Nat.div_add_mod x p
      have hq : p * (x / p) ≤ p * (y / p) := Nat.mul_le_mul_left p (Nat.div_le_div_right hlt.le)
      refine ⟨y / p - x / p, ?_⟩
      rw [Nat.mul_sub]; omega
    exact hndvd (hdvd_diff.trans (Finset.dvd_prod_of_mem _ hmem))
  · have hmem : (x, y) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hgt⟩
    have hdvd_diff : p ∣ (x - y) := by
      have h1 := Nat.div_add_mod x p
      have h2 := Nat.div_add_mod y p
      have hq : p * (y / p) ≤ p * (x / p) := Nat.mul_le_mul_left p (Nat.div_le_div_right hgt.le)
      refine ⟨x / p - y / p, ?_⟩
      rw [Nat.mul_sub]; omega
    exact hndvd (hdvd_diff.trans (Finset.dvd_prod_of_mem _ hmem))

/-! ## Universal multiplicative hashing and 2-level FKS bucketing -/

private theorem card_mul_mod_dvd_le {p d tbl : ℕ} (hp : Nat.Prime p)
    (hd1 : 1 ≤ d) (hdp : d < p) (_htbl : 1 ≤ tbl) :
    ((Finset.Ico 1 p).filter fun a => ((a * d) % p) % tbl = 0).card ≤ (p - 1) / tbl := by
  -- Bijection `a ↦ (a * d) % p` from `Ico 1 p` into `{r ∈ Ico 1 p | r % tbl = 0}`
  have hcard_eq : ((Finset.Ico 1 p).filter fun a => ((a * d) % p) % tbl = 0).card ≤
      ((Finset.Ico 1 p).filter fun r => r % tbl = 0).card := by
    refine Finset.card_le_card_of_injOn (fun a => (a * d) % p) ?_ ?_
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha ⊢
      have hpos : 0 < (a * d) % p := by
        by_contra h0
        have hdvd : p ∣ a * d := Nat.dvd_of_mod_eq_zero (by omega)
        rcases hp.dvd_mul.mp hdvd with hpa | hpd
        · exact absurd (Nat.le_of_dvd (by omega) hpa) (by omega)
        · exact absurd (Nat.le_of_dvd (by omega) hpd) (by omega)
      exact ⟨⟨hpos, Nat.mod_lt _ hp.pos⟩, ha.2⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha₁ ha₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdvd : p ∣ (a₂ - a₁) * d := by
          rw [Nat.sub_mul]
          have h1 := Nat.div_add_mod (a₂ * d) p
          have h2 := Nat.div_add_mod (a₁ * d) p
          have hle : a₁ * d ≤ a₂ * d := Nat.mul_le_mul_right d hlt.le
          have hq : p * (a₁ * d / p) ≤ p * (a₂ * d / p) :=
            Nat.mul_le_mul_left p (Nat.div_le_div_right hle)
          refine ⟨a₂ * d / p - a₁ * d / p, ?_⟩
          rw [Nat.mul_sub]; omega
        rcases hp.dvd_mul.mp hdvd with hsub | hpd
        · exact absurd (Nat.le_of_dvd (by omega) hsub) (by omega)
        · exact absurd (Nat.le_of_dvd (by omega) hpd) (by omega)
      · have hdvd : p ∣ (a₁ - a₂) * d := by
          rw [Nat.sub_mul]
          have h1 := Nat.div_add_mod (a₁ * d) p
          have h2 := Nat.div_add_mod (a₂ * d) p
          have hle : a₂ * d ≤ a₁ * d := Nat.mul_le_mul_right d hgt.le
          have hq : p * (a₂ * d / p) ≤ p * (a₁ * d / p) :=
            Nat.mul_le_mul_left p (Nat.div_le_div_right hle)
          refine ⟨a₁ * d / p - a₂ * d / p, ?_⟩
          rw [Nat.mul_sub]; omega
        rcases hp.dvd_mul.mp hdvd with hsub | hpd
        · exact absurd (Nat.le_of_dvd (by omega) hsub) (by omega)
        · exact absurd (Nat.le_of_dvd (by omega) hpd) (by omega)
  have hmult : ((Finset.Ico 1 p).filter fun r => r % tbl = 0).card ≤ (p - 1) / tbl := by
    have hinj : ((Finset.Ico 1 p).filter fun r => r % tbl = 0).card ≤
        (Finset.Ico 1 ((p - 1) / tbl + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun r => r / tbl) ?_ ?_
      · intro r hr
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hr ⊢
        have hr_eq : tbl * (r / tbl) = r := by have := Nat.div_add_mod r tbl; omega
        have hpos : 1 ≤ r / tbl :=
          Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hr_eq; omega
        have hle : r / tbl ≤ (p - 1) / tbl := Nat.div_le_div_right (by omega)
        omega
      · intro r₁ hr₁ r₂ hr₂ heq
        dsimp only at heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hr₁ hr₂
        have h1 := Nat.div_add_mod r₁ tbl
        have h2 := Nat.div_add_mod r₂ tbl
        rw [← heq] at h2
        omega
    simpa using hinj
  exact hcard_eq.trans hmult

private theorem hash_collision_implies_dvd {p tbl a x y : ℕ}
    (hp : Nat.Prime p) (hx : x < p) (hy : y < p) (hxy : x ≠ y)
    (ha1 : 1 ≤ a) (hap : a < p)
    (hcoll : ((a * x) % p) % tbl = ((a * y) % p) % tbl) :
    ((a * ((x + p - y) % p)) % p) % tbl = 0 ∨
      ((a * ((y + p - x) % p)) % p) % tbl = 0 := by
  have hne : (a * x) % p ≠ (a * y) % p := by
    intro heq
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hdvd : p ∣ a * (y - x) := by
        rw [Nat.mul_sub]
        have h1 := Nat.div_add_mod (a * y) p
        have h2 := Nat.div_add_mod (a * x) p
        have hq : a * x / p ≤ a * y / p := Nat.div_le_div_right (Nat.mul_le_mul_left a hlt.le)
        refine ⟨a * y / p - a * x / p, ?_⟩
        rw [Nat.mul_sub]; omega
      rcases hp.dvd_mul.mp hdvd with hpa | hpd
      · exact absurd (Nat.le_of_dvd (by omega) hpa) (by omega)
      · exact absurd (Nat.le_of_dvd (by omega) hpd) (by omega)
    · have hdvd : p ∣ a * (x - y) := by
        rw [Nat.mul_sub]
        have h1 := Nat.div_add_mod (a * x) p
        have h2 := Nat.div_add_mod (a * y) p
        have hq : a * y / p ≤ a * x / p := Nat.div_le_div_right (Nat.mul_le_mul_left a hgt.le)
        refine ⟨a * x / p - a * y / p, ?_⟩
        rw [Nat.mul_sub]; omega
      rcases hp.dvd_mul.mp hdvd with hpa | hpd
      · exact absurd (Nat.le_of_dvd (by omega) hpa) (by omega)
      · exact absurd (Nat.le_of_dvd (by omega) hpd) (by omega)
  have hmod_sub : ∀ u v, u < p → v < p → (a * v) % p < (a * u) % p →
      (a * ((u + p - v) % p)) % p = (a * u) % p - (a * v) % p := by
    intro u v hu hv hlt
    have heq_mod : (a * ((u + p - v) % p)) % p = (a * (u + p - v)) % p := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [heq_mod]
    have hdiff_lt : (a * u) % p - (a * v) % p < p := by
      have := Nat.mod_lt (a * u) hp.pos; omega
    have hcong : (a * (u + p - v)) % p = ((a * u) % p - (a * v) % p) % p := by
      have hplus : a * (u + p - v) + a * v = a * u + a * p := by
        have hle : v ≤ u + p := by omega
        calc a * (u + p - v) + a * v = a * ((u + p - v) + v) := (Nat.mul_add _ _ _).symm
          _ = a * (u + p) := by rw [Nat.sub_add_cancel hle]
          _ = a * u + a * p := Nat.mul_add _ _ _
      have h1 := Nat.div_add_mod (a * u) p
      have h2 := Nat.div_add_mod (a * v) p
      have h3 := Nat.div_add_mod (a * (u + p - v)) p
      have h4 : (a * (u + p - v) + a * v) % p = (a * u) % p := by
        rw [hplus, Nat.add_mul_mod_self_right]
      have h5 : ((a * (u + p - v)) % p + (a * v) % p) % p = (a * u) % p := by
        rw [← Nat.add_mod, h4]
      have hlt1 := Nat.mod_lt (a * (u + p - v)) hp.pos
      have hlt2 := Nat.mod_lt (a * v) hp.pos
      have hlt3 := Nat.mod_lt (a * u) hp.pos
      by_cases hsum : (a * (u + p - v)) % p + (a * v) % p < p
      · rw [Nat.mod_eq_of_lt hsum] at h5
        rw [Nat.mod_eq_of_lt hdiff_lt]; omega
      · have hmod_sub' : ((a * (u + p - v)) % p + (a * v) % p) % p =
            (a * (u + p - v)) % p + (a * v) % p - p := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod_sub'] at h5
        omega
    rw [hcong, Nat.mod_eq_of_lt hdiff_lt]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · right
    rw [hmod_sub y x hy hx hlt]
    have h1 := Nat.div_add_mod ((a * y) % p) tbl
    have h2 := Nat.div_add_mod ((a * x) % p) tbl
    have hq : ((a * x) % p) / tbl ≤ ((a * y) % p) / tbl := Nat.div_le_div_right hlt.le
    have hdvd : tbl ∣ ((a * y) % p - (a * x) % p) :=
      ⟨((a * y) % p) / tbl - ((a * x) % p) / tbl, by rw [Nat.mul_sub]; omega⟩
    exact Nat.mod_eq_zero_of_dvd hdvd
  · left
    rw [hmod_sub x y hx hy hgt]
    have h1 := Nat.div_add_mod ((a * x) % p) tbl
    have h2 := Nat.div_add_mod ((a * y) % p) tbl
    have hq : ((a * y) % p) / tbl ≤ ((a * x) % p) / tbl := Nat.div_le_div_right hgt.le
    have hdvd : tbl ∣ ((a * x) % p - (a * y) % p) :=
      ⟨((a * x) % p) / tbl - ((a * y) % p) / tbl, by rw [Nat.mul_sub]; omega⟩
    exact Nat.mod_eq_zero_of_dvd hdvd

private theorem sum_offDiag_collisions_le (S : Finset ℕ) {p tbl : ℕ}
    (hp : Nat.Prime p) (hS : ∀ x ∈ S, x < p) (htbl : 1 ≤ tbl) :
    ∑ a ∈ Finset.Ico 1 p,
        (S.offDiag.filter fun xy => ((a * xy.1) % p) % tbl = ((a * xy.2) % p) % tbl).card ≤
      2 * (S.card * (S.card - 1)) * ((p - 1) / tbl) := by
  have hswap : ∑ a ∈ Finset.Ico 1 p,
        (S.offDiag.filter fun xy => ((a * xy.1) % p) % tbl = ((a * xy.2) % p) % tbl).card =
      ∑ xy ∈ S.offDiag,
        ((Finset.Ico 1 p).filter fun a =>
          ((a * xy.1) % p) % tbl = ((a * xy.2) % p) % tbl).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  have hpair : ∀ xy ∈ S.offDiag,
      ((Finset.Ico 1 p).filter fun a => ((a * xy.1) % p) % tbl = ((a * xy.2) % p) % tbl).card ≤
        2 * ((p - 1) / tbl) := by
    intro xy hxy
    have hx := (Finset.mem_offDiag.mp hxy).1
    have hy := (Finset.mem_offDiag.mp hxy).2.1
    have hne := (Finset.mem_offDiag.mp hxy).2.2
    have hxp := hS xy.1 hx
    have hyp := hS xy.2 hy
    set d1 := (xy.1 + p - xy.2) % p
    set d2 := (xy.2 + p - xy.1) % p
    have hd1_pos : 1 ≤ d1 := by
      dsimp [d1]
      by_cases hlt : xy.2 < xy.1
      · have heq : (xy.1 + p - xy.2) % p = xy.1 - xy.2 := by
          have : xy.1 + p - xy.2 = (xy.1 - xy.2) + p := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hd2_pos : 1 ≤ d2 := by
      dsimp [d2]
      by_cases hlt : xy.1 < xy.2
      · have heq : (xy.2 + p - xy.1) % p = xy.2 - xy.1 := by
          have : xy.2 + p - xy.1 = (xy.2 - xy.1) + p := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hsub : ((Finset.Ico 1 p).filter fun a =>
          ((a * xy.1) % p) % tbl = ((a * xy.2) % p) % tbl) ⊆
        ((Finset.Ico 1 p).filter fun a => ((a * d1) % p) % tbl = 0) ∪
          ((Finset.Ico 1 p).filter fun a => ((a * d2) % p) % tbl = 0) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union] at ha ⊢
      rcases hash_collision_implies_dvd hp hxp hyp hne ha.1.1 ha.1.2 ha.2 with h1 | h2
      · exact Or.inl ⟨ha.1, h1⟩
      · exact Or.inr ⟨ha.1, h2⟩
    have hc1 := card_mul_mod_dvd_le hp hd1_pos (Nat.mod_lt _ hp.pos) htbl
    have hc2 := card_mul_mod_dvd_le hp hd2_pos (Nat.mod_lt _ hp.pos) htbl
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  calc ∑ xy ∈ S.offDiag,
        ((Finset.Ico 1 p).filter fun a => ((a * xy.1) % p) % tbl = ((a * xy.2) % p) % tbl).card
      ≤ ∑ _xy ∈ S.offDiag, (2 * ((p - 1) / tbl)) := Finset.sum_le_sum hpair
    _ = S.offDiag.card * (2 * ((p - 1) / tbl)) := by rw [Finset.sum_const, smul_eq_mul]
    _ = 2 * (S.card * (S.card - 1)) * ((p - 1) / tbl) := by
        rw [Finset.offDiag_card]
        have hsq : S.card * S.card - S.card = S.card * (S.card - 1) := by
          cases S.card with
          | zero => simp
          | succ m => simp [Nat.mul_succ]
        rw [hsq]; ring

/-- 1-level FKS universal hashing: for any prime `p`, subset `S ⊆ [0, p)`, and table size
`tbl ≥ max 1 (S.card ^ 2)`, there exists `a ∈ [1, p)` such that `x ↦ ((a * x) % p) % tbl` is
injective on `S`. -/
theorem exists_fks_level1_inj (S : Finset ℕ) {p tbl : ℕ}
    (hp : Nat.Prime p) (hS : ∀ x ∈ S, x < p) (htbl1 : 1 ≤ tbl) (htbl : S.card ^ 2 ≤ tbl) :
    ∃ a, 1 ≤ a ∧ a < p ∧ Set.InjOn (fun x => ((a * x) % p) % tbl) (S : Set ℕ) := by
  -- Actually count unordered pairs by bounding `2 * #{a | ∃ coll} ≤ ∑_a #{offDiag coll}`:
  -- since every colliding `a` contributes at least 2 ordered pairs `(x, y)` and `(y, x)`!
  set bad := (Finset.Ico 1 p).filter fun a =>
    ∃ xy ∈ S.offDiag, ((a * xy.1) % p) % tbl = ((a * xy.2) % p) % tbl
  have h2bad : 2 * bad.card ≤ ∑ a ∈ Finset.Ico 1 p,
      (S.offDiag.filter fun xy => ((a * xy.1) % p) % tbl = ((a * xy.2) % p) % tbl).card := by
    calc 2 * bad.card = ∑ _a ∈ bad, 2 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ a ∈ bad, (S.offDiag.filter fun xy =>
            ((a * xy.1) % p) % tbl = ((a * xy.2) % p) % tbl).card := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨⟨x, y⟩, hxy, heq⟩ := (Finset.mem_filter.mp ha).2
          have hx := (Finset.mem_offDiag.mp hxy).1
          have hy := (Finset.mem_offDiag.mp hxy).2.1
          have hne := (Finset.mem_offDiag.mp hxy).2.2
          have h1 : (x, y) ∈ S.offDiag.filter fun xy =>
              ((a * xy.1) % p) % tbl = ((a * xy.2) % p) % tbl :=
            Finset.mem_filter.mpr ⟨hxy, heq⟩
          have h2 : (y, x) ∈ S.offDiag.filter fun xy =>
              ((a * xy.1) % p) % tbl = ((a * xy.2) % p) % tbl :=
            Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hy, hx, hne.symm⟩, heq.symm⟩
          have hne_pair : (x, y) ≠ (y, x) := fun h => hne (congrArg Prod.fst h)
          have hsub : ({(x, y), (y, x)} : Finset (ℕ × ℕ)) ⊆
              S.offDiag.filter fun xy => ((a * xy.1) % p) % tbl = ((a * xy.2) % p) % tbl := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have := Finset.card_le_card hsub
          rwa [Finset.card_pair hne_pair] at this
      _ ≤ ∑ a ∈ Finset.Ico 1 p, (S.offDiag.filter fun xy =>
            ((a * xy.1) % p) % tbl = ((a * xy.2) % p) % tbl).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hsum := sum_offDiag_collisions_le S hp hS htbl1
  have hbad_lt : bad.card < (Finset.Ico 1 p).card := by
    have hcard_ico : (Finset.Ico 1 p).card = p - 1 := by simp
    rw [hcard_ico]
    have h1 : bad.card ≤ S.card * (S.card - 1) * ((p - 1) / tbl) := by
      have hassoc : 2 * (S.card * (S.card - 1)) * ((p - 1) / tbl) =
          2 * (S.card * (S.card - 1) * ((p - 1) / tbl)) := by ring
      omega
    by_cases hq0 : (p - 1) / tbl = 0
    · rw [hq0, Nat.mul_zero] at h1; have := hp.two_le; omega
    · have hlt : S.card * (S.card - 1) < tbl := by
        cases h : S.card with
        | zero => omega
        | succ m =>
          have hsq : (m + 1) ^ 2 = (m + 1) * m + (m + 1) := by ring
          rw [h] at htbl; simp only [Nat.add_sub_cancel]; omega
      have hmul : S.card * (S.card - 1) * ((p - 1) / tbl) < tbl * ((p - 1) / tbl) :=
        Nat.mul_lt_mul_of_pos_right hlt (Nat.pos_of_ne_zero hq0)
      have hdiv : tbl * ((p - 1) / tbl) ≤ p - 1 := by
        rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
      omega
  obtain ⟨a, ha_ico, ha_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  have ha_b := Finset.mem_Ico.mp ha_ico
  refine ⟨a, ha_b.1, ha_b.2, ?_⟩
  intro x hx y hy heq
  by_contra hne
  exact ha_not (Finset.mem_filter.mpr ⟨ha_ico, (x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩, heq⟩)

/-- 2-level FKS first-level bucketing: for any prime `p` and nonempty `S ⊆ [0, p)` of size `m`,
there exists `a ∈ [1, p)` such that `∑_{u < m} c_u ^ 2 ≤ 3 * m`. -/
theorem exists_fks_bucket_mult (S : Finset ℕ) {p : ℕ}
    (hp : Nat.Prime p) (hS : ∀ x ∈ S, x < p) (hm : 1 ≤ S.card) :
    ∃ a, 1 ≤ a ∧ a < p ∧
      ∑ u ∈ Finset.range S.card,
        ((S.filter fun x => ((a * x) % p) % S.card = u).card) ^ 2 ≤ 3 * S.card := by
  set m := S.card
  have hsum := sum_offDiag_collisions_le S hp hS hm
  have hbound : ∑ a ∈ Finset.Ico 1 p,
      (S.offDiag.filter fun xy => ((a * xy.1) % p) % m = ((a * xy.2) % p) % m).card ≤
      (Finset.Ico 1 p).card * (2 * m) := by
    have hcard_ico : (Finset.Ico 1 p).card = p - 1 := by simp
    rw [hcard_ico]
    have h1 : m * ((p - 1) / m) ≤ p - 1 := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
    calc _ ≤ 2 * (m * (m - 1)) * ((p - 1) / m) := hsum
      _ = 2 * (m - 1) * (m * ((p - 1) / m)) := by ring
      _ ≤ 2 * (m - 1) * (p - 1) := Nat.mul_le_mul_left _ h1
      _ ≤ (p - 1) * (2 * m) := by
          have : m - 1 ≤ m := Nat.sub_le _ _
          calc 2 * (m - 1) * (p - 1) ≤ 2 * m * (p - 1) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 this)
            _ = (p - 1) * (2 * m) := by ring
  have hne : (Finset.Ico 1 p).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hp.one_lt⟩⟩
  have hex : ∃ a ∈ Finset.Ico 1 p,
      (S.offDiag.filter fun xy => ((a * xy.1) % p) % m = ((a * xy.2) % p) % m).card ≤ 2 * m := by
    by_contra hall
    push Not at hall
    have hgt : (Finset.Ico 1 p).card * (2 * m) < ∑ a ∈ Finset.Ico 1 p,
        (S.offDiag.filter fun xy => ((a * xy.1) % p) % m = ((a * xy.2) % p) % m).card := by
      calc (Finset.Ico 1 p).card * (2 * m)
          = ∑ _a ∈ Finset.Ico 1 p, (2 * m) := by rw [Finset.sum_const, smul_eq_mul]
        _ < ∑ a ∈ Finset.Ico 1 p,
              (S.offDiag.filter fun xy => ((a * xy.1) % p) % m = ((a * xy.2) % p) % m).card :=
            Finset.sum_lt_sum_of_nonempty hne hall
    omega
  obtain ⟨a, ha_ico, ha_le⟩ := hex
  have ha_b := Finset.mem_Ico.mp ha_ico
  refine ⟨a, ha_b.1, ha_b.2, ?_⟩
  -- Relate `∑ c_u ^ 2` to `m + #{offDiag collisions}`
  have hsum_c : ∑ u ∈ Finset.range m, (S.filter fun x => ((a * x) % p) % m = u).card = m := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := fun x => ((a * x) % p) % m)
      (s := S) (t := Finset.range m) (fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ hm))
    exact hpart.symm
  have hsum_sq : ∑ u ∈ Finset.range m,
        ((S.filter fun x => ((a * x) % p) % m = u).card) ^ 2 =
      m + (S.offDiag.filter fun xy => ((a * xy.1) % p) % m = ((a * xy.2) % p) % m).card := by
    have hpair_eq : (S.offDiag.filter fun xy => ((a * xy.1) % p) % m = ((a * xy.2) % p) % m).card =
        ∑ u ∈ Finset.range m,
          ((S.filter fun x => ((a * x) % p) % m = u).offDiag).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun xy : ℕ × ℕ => ((a * xy.1) % p) % m)
        (s := S.offDiag.filter fun xy => ((a * xy.1) % p) % m = ((a * xy.2) % p) % m)
        (t := Finset.range m)
        (fun xy _ => Finset.mem_range.mpr (Nat.mod_lt _ hm))
      rw [hfib]
      refine Finset.sum_congr rfl fun u _ => ?_
      congr 1; ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨⟨hx, hy, hne⟩, heq⟩, hu⟩
        exact ⟨⟨hx, hu⟩, ⟨hy, heq.symm.trans hu⟩, hne⟩
      · rintro ⟨⟨hx, hxu⟩, ⟨hy, hyu⟩, hne⟩
        exact ⟨⟨⟨hx, hy, hne⟩, hxu.trans hyu.symm⟩, hxu⟩
    rw [hpair_eq]
    calc ∑ u ∈ Finset.range m, ((S.filter fun x => ((a * x) % p) % m = u).card) ^ 2
        = ∑ u ∈ Finset.range m, ((S.filter fun x => ((a * x) % p) % m = u).card +
            ((S.filter fun x => ((a * x) % p) % m = u).offDiag).card) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.offDiag_card, sq]
          set c := (S.filter fun x => ((a * x) % p) % m = u).card
          have : c ≤ c * c := Nat.le_mul_self c
          omega
      _ = (∑ u ∈ Finset.range m, (S.filter fun x => ((a * x) % p) % m = u).card) +
          ∑ u ∈ Finset.range m, ((S.filter fun x => ((a * x) % p) % m = u).offDiag).card :=
          Finset.sum_add_distrib
      _ = m + ∑ u ∈ Finset.range m, ((S.filter fun x => ((a * x) % p) % m = u).offDiag).card := by
          rw [hsum_c]
  omega

/-- 2-level FKS first-level bucketing into `4 * S.card` buckets: for any prime `p`, nonempty
`S ⊆ [0, p)`, there exists `a ∈ [1, p)` such that `∑_{u < 4 m} c_u ^ 2 ≤ m + m / 2`,
the number of buckets with `c_u ≥ 2` is at most `m / 4`, and for every `L ≥ 1` the number of
heavy buckets with `c_u > L` is at most `m / (2 * L ^ 2)`. -/
theorem exists_fks_bucket_mult_four (S : Finset ℕ) {p : ℕ}
    (hp : Nat.Prime p) (hS : ∀ x ∈ S, x < p) (hm : 1 ≤ S.card) :
    ∃ a, 1 ≤ a ∧ a < p ∧
      (∑ u ∈ Finset.range (4 * S.card),
        ((S.filter fun x => ((a * x) % p) % (4 * S.card) = u).card) ^ 2 ≤
          S.card + S.card / 2) ∧
      ((Finset.range (4 * S.card)).filter fun u =>
        2 ≤ (S.filter fun x => ((a * x) % p) % (4 * S.card) = u).card).card ≤ S.card / 4 ∧
      (∀ L, 1 ≤ L →
        ((Finset.range (4 * S.card)).filter fun u =>
          L < (S.filter fun x => ((a * x) % p) % (4 * S.card) = u).card).card ≤
            S.card / (2 * L ^ 2)) := by
  set m := S.card
  set tbl := 4 * m
  have htbl1 : 1 ≤ tbl := by omega
  have hsum := sum_offDiag_collisions_le S hp hS htbl1
  have hbound : ∑ a ∈ Finset.Ico 1 p,
      (S.offDiag.filter fun xy => ((a * xy.1) % p) % tbl = ((a * xy.2) % p) % tbl).card ≤
      (Finset.Ico 1 p).card * (m / 2) := by
    have hcard_ico : (Finset.Ico 1 p).card = p - 1 := by simp
    rw [hcard_ico]
    have h1 : tbl * ((p - 1) / tbl) ≤ p - 1 := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
    have h2 : 2 * (m * (m - 1)) * ((p - 1) / tbl) ≤ (p - 1) * (m / 2) := by
      have hmul : 4 * (2 * (m * (m - 1)) * ((p - 1) / tbl)) =
          2 * (m - 1) * (tbl * ((p - 1) / tbl)) := by dsimp [tbl]; ring
      have hle1 : 2 * (m - 1) * (tbl * ((p - 1) / tbl)) ≤ 2 * (m - 1) * (p - 1) :=
        Nat.mul_le_mul_left _ h1
      have hle2 : 2 * (m - 1) ≤ 4 * (m / 2) := by omega
      have hle3 : 2 * (m - 1) * (p - 1) ≤ 4 * (m / 2) * (p - 1) :=
        Nat.mul_le_mul_right _ hle2
      have h4 : 4 * (m / 2) * (p - 1) = 4 * ((p - 1) * (m / 2)) := by ring
      omega
    exact hsum.trans h2
  have hne : (Finset.Ico 1 p).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hp.one_lt⟩⟩
  have hex : ∃ a ∈ Finset.Ico 1 p,
      (S.offDiag.filter fun xy => ((a * xy.1) % p) % tbl = ((a * xy.2) % p) % tbl).card ≤
        m / 2 := by
    by_contra hall
    push Not at hall
    have hgt : (Finset.Ico 1 p).card * (m / 2) < ∑ a ∈ Finset.Ico 1 p,
        (S.offDiag.filter fun xy => ((a * xy.1) % p) % tbl = ((a * xy.2) % p) % tbl).card := by
      calc (Finset.Ico 1 p).card * (m / 2)
          = ∑ _a ∈ Finset.Ico 1 p, (m / 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ < ∑ a ∈ Finset.Ico 1 p,
              (S.offDiag.filter fun xy =>
                ((a * xy.1) % p) % tbl = ((a * xy.2) % p) % tbl).card :=
            Finset.sum_lt_sum_of_nonempty hne hall
    omega
  obtain ⟨a, ha_ico, ha_le⟩ := hex
  have ha_b := Finset.mem_Ico.mp ha_ico
  have hsum_c : ∑ u ∈ Finset.range tbl,
      (S.filter fun x => ((a * x) % p) % tbl = u).card = m :=
    (Finset.card_eq_sum_card_fiberwise (f := fun x => ((a * x) % p) % tbl) (s := S)
      (t := Finset.range tbl) (fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ htbl1))).symm
  have hpair_eq :
      (S.offDiag.filter fun xy => ((a * xy.1) % p) % tbl = ((a * xy.2) % p) % tbl).card =
      ∑ u ∈ Finset.range tbl,
        ((S.filter fun x => ((a * x) % p) % tbl = u).offDiag).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun xy : ℕ × ℕ => ((a * xy.1) % p) % tbl)
      (s := S.offDiag.filter fun xy => ((a * xy.1) % p) % tbl = ((a * xy.2) % p) % tbl)
      (t := Finset.range tbl) (fun xy _ => Finset.mem_range.mpr (Nat.mod_lt _ htbl1))
    rw [hfib]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1; ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨⟨hx, hy, hne⟩, heq⟩, hu⟩
      exact ⟨⟨hx, hu⟩, ⟨hy, heq.symm.trans hu⟩, hne⟩
    · rintro ⟨⟨hx, hxu⟩, ⟨hy, hyu⟩, hne⟩
      exact ⟨⟨⟨hx, hy, hne⟩, hxu.trans hyu.symm⟩, hxu⟩
  have hsum_off : ∑ u ∈ Finset.range tbl,
      ((S.filter fun x => ((a * x) % p) % tbl = u).offDiag).card ≤ m / 2 := by
    rw [← hpair_eq]; exact ha_le
  have hsum_sq : ∑ u ∈ Finset.range tbl,
        ((S.filter fun x => ((a * x) % p) % tbl = u).card) ^ 2 ≤ m + m / 2 := by
    calc ∑ u ∈ Finset.range tbl, ((S.filter fun x => ((a * x) % p) % tbl = u).card) ^ 2
        = ∑ u ∈ Finset.range tbl, ((S.filter fun x => ((a * x) % p) % tbl = u).card +
            ((S.filter fun x => ((a * x) % p) % tbl = u).offDiag).card) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.offDiag_card, sq]
          set c := (S.filter fun x => ((a * x) % p) % tbl = u).card
          have : c ≤ c * c := Nat.le_mul_self c
          omega
      _ = (∑ u ∈ Finset.range tbl, (S.filter fun x => ((a * x) % p) % tbl = u).card) +
          ∑ u ∈ Finset.range tbl, ((S.filter fun x => ((a * x) % p) % tbl = u).offDiag).card :=
          Finset.sum_add_distrib
      _ ≤ m + m / 2 := by rw [hsum_c]; omega
  refine ⟨a, ha_b.1, ha_b.2, hsum_sq, ?_, ?_⟩
  · have h2 : 2 * ((Finset.range tbl).filter fun u =>
        2 ≤ (S.filter fun x => ((a * x) % p) % tbl = u).card).card ≤ m / 2 := by
      calc 2 * ((Finset.range tbl).filter fun u =>
            2 ≤ (S.filter fun x => ((a * x) % p) % tbl = u).card).card
          = ∑ _u ∈ (Finset.range tbl).filter (fun u =>
              2 ≤ (S.filter fun x => ((a * x) % p) % tbl = u).card), 2 := by
            rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ u ∈ (Finset.range tbl).filter (fun u =>
              2 ≤ (S.filter fun x => ((a * x) % p) % tbl = u).card),
              ((S.filter fun x => ((a * x) % p) % tbl = u).offDiag).card := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hc2 := (Finset.mem_filter.mp hu).2
            rw [Finset.offDiag_card]
            set c := (S.filter fun x => ((a * x) % p) % tbl = u).card
            have : 2 * 2 ≤ c * c := Nat.mul_le_mul hc2 hc2
            have : c + 2 ≤ c * c := by
              have h1 : 2 * c ≤ c * c := Nat.mul_le_mul_right c hc2
              omega
            omega
        _ ≤ ∑ u ∈ Finset.range tbl,
              ((S.filter fun x => ((a * x) % p) % tbl = u).offDiag).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ m / 2 := hsum_off
    omega
  · intro L hL
    have hL2 : L ^ 2 * ((Finset.range tbl).filter fun u =>
        L < (S.filter fun x => ((a * x) % p) % tbl = u).card).card ≤ m / 2 := by
      calc L ^ 2 * ((Finset.range tbl).filter fun u =>
            L < (S.filter fun x => ((a * x) % p) % tbl = u).card).card
          = ∑ _u ∈ (Finset.range tbl).filter (fun u =>
              L < (S.filter fun x => ((a * x) % p) % tbl = u).card), L ^ 2 := by
            rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ u ∈ (Finset.range tbl).filter (fun u =>
              L < (S.filter fun x => ((a * x) % p) % tbl = u).card),
              ((S.filter fun x => ((a * x) % p) % tbl = u).offDiag).card := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hcL := (Finset.mem_filter.mp hu).2
            rw [Finset.offDiag_card]
            set c := (S.filter fun x => ((a * x) % p) % tbl = u).card
            have h1 : (L + 1) * L ≤ c * (c - 1) :=
              Nat.mul_le_mul hcL (by omega)
            have h2 : c * (c - 1) = c * c - c := by rw [Nat.mul_sub, Nat.mul_one]
            have h3 : L ^ 2 ≤ (L + 1) * L := by rw [sq]; exact Nat.mul_le_mul_right L (by omega)
            omega
        _ ≤ ∑ u ∈ Finset.range tbl,
              ((S.filter fun x => ((a * x) % p) % tbl = u).offDiag).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ m / 2 := hsum_off
    have h2L2_pos : 0 < 2 * L ^ 2 := by positivity
    refine (Nat.le_div_iff_mul_le h2L2_pos).mpr ?_
    have hmul2 : ((Finset.range tbl).filter fun u =>
        L < (S.filter fun x => ((a * x) % p) % tbl = u).card).card * (2 * L ^ 2) =
        2 * (L ^ 2 * ((Finset.range tbl).filter fun u =>
          L < (S.filter fun x => ((a * x) % p) % tbl = u).card).card) := by ring
    omega

/-- Bertrand prime strictly above `N` and at most `2 * N` for every `N ≥ 1`. -/
theorem exists_bertrand_prime {N : ℕ} (hN : 1 ≤ N) :
    ∃ p, Nat.Prime p ∧ N < p ∧ p ≤ 2 * N := by
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul N (by omega)
  exact ⟨p, hp, hgt, hle⟩

/-! ## Sharp elementary lower bound on `log₂ C(n, m)` -/

private theorem log_factorial_le (m : ℕ) :
    Real.log (m.factorial : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) - (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have hstep : (1 : ℝ) ≤
        ((m + 2 : ℕ) : ℝ) * Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
      have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hpos
      have hneg : -Real.log (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) =
          Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      have hfrac : 1 - ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) = 1 / ((m + 2 : ℕ) : ℝ) := by
        have hne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]; push_cast; ring
      have hge : 1 / ((m + 2 : ℕ) : ℝ) ≤ Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ))
      have hne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have h1 : ((m + 2 : ℕ) : ℝ) * (1 / ((m + 2 : ℕ) : ℝ)) = 1 := by field_simp [hne]
      linarith
    rw [Real.log_div (by positivity) (by positivity)] at hstep
    push_cast at ih hstep ⊢
    rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
    linarith

private theorem log_descFactorial_ge {a : ℕ} (ha : 1 ≤ a) (m : ℕ) :
    ((a + m : ℕ) : ℝ) * Real.log ((a + m : ℕ) : ℝ) - (a : ℝ) * Real.log (a : ℝ) - (m : ℝ) ≤
      Real.log (((a + m).descFactorial m : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hdesc : (a + (m + 1)).descFactorial (m + 1) =
        (a + m + 1) * (a + m).descFactorial m := by
      have h1 : a + (m + 1) = (a + m) + 1 := by omega
      rw [h1, Nat.succ_descFactorial_succ]
    have hdesc_pos : 0 < (a + m).descFactorial m :=
      Nat.descFactorial_pos.mpr (by omega)
    rw [hdesc, Nat.cast_mul, Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr hdesc_pos.ne')]
    have hstep : ((a + m : ℕ) : ℝ) * Real.log (((a + m + 1 : ℕ) : ℝ) / ((a + m : ℕ) : ℝ)) ≤ 1 := by
      have hpos : (0 : ℝ) < ((a + m + 1 : ℕ) : ℝ) / ((a + m : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hpos
      have hfrac : ((a + m + 1 : ℕ) : ℝ) / ((a + m : ℕ) : ℝ) - 1 = 1 / ((a + m : ℕ) : ℝ) := by
        have hne : ((a + m : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]; push_cast; ring
      have hmul := mul_le_mul_of_nonneg_left (by linarith :
          Real.log (((a + m + 1 : ℕ) : ℝ) / ((a + m : ℕ) : ℝ)) ≤ 1 / ((a + m : ℕ) : ℝ))
        (by positivity : (0 : ℝ) ≤ ((a + m : ℕ) : ℝ))
      have hne : ((a + m : ℕ) : ℝ) ≠ 0 := by positivity
      have h1 : ((a + m : ℕ) : ℝ) * (1 / ((a + m : ℕ) : ℝ)) = 1 := by field_simp [hne]
      linarith
    rw [Real.log_div (by positivity) (by positivity)] at hstep
    push_cast at ih hstep ⊢
    rw [show (a : ℝ) + ((m : ℝ) + 1) = (a : ℝ) + (m : ℝ) + 1 by ring]
    linarith

/-- Sharp elementary lower bound on `log₂ C(n, m)` for `1 ≤ m < n`. -/
theorem logb_two_choose_ge {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    (m : ℝ) * Real.logb 2 ((n : ℝ) / (m : ℝ)) + (m : ℝ) * Real.logb 2 (Real.exp 1) -
      ((m : ℝ) ^ 2 / (n : ℝ)) * Real.logb 2 (Real.exp 1) -
      Real.logb 2 ((m : ℝ) + 1) - Real.logb 2 (Real.exp 1) ≤
    Real.logb 2 (Nat.choose n m : ℝ) := by
  have ha : 1 ≤ n - m := by omega
  have hdesc_eq : n.descFactorial m = m.factorial * Nat.choose n m :=
    Nat.descFactorial_eq_factorial_mul_choose n m
  have hdesc_ge := log_descFactorial_ge ha m
  have hadd_sub : n - m + m = n := Nat.sub_add_cancel hmn.le
  rw [hadd_sub] at hdesc_ge
  have hfac_le := log_factorial_le m
  have hch_pos : (0 : ℝ) < (Nat.choose n m : ℝ) := by exact_mod_cast Nat.choose_pos hmn.le
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hlog_desc : Real.log ((n.descFactorial m : ℕ) : ℝ) =
      Real.log (m.factorial : ℝ) + Real.log (Nat.choose n m : ℝ) := by
    rw [hdesc_eq, Nat.cast_mul, Real.log_mul hfac_pos.ne' hch_pos.ne']
  have hlog_ch : (n : ℝ) * Real.log (n : ℝ) - ((n - m : ℕ) : ℝ) * Real.log ((n - m : ℕ) : ℝ) -
      ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log (Nat.choose n m : ℝ) := by
    linarith
  have hnm_cast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn.le
  have hnm_pos : (0 : ℝ) < (n : ℝ) - (m : ℝ) := by rw [← hnm_cast]; positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  -- Bound `(n - m) * log (n / (n - m)) ≥ m - m^2 / n`
  have htail : (m : ℝ) - (m : ℝ) ^ 2 / (n : ℝ) ≤
      ((n : ℝ) - (m : ℝ)) * Real.log ((n : ℝ) / ((n : ℝ) - (m : ℝ))) := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hnm_pos hn_pos)
    have hneg : -Real.log (((n : ℝ) - (m : ℝ)) / (n : ℝ)) =
        Real.log ((n : ℝ) / ((n : ℝ) - (m : ℝ))) := by rw [← Real.log_inv, inv_div]
    have hfrac : 1 - ((n : ℝ) - (m : ℝ)) / (n : ℝ) = (m : ℝ) / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    have hge : (m : ℝ) / (n : ℝ) ≤ Real.log ((n : ℝ) / ((n : ℝ) - (m : ℝ))) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hge hnm_pos.le
    have hlhs : ((n : ℝ) - (m : ℝ)) * ((m : ℝ) / (n : ℝ)) = (m : ℝ) - (m : ℝ) ^ 2 / (n : ℝ) := by
      field_simp [hn_pos.ne']
    linarith
  -- Bound `m * log ((m + 1) / m) ≤ 1`
  have hm1 : (m : ℝ) * Real.log (((m : ℝ) + 1) / (m : ℝ)) ≤ 1 := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < (m : ℝ) + 1) hm_pos)
    have hfrac : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by field_simp [hm_pos.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
        Real.log (((m : ℝ) + 1) / (m : ℝ)) ≤ 1 / (m : ℝ)) hm_pos.le
    have h1 : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp [hm_pos.ne']
    linarith
  -- Combine in natural log first
  have hnat_comb : (m : ℝ) * Real.log ((n : ℝ) / (m : ℝ)) + (m : ℝ) -
      (m : ℝ) ^ 2 / (n : ℝ) - Real.log ((m : ℝ) + 1) - 1 ≤
      Real.log (Nat.choose n m : ℝ) := by
    rw [Real.log_div hn_pos.ne' hnm_pos.ne'] at htail
    rw [Real.log_div (by positivity) hm_pos.ne'] at hm1
    rw [Real.log_div hn_pos.ne' hm_pos.ne']
    rw [hnm_cast] at hlog_ch
    push_cast at hlog_ch
    linarith
  -- Divide by `Real.log 2 > 0`
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv := div_le_div_of_nonneg_right hnat_comb hlog2_pos.le
  simp only [Real.logb, Real.log_exp] at hdiv ⊢
  linarith [show ((m : ℝ) * Real.log ((n : ℝ) / (m : ℝ)) + (m : ℝ) -
      (m : ℝ) ^ 2 / (n : ℝ) - Real.log ((m : ℝ) + 1) - 1) / Real.log 2 =
      (m : ℝ) * (Real.log ((n : ℝ) / (m : ℝ)) / Real.log 2) + (m : ℝ) * (1 / Real.log 2) -
        ((m : ℝ) ^ 2 / (n : ℝ)) * (1 / Real.log 2) -
        Real.log ((m : ℝ) + 1) / Real.log 2 - 1 / Real.log 2 by ring]

end Papers.arxiv_1811_01248

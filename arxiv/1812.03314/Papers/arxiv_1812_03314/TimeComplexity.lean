module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed M. Alani, "IoT Lotto: Utilizing
   IoT Devices in Brute-Force Attacks", arXiv:1812.03314, https://arxiv.org/abs/1812.03314.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_1812_03314.KeyArbitration
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel Exhaustive Search Time Complexity and Cipher Calculations

Formalization of the exhaustive brute-force search time model, parallel speedup by `n` IoT
devices, adequacy of sufficiently many devices for arbitrary time budgets, continuous-versus-
discrete balanced partition bounds, and exact numerical analysis of the DES (`56`-bit) and
`512`-bit block-cipher calculations from the Abstract and Sections 4–5 of Mohammed M. Alani,
*IoT Lotto: Utilizing IoT Devices in Brute-Force Attacks* (`arXiv:1812.03314`,
`main.tex`, lines 57, 110–111, 133–137).

## Main definitions

- `Papers.arxiv_1812_03314.secondsPerDay`: exact number of seconds in a day (`86400`).
- `Papers.arxiv_1812_03314.singleDeviceTime`: exhaustive key-search time `2 ^ u / rate` for a
  single device processing `rate` keys per second (`main.tex:111`).
- `Papers.arxiv_1812_03314.parallelTime` and `Papers.arxiv_1812_03314.parallelDays`:
  parallel exhaustive search time `t / n = 2 ^ u / (n * rate)` in seconds and in days
  (`main.tex:111, 134, 136-137`).
- `Papers.arxiv_1812_03314.discreteParallelTime` and
  `Papers.arxiv_1812_03314.discreteParallelDays`: discrete worst-case parallel exhaustion time
  `balancedMaxSize u n / rate` accounting for integer key counts when `n ∤ 2 ^ u`.

## Main results

- `Papers.arxiv_1812_03314.parallelTime_eq_div_devices`, `parallelTime_strictAnti_devices`, and
  `exists_devices_for_time_budget`: exact `1 / n` speedup, strict decrease as `n` increases, and
  existence of an adequate device count for any time budget (`main.tex:57, 111, 134`).
- `Papers.arxiv_1812_03314.discreteParallelTime_eq_of_dvd`, `discreteParallelTime_bounds`, and
  `discreteParallelTime_anti_devices`: exact agreement when `n ∣ 2 ^ u`, tight `< 1 / rate` gap
  in general, and monotonicity in `n`.
- `Papers.arxiv_1812_03314.des_keyspace_card`, `des_keyspace_bounds`,
  `des_1m_subspace_min_max`, `des_1m_days_bounds`, `des_100m_days_bounds`, and
  `des_100m_exhaustion_gt_eight_days`: exact verification of the Section 5 DES calculations
  (`main.tex:136`), including the formalization note that worst-case exhaustion with `10 ^ 8`
  devices at `1000` keys/s takes `≈ 8.34 > 8` days (while expected half-space time is
  `≈ 4.17 < 8` days).
- `Papers.arxiv_1812_03314.key512_100m_days_bounds` and `key512_100m_discrete_days_bounds`:
  exact verification of the Section 5 `512`-bit calculation (`1.551 × 10 ^ 138 < days <
  1.552 × 10 ^ 138`, `main.tex:137`).
-/

public section

namespace Papers.arxiv_1812_03314

/-- Number of seconds in one day (`24 * 60 * 60 = 86400`). -/
def secondsPerDay : ℕ := 86400

/-- Single-device time (in seconds) required to exhaust all `2 ^ u` keys at throughput `rate`
keys per second (`main.tex:111`). -/
noncomputable def singleDeviceTime (u : ℕ) (rate : ℝ) : ℝ :=
  (2 ^ u : ℝ) / rate

/-- Ideal continuous parallel exhaustion time (in seconds) across `n` IoT devices at throughput
`rate` keys per second: `t / n` (`main.tex:111, 134`). -/
noncomputable def parallelTime (u n : ℕ) (rate : ℝ) : ℝ :=
  singleDeviceTime u rate / (n : ℝ)

/-- Ideal continuous parallel exhaustion time measured in days (`main.tex:136-137`). -/
noncomputable def parallelDays (u n : ℕ) (rate : ℝ) : ℝ :=
  parallelTime u n rate / (secondsPerDay : ℝ)

/-- Discrete worst-case parallel exhaustion time (in seconds) under `balancedPartition`, where
the heaviest-loaded device tests `balancedMaxSize u n = ⌈2 ^ u / n⌉` integer keys. -/
noncomputable def discreteParallelTime (u n : ℕ) (rate : ℝ) : ℝ :=
  (balancedMaxSize u n : ℝ) / rate

/-- Discrete worst-case parallel exhaustion time measured in days. -/
noncomputable def discreteParallelDays (u n : ℕ) (rate : ℝ) : ℝ :=
  discreteParallelTime u n rate / (secondsPerDay : ℝ)

/-- Parallel exhaustion time equals `singleDeviceTime u rate / n` (`main.tex:111, 134`). -/
theorem parallelTime_eq_div_devices (u n : ℕ) (rate : ℝ) :
    parallelTime u n rate = singleDeviceTime u rate / (n : ℝ) := by
  rfl

/-- Parallel exhaustion time equals `(2 ^ u / n) / rate` (`main.tex:111, 136`). -/
theorem parallelTime_eq_subspace_div_rate (u n : ℕ) (rate : ℝ) :
    parallelTime u n rate = ((2 ^ u : ℝ) / (n : ℝ)) / rate := by
  unfold parallelTime singleDeviceTime
  rw [div_div, div_div, mul_comm]

/-- Parallel exhaustion time in days equals `2 ^ u / (n * rate * 86400)`. -/
theorem parallelDays_eq (u n : ℕ) (rate : ℝ) :
    parallelDays u n rate = (2 ^ u : ℝ) / ((n : ℝ) * rate * (secondsPerDay : ℝ)) := by
  unfold parallelDays parallelTime singleDeviceTime
  rw [div_div, div_div]
  ring

/-- Adding more IoT devices strictly decreases parallel exhaustion time (`main.tex:111`:
"The higher `n` goes, the less time it takes to find the right key"). -/
theorem parallelTime_strictAnti_devices {u n₁ n₂ : ℕ} {rate : ℝ}
    (hr : 0 < rate) (hn₁ : 0 < n₁) (hlt : n₁ < n₂) :
    parallelTime u n₂ rate < parallelTime u n₁ rate := by
  unfold parallelTime singleDeviceTime
  have ht : 0 < (2 ^ u : ℝ) / rate := by positivity
  have hn1r : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
  have hltr : (n₁ : ℝ) < (n₂ : ℝ) := Nat.cast_lt.mpr hlt
  exact div_lt_div_of_pos_left ht hn1r hltr

/-- Adequacy of IoT device count (`main.tex:57`): for any key length `u`, positive per-device
decryption rate `rate`, and positive target time budget `T`, there exists a positive number `n`
of IoT devices achieving `parallelTime u n rate ≤ T`. -/
theorem exists_devices_for_time_budget (u : ℕ) {rate T : ℝ} (hr : 0 < rate) (hT : 0 < T) :
    ∃ n : ℕ, 0 < n ∧ parallelTime u n rate ≤ T := by
  obtain ⟨n, hn⟩ := exists_nat_gt (singleDeviceTime u rate / T)
  have ht_pos : 0 < singleDeviceTime u rate := by
    unfold singleDeviceTime
    positivity
  have hdiv_pos : 0 < singleDeviceTime u rate / T := div_pos ht_pos hT
  have hn_pos : 0 < n := by
    have hnr : (0 : ℝ) < (n : ℝ) := lt_trans hdiv_pos hn
    exact Nat.cast_pos.mp hnr
  refine ⟨n, hn_pos, ?_⟩
  unfold parallelTime
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  rw [div_le_iff₀ hnr]
  have hmul := (div_lt_iff₀ hT).mp hn
  linarith

/-- Real-valued bounds on `balancedMaxSize u n = ⌈2 ^ u / n⌉`: for every `n > 0`,
`2 ^ u / n ≤ balancedMaxSize u n < 2 ^ u / n + 1`. -/
theorem balancedMaxSize_real_bounds {u n : ℕ} (hn : 0 < n) :
    (2 ^ u : ℝ) / (n : ℝ) ≤ (balancedMaxSize u n : ℝ) ∧
      (balancedMaxSize u n : ℝ) < (2 ^ u : ℝ) / (n : ℝ) + 1 := by
  rw [balancedMaxSize_eq hn]
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdivmod : (n : ℝ) * ((2 ^ u / n : ℕ) : ℝ) + ((2 ^ u % n : ℕ) : ℝ) = (2 ^ u : ℝ) := by
    exact_mod_cast Nat.div_add_mod (2 ^ u) n
  have hmodlt : ((2 ^ u % n : ℕ) : ℝ) < (n : ℝ) := by
    exact_mod_cast Nat.mod_lt (2 ^ u) hn
  split_ifs with h
  · have hmodpos : (0 : ℝ) < ((2 ^ u % n : ℕ) : ℝ) := Nat.cast_pos.mpr h
    push_cast
    constructor
    · rw [div_le_iff₀ hnr]
      nlinarith
    · have hqlt : ((2 ^ u / n : ℕ) : ℝ) < (2 ^ u : ℝ) / (n : ℝ) := by
        rw [lt_div_iff₀ hnr]
        nlinarith
      linarith
  · have hmod0 : 2 ^ u % n = 0 := by omega
    have hmod0r : ((2 ^ u % n : ℕ) : ℝ) = 0 := by exact_mod_cast hmod0
    have heq : (2 ^ u : ℝ) / (n : ℝ) = ((2 ^ u / n : ℕ) : ℝ) := by
      field_simp [hnr.ne']
      linarith
    simp only [Nat.add_zero]
    rw [heq]
    exact ⟨le_rfl, by linarith⟩

/-- When `n ∣ 2 ^ u`, discrete and continuous parallel exhaustion times coincide identically
(`main.tex:111, 120`). -/
theorem discreteParallelTime_eq_of_dvd {u n : ℕ} (hn : 0 < n) (hdvd : n ∣ 2 ^ u) (rate : ℝ) :
    discreteParallelTime u n rate = parallelTime u n rate := by
  unfold discreteParallelTime
  rw [balancedMaxSize_eq_div_of_dvd hn hdvd, parallelTime_eq_subspace_div_rate]
  have hmul : (n : ℝ) * ((2 ^ u / n : ℕ) : ℝ) = (2 ^ u : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdiv : (2 ^ u : ℝ) / (n : ℝ) = ((2 ^ u / n : ℕ) : ℝ) := by
    field_simp [hnr]
    linarith
  rw [hdiv]

/-- For arbitrary `n > 0` and `rate > 0`, discrete worst-case parallel exhaustion time is at least
`parallelTime u n rate` and exceeds it by strictly less than `1 / rate` (one key trial). -/
theorem discreteParallelTime_bounds {u n : ℕ} {rate : ℝ} (hn : 0 < n) (hr : 0 < rate) :
    parallelTime u n rate ≤ discreteParallelTime u n rate ∧
      discreteParallelTime u n rate < parallelTime u n rate + 1 / rate := by
  obtain ⟨hlo, hhi⟩ := balancedMaxSize_real_bounds (u := u) hn
  unfold discreteParallelTime
  rw [parallelTime_eq_subspace_div_rate]
  constructor
  · exact div_le_div_of_nonneg_right hlo (le_of_lt hr)
  · rw [← add_div]
    exact div_lt_div_of_pos_right hhi hr

/-- Increasing the number of IoT devices never increases `balancedMaxSize u n`. -/
theorem balancedMaxSize_anti {u n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hle : n₁ ≤ n₂) :
    balancedMaxSize u n₂ ≤ balancedMaxSize u n₁ := by
  have hn₂ : 0 < n₂ := lt_of_lt_of_le hn₁ hle
  obtain ⟨hlo₁, hhi₁⟩ := balancedMaxSize_real_bounds (u := u) hn₁
  obtain ⟨hlo₂, hhi₂⟩ := balancedMaxSize_real_bounds (u := u) hn₂
  have hdiv : (2 ^ u : ℝ) / (n₂ : ℝ) ≤ (2 ^ u : ℝ) / (n₁ : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hn₁) (Nat.cast_le.mpr hle)
  have hlt : (balancedMaxSize u n₂ : ℝ) < (balancedMaxSize u n₁ : ℝ) + 1 := by linarith
  have hnat : balancedMaxSize u n₂ < balancedMaxSize u n₁ + 1 := by exact_mod_cast hlt
  omega

/-- Increasing the number of IoT devices never increases discrete parallel exhaustion time. -/
theorem discreteParallelTime_anti_devices {u n₁ n₂ : ℕ} {rate : ℝ}
    (hr : 0 < rate) (hn₁ : 0 < n₁) (hle : n₁ ≤ n₂) :
    discreteParallelTime u n₂ rate ≤ discreteParallelTime u n₁ rate := by
  unfold discreteParallelTime
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (balancedMaxSize_anti hn₁ hle)) (le_of_lt hr)

section Section5Calculations

/-- Exact DES `56`-bit key-space cardinality (`main.tex:88, 136`): `2 ^ 56 = 72057594037927936`. -/
theorem des_keyspace_card : 2 ^ 56 = 72057594037927936 := by
  norm_num

/-- Four-significant-digit bounds on the DES key space (`main.tex:136`, where `2 ^ 56` is truncated
as `7.205 * 10 ^ 16`): `7.205 * 10 ^ 16 < 2 ^ 56 < 7.206 * 10 ^ 16`. -/
theorem des_keyspace_bounds :
    (7.205 : ℝ) * 10 ^ 16 < (2 ^ 56 : ℝ) ∧ (2 ^ 56 : ℝ) < (7.206 : ℝ) * 10 ^ 16 := by
  norm_num

/-- Exact balanced per-device sub-space sizes for DES (`u = 56`) with `n = 10 ^ 6` IoT devices
(`main.tex:136`: "around 72057594038 keys"): each device receives either `72057594037` or
`72057594038` keys. -/
theorem des_1m_subspace_min_max :
    balancedMinSize 56 (10 ^ 6) = 72057594037 ∧ balancedMaxSize 56 (10 ^ 6) = 72057594038 := by
  rw [balancedMinSize_eq_div, balancedMaxSize_eq (by positivity)]
  norm_num

/-- Continuous exhaustion time for DES (`u = 56`) with `10 ^ 6` devices at `1000` keys/second
(`main.tex:136`: "a total of about 834 days are needed"): strictly between `833.9999` and `834`
days. -/
theorem des_1m_days_bounds :
    (833.9999 : ℝ) < parallelDays 56 (10 ^ 6) 1000 ∧ parallelDays 56 (10 ^ 6) 1000 < 834 := by
  rw [parallelDays_eq]
  unfold secondsPerDay
  norm_num

/-- Discrete worst-case exhaustion time for DES (`u = 56`) with `10 ^ 6` devices at `1000`
keys/second also lies strictly between `833.9999` and `834` days (`main.tex:136`). -/
theorem des_1m_discrete_days_bounds :
    (833.9999 : ℝ) < discreteParallelDays 56 (10 ^ 6) 1000 ∧
      discreteParallelDays 56 (10 ^ 6) 1000 < 834 := by
  unfold discreteParallelDays discreteParallelTime secondsPerDay
  rw [des_1m_subspace_min_max.2]
  norm_num

/-- Continuous exhaustion time for DES (`u = 56`) with `10 ^ 8` (100 million) devices at `1000`
keys/second (`main.tex:136`): strictly between `8.3399` and `8.34` days. -/
theorem des_100m_days_bounds :
    (8.3399 : ℝ) < parallelDays 56 (10 ^ 8) 1000 ∧ parallelDays 56 (10 ^ 8) 1000 < 8.34 := by
  rw [parallelDays_eq]
  unfold secondsPerDay
  norm_num

/-- Discrete worst-case exhaustion time for DES (`u = 56`) with `10 ^ 8` devices at `1000`
keys/second also lies strictly between `8.3399` and `8.34` days. -/
theorem des_100m_discrete_days_bounds :
    (8.3399 : ℝ) < discreteParallelDays 56 (10 ^ 8) 1000 ∧
      discreteParallelDays 56 (10 ^ 8) 1000 < 8.34 := by
  have hmax : balancedMaxSize 56 (10 ^ 8) = 720575941 := by
    rw [balancedMaxSize_eq (by positivity)]
    norm_num
  unfold discreteParallelDays discreteParallelTime secondsPerDay
  rw [hmax]
  norm_num

/-- Formalization note for `main.tex:136` ("If for the same setup 100 million devices are used,
the key will be found within 8 days"): full worst-case exhaustive search of DES (`2 ^ 56` keys)
with `10 ^ 8` devices at `1000` keys/second strictly exceeds `8` days (`≈ 8.34` days). -/
theorem des_100m_exhaustion_gt_eight_days :
    (8 : ℝ) < parallelDays 56 (10 ^ 8) 1000 :=
  lt_trans (by norm_num) des_100m_days_bounds.1

/-- Integer key-count witness for `main.tex:136`: in `8` full days (`8 * 86400` seconds), `10 ^ 8`
devices testing `1000` keys/second can check `69,120,000,000,000,000` keys, strictly fewer than
the `2 ^ 56 = 72,057,594,037,927,936` DES keys. -/
theorem des_100m_eight_days_keys_lt_keyspace :
    8 * secondsPerDay * 1000 * 10 ^ 8 < 2 ^ 56 := by
  unfold secondsPerDay
  norm_num

/-- Expected half-space time for DES (`u = 56`) with `10 ^ 8` devices at `1000` keys/second lies
between `4.1699` and `4.17` days (strictly below `8` days). -/
theorem des_100m_half_space_days_bounds :
    (4.1699 : ℝ) < parallelDays 56 (10 ^ 8) 1000 / 2 ∧
      parallelDays 56 (10 ^ 8) 1000 / 2 < 4.17 := by
  obtain ⟨hlo, hhi⟩ := des_100m_days_bounds
  constructor
  · have h1 : (4.1699 : ℝ) < 8.3399 / 2 := by norm_num
    linarith
  · have h2 : (8.34 : ℝ) / 2 = 4.17 := by norm_num
    linarith

/-- Tight bounds on `(2 : ℝ) ^ 512 / (10 : ℝ) ^ 138` computed via `(2 ^ 128) ^ 4` so every
numeric exponent stays `≤ 128`. -/
private theorem key512_100m_days_tight_bounds :
    (1.5518 : ℝ) * 10 ^ 138 < parallelDays 512 (10 ^ 8) 1000 ∧
      parallelDays 512 (10 ^ 8) 1000 < (1.5519 : ℝ) * 10 ^ 138 := by
  have h128_lo : (3.4028236692 : ℝ) * 10 ^ 38 < (2 : ℝ) ^ 128 := by norm_num
  have h128_hi : (2 : ℝ) ^ 128 < (3.4028236693 : ℝ) * 10 ^ 38 := by norm_num
  have h512_lo : ((3.4028236692 : ℝ) * 10 ^ 38) ^ 4 < ((2 : ℝ) ^ 128) ^ 4 :=
    pow_lt_pow_left₀ h128_lo (by positivity) (by decide)
  have h512_hi : ((2 : ℝ) ^ 128) ^ 4 < ((3.4028236693 : ℝ) * 10 ^ 38) ^ 4 :=
    pow_lt_pow_left₀ h128_hi (by positivity) (by decide)
  have hpow2 : ((2 : ℝ) ^ 128) ^ 4 = (2 : ℝ) ^ 512 := by
    rw [← pow_mul]
  have hpow10 : ((10 : ℝ) ^ 38) ^ 4 = (10 : ℝ) ^ 14 * (10 : ℝ) ^ 138 := by
    rw [← pow_mul, ← pow_add]
  have hden : ((10 ^ 8 : ℕ) : ℝ) * 1000 * (secondsPerDay : ℝ) = (86.4 : ℝ) * (10 : ℝ) ^ 14 := by
    unfold secondsPerDay
    norm_num
  have hden_pos : (0 : ℝ) < (86.4 : ℝ) * (10 : ℝ) ^ 14 := by positivity
  have hcoeff_lo : (1.5518 : ℝ) * 86.4 < (3.4028236692 : ℝ) ^ 4 := by norm_num
  have hcoeff_hi : (3.4028236693 : ℝ) ^ 4 < (1.5519 : ℝ) * 86.4 := by norm_num
  rw [parallelDays_eq, hden, ← hpow2]
  constructor
  · rw [lt_div_iff₀ hden_pos]
    calc
      (1.5518 : ℝ) * 10 ^ 138 * (86.4 * 10 ^ 14) =
          ((1.5518 : ℝ) * 86.4) * (10 ^ 14 * 10 ^ 138) := by ring
      _ < (3.4028236692 : ℝ) ^ 4 * (10 ^ 14 * 10 ^ 138) :=
          mul_lt_mul_of_pos_right hcoeff_lo (by positivity)
      _ = ((3.4028236692 : ℝ) * 10 ^ 38) ^ 4 := by
          rw [mul_pow, hpow10]
      _ < ((2 : ℝ) ^ 128) ^ 4 := h512_lo
  · rw [div_lt_iff₀ hden_pos]
    calc
      ((2 : ℝ) ^ 128) ^ 4 < ((3.4028236693 : ℝ) * 10 ^ 38) ^ 4 := h512_hi
      _ = (3.4028236693 : ℝ) ^ 4 * (10 ^ 14 * 10 ^ 138) := by
          rw [mul_pow, hpow10]
      _ < ((1.5519 : ℝ) * 86.4) * (10 ^ 14 * 10 ^ 138) :=
          mul_lt_mul_of_pos_right hcoeff_hi (by positivity)
      _ = (1.5519 : ℝ) * 10 ^ 138 * (86.4 * 10 ^ 14) := by ring

/-- Exact bounds for the Section 5 `512`-bit key calculation (`main.tex:137`, where the time is
reported truncated as `1.551 * 10 ^ 138` days with `10 ^ 8` devices at `1000` keys/second):
`1.551 * 10 ^ 138 < parallelDays 512 (10 ^ 8) 1000 < 1.552 * 10 ^ 138`. -/
theorem key512_100m_days_bounds :
    (1.551 : ℝ) * 10 ^ 138 < parallelDays 512 (10 ^ 8) 1000 ∧
      parallelDays 512 (10 ^ 8) 1000 < (1.552 : ℝ) * 10 ^ 138 := by
  obtain ⟨hlo, hhi⟩ := key512_100m_days_tight_bounds
  have hpos : (0 : ℝ) < (10 : ℝ) ^ 138 := by positivity
  have hc1 : (1.551 : ℝ) < 1.5518 := by norm_num
  have hc2 : (1.5519 : ℝ) < 1.552 := by norm_num
  exact ⟨lt_trans (mul_lt_mul_of_pos_right hc1 hpos) hlo,
    lt_trans hhi (mul_lt_mul_of_pos_right hc2 hpos)⟩

/-- Discrete worst-case exhaustion time for a `512`-bit key with `10 ^ 8` devices at `1000`
keys/second also lies strictly between `1.551 * 10 ^ 138` and `1.552 * 10 ^ 138` days
(`main.tex:137`). -/
theorem key512_100m_discrete_days_bounds :
    (1.551 : ℝ) * 10 ^ 138 < discreteParallelDays 512 (10 ^ 8) 1000 ∧
      discreteParallelDays 512 (10 ^ 8) 1000 < (1.552 : ℝ) * 10 ^ 138 := by
  obtain ⟨hlo, hhi⟩ := key512_100m_days_tight_bounds
  obtain ⟨hdlo, hdhi⟩ :=
    discreteParallelTime_bounds (u := 512) (n := 10 ^ 8) (rate := 1000) (by positivity)
      (by norm_num)
  have hsec_pos : (0 : ℝ) < (secondsPerDay : ℝ) := by unfold secondsPerDay; norm_num
  have hlo_d : parallelDays 512 (10 ^ 8) 1000 ≤ discreteParallelDays 512 (10 ^ 8) 1000 :=
    div_le_div_of_nonneg_right hdlo (le_of_lt hsec_pos)
  have hhi_d : discreteParallelDays 512 (10 ^ 8) 1000 <
      parallelDays 512 (10 ^ 8) 1000 + 1 / 1000 / (secondsPerDay : ℝ) := by
    unfold discreteParallelDays parallelDays
    rw [← add_div]
    exact div_lt_div_of_pos_right hdhi hsec_pos
  have htiny : (1 : ℝ) / 1000 / (secondsPerDay : ℝ) < 1 := by
    unfold secondsPerDay
    norm_num
  have h10ge : (10 : ℝ) ^ 4 ≤ (10 : ℝ) ^ 138 :=
    pow_le_pow_right₀ (by norm_num) (by decide)
  have h10big : (10000 : ℝ) ≤ (10 : ℝ) ^ 138 := by
    have h4 : (10 : ℝ) ^ 4 = 10000 := by norm_num
    linarith
  have hpos : (0 : ℝ) < (10 : ℝ) ^ 138 := by positivity
  have hc1 : (1.551 : ℝ) < 1.5518 := by norm_num
  have hc2 : (0.0001 : ℝ) * (10 : ℝ) ^ 138 ≥ 1 := by
    have hmul : (0.0001 : ℝ) * 10000 = 1 := by norm_num
    nlinarith
  have hstep : (1.5519 : ℝ) * (10 : ℝ) ^ 138 + (0.0001 : ℝ) * (10 : ℝ) ^ 138 =
      (1.552 : ℝ) * (10 : ℝ) ^ 138 := by
    have hadd : (1.5519 : ℝ) + 0.0001 = 1.552 := by norm_num
    rw [← add_mul, hadd]
  exact ⟨lt_of_lt_of_le (lt_trans (mul_lt_mul_of_pos_right hc1 hpos) hlo) hlo_d, by linarith⟩

end Section5Calculations

end Papers.arxiv_1812_03314

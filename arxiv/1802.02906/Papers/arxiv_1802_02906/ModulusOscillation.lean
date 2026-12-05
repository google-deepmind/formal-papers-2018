module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "Improved results on the
   oscillation of the modulus of the Rudin-Shapiro polynomials on the unit circle",
   arXiv:1802.02906, https://arxiv.org/abs/1802.02906, DOI: https://doi.org/10.1090/proc/14490.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Polynomial.RudinShapiro.SaffariDistribution
public import Papers.arxiv_1802_02906.LittlewoodRudinShapiro
public import Papers.arxiv_1802_02906.MeanLevelZeros

/-!
# Modulus Oscillation of Rudin–Shapiro Polynomials and Level-Set Zero Counts

This module formalizes **Theorem 2.2** (`main.tex`, lines 169–172), its Section 4 proof
(`main.tex`, lines 222–248), the Section 2 comparison with the `[AC-18]` power-saving bound
(`main.tex`, lines 157–161), and the associated $\eta = 0$ boundary checks and concrete witnesses
from Tamás Erdélyi, *Improved results on the oscillation of the modulus of the Rudin-Shapiro
polynomials on the unit circle* (`arXiv:1802.02906`), proved from standard Lean axioms:

1. **Real trigonometric polynomial membership and antipodal unit-circle sum (`main.tex`, lines 156,
   195, 239–241)**:
   `isRealTrigPoly_rsModSqP`, `isRealTrigPoly_rsModSqQ` ($R_k^P, R_k^Q \in \mathcal{T}_{2^k - 1}$),
   `antipodal_norm_sq_P`, and `antipodal_norm_sq_Q` ($|P_k(z)|^2 + |P_k(-z)|^2 = 2 \cdot 2^k$ and
   $|Q_k(z)|^2 + |Q_k(-z)|^2 = 2 \cdot 2^k$ on $\partial D$).
2. **Exact $2\times$-zero-count identity on $K$ and $\eta = 0$ counterexample (`main.tex`, lines
   242–243)**:
   `ncard_abs_sub_eq_two_mul_ncard_level_P` and `ncard_abs_sub_eq_two_mul_ncard_level_Q` ($k \ge 1$,
   $\eta \ne 0$), paired with `not_ncard_abs_sub_eq_two_mul_zero` ($k = 2, \eta = 0$).
3. **Saffari band exclusion and localized open-interval zero counts (`main.tex`, lines 222–247)**:
   `abs_deviation_open_intervals_P`, `abs_deviation_open_intervals_Q`,
   `theorem_2_2_open_intervals_P`, and `theorem_2_2_open_intervals_Q` ($\eta \ne 0$).
4. **Theorem 2.2 and subsumption of `[AC-18]` (`main.tex`, lines 157–161, 169–172)**:
   `theorem_2_2_zeros_Ico_P`, `theorem_2_2_zeros_Ico_Q`, `theorem_2_2_zeros_P`,
   `theorem_2_2_zeros_Q`, `eventually_theorem_2_2_zeros_P`, `eventually_theorem_2_2_zeros_Q`,
   `theorem_2_2_zeros_ncard_P`, `theorem_2_2_zeros_ncard_Q`,
   `eventually_theorem_2_2_zeros_ncard_P`, `eventually_theorem_2_2_zeros_ncard_Q`, and
   `exists_pos_const_subsumes_ac18_bound` ($|\eta| \le 2^{-11}$).
5. **Intended-domain witnesses and open-interval boundary check**:
   `witness_zeros_rsModSqP_two_quarter`, `theorem_2_2_unbounded_zeros_quarter`, and
   `no_open_dyadic_zero_rsModSqP_two`.
-/

public section

noncomputable section

open scoped Polynomial Real

namespace Papers.arxiv_1802_02906

/-! ### Real Trigonometric Polynomial Membership and Antipodal Unit-Circle Sums -/

/-- For every $k \in \mathbb{N}$, the squared modulus $R_k^P(t) = |P_k(e^{it})|^2$ is a real
trigonometric polynomial of degree at most $2^k - 1$. -/
theorem isRealTrigPoly_rsModSqP (k : ℕ) : IsRealTrigPoly (2 ^ k - 1) (rsModSqP k) := by
  rw [funext (rsModSqP_def k)]; exact isRealTrigPoly_norm_eval_rudinShapiroP_exp_sq k

/-- For every $k \in \mathbb{N}$, the companion squared modulus $R_k^Q(t) = |Q_k(e^{it})|^2$ is a
real trigonometric polynomial of degree at most $2^k - 1$. -/
theorem isRealTrigPoly_rsModSqQ (k : ℕ) : IsRealTrigPoly (2 ^ k - 1) (rsModSqQ k) := by
  rw [funext (rsModSqQ_def k)]; exact isRealTrigPoly_norm_eval_rudinShapiroQ_exp_sq k

/-- Antipodal squared-modulus sum for $P_k$ on the unit circle:
$\|P_k(z)\|^2 + \|P_k(-z)\|^2 = 2 \cdot 2^k$ whenever $\|z\| = 1$. -/
theorem antipodal_norm_sq_P (k : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(Polynomial.rudinShapiroP k).eval z‖ ^ 2 +
      ‖(Polynomial.rudinShapiroP k).eval (-z)‖ ^ 2 = 2 * (2 ^ k : ℝ) := by
  have h := eq_1_2 k (z := -z) (by rwa [norm_neg])
  rw [neg_neg] at h; rw [← h, eq_1_1 k hz, pow_succ']

/-- Antipodal squared-modulus sum for $Q_k$ on the unit circle:
$\|Q_k(z)\|^2 + \|Q_k(-z)\|^2 = 2 \cdot 2^k$ whenever $\|z\| = 1$. -/
theorem antipodal_norm_sq_Q (k : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(Polynomial.rudinShapiroQ k).eval z‖ ^ 2 +
      ‖(Polynomial.rudinShapiroQ k).eval (-z)‖ ^ 2 = 2 * (2 ^ k : ℝ) := by
  rw [eq_1_2 k hz, add_comm, eq_1_1 k hz, pow_succ']

/-! ### Exact Level-Set Doubling on `AddCircle (2 * Real.pi)` and Boundary Counterexample -/

private lemma rsModSqQ_eq_level_iff_P (k : ℕ) (η t : ℝ) :
    rsModSqQ k t = (1 + η) * (2 ^ k : ℝ) ↔ rsModSqP k t = (1 + (-η)) * (2 ^ k : ℝ) := by
  have hsum := rsModSqP_add_rsModSqQ k t; rw [pow_succ] at hsum
  constructor <;> intro h <;> linarith

private lemma rsModSqQCircle_eq_level_iff_P (k : ℕ) (η : ℝ) (x : AddCircle (2 * Real.pi)) :
    rsModSqQCircle k x = (1 + η) * (2 ^ k : ℝ) ↔
      rsModSqPCircle k x = (1 + (-η)) * (2 ^ k : ℝ) := by
  have hsum := rsModSqPCircle_add_rsModSqQCircle k x; rw [pow_succ] at hsum
  constructor <;> intro h <;> linarith

private lemma abs_sub_eq_abs_mul_iff {a η c : ℝ} (hc : 0 < c) :
    |a - c| = |η| * c ↔ a = (1 + η) * c ∨ a = (1 - η) * c := by
  have hrhs : |η| * c = |η * c| := by rw [abs_mul, abs_of_pos hc]
  rw [hrhs, abs_eq_abs]
  exact ⟨fun h ↦ h.imp (fun h1 ↦ by linarith) (fun h2 ↦ by linarith),
    fun h ↦ h.imp (fun h1 ↦ by linarith) (fun h2 ↦ by linarith)⟩

private lemma abs_sub_two_pow_eq_union_P (k : ℕ) (η : ℝ) :
    {x : AddCircle (2 * Real.pi) | |rsModSqPCircle k x - (2 ^ k : ℝ)| = |η| * (2 ^ k : ℝ)} =
      {x : AddCircle (2 * Real.pi) | rsModSqPCircle k x = (1 + η) * (2 ^ k : ℝ)} ∪
        {x : AddCircle (2 * Real.pi) | rsModSqPCircle k x = (1 - η) * (2 ^ k : ℝ)} :=
  Set.ext fun _ ↦ abs_sub_eq_abs_mul_iff (by positivity)

private lemma ncard_level_sub_le_add_P {k : ℕ} (hk : 1 ≤ k) (δ : ℝ) :
    {x : AddCircle (2 * Real.pi) | rsModSqPCircle k x = (1 - δ) * (2 ^ k : ℝ)}.ncard ≤
      {x : AddCircle (2 * Real.pi) | rsModSqPCircle k x = (1 + δ) * (2 ^ k : ℝ)}.ncard := by
  let Sneg := {x : AddCircle (2 * Real.pi) | rsModSqPCircle k x = (1 - δ) * (2 ^ k : ℝ)}
  let Spos := {x : AddCircle (2 * Real.pi) | rsModSqPCircle k x = (1 + δ) * (2 ^ k : ℝ)}
  let shift : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) :=
    fun x ↦ x + (Real.pi : AddCircle (2 * Real.pi))
  have hsub : shift '' Sneg ⊆ Spos := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : rsModSqPCircle k x = (1 - δ) * (2 ^ k : ℝ) := hx
    change rsModSqPCircle k (x + (Real.pi : AddCircle (2 * Real.pi))) = (1 + δ) * (2 ^ k : ℝ)
    linarith [rsModSqPCircle_sub_eq_neg_add_pi k x]
  have hinj : Set.InjOn shift Sneg := fun _ _ _ _ h ↦ add_right_cancel h
  exact hinj.ncard_image.symm.trans_le (Set.ncard_le_ncard hsub (finite_zeros_rsModSqPCircle hk _))

/-- For $k \ge 1$ and $\eta \ne 0$, the number of zeros of $||P_k(e^{ix})|^2 - 2^k| = |\eta| 2^k$
on `AddCircle (2 * Real.pi)` equals twice the number of zeros of
$|P_k(e^{ix})|^2 = (1 + \eta) 2^k$. -/
theorem ncard_abs_sub_eq_two_mul_ncard_level_P {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη : η ≠ 0) :
    {x : AddCircle (2 * Real.pi) | |rsModSqPCircle k x - (2 ^ k : ℝ)| = |η| * (2 ^ k : ℝ)}.ncard =
      2 * {x : AddCircle (2 * Real.pi) | rsModSqPCircle k x = (1 + η) * (2 ^ k : ℝ)}.ncard := by
  have h2k : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  let Spos := {x : AddCircle (2 * Real.pi) | rsModSqPCircle k x = (1 + η) * (2 ^ k : ℝ)}
  let Sneg := {x : AddCircle (2 * Real.pi) | rsModSqPCircle k x = (1 - η) * (2 ^ k : ℝ)}
  have hdisj : Disjoint Spos Sneg := Set.disjoint_left.mpr fun x hpos hneg ↦ hη <| by
    have hp : rsModSqPCircle k x = (1 + η) * (2 ^ k : ℝ) := hpos
    have hn : rsModSqPCircle k x = (1 - η) * (2 ^ k : ℝ) := hneg
    rcases mul_eq_zero.mp (by linarith : (2 * η) * (2 ^ k : ℝ) = 0) with h2η | hpow
    · linarith
    · exact absurd hpow h2k.ne'
  have heq_ncard : Sneg.ncard = Spos.ncard := le_antisymm (ncard_level_sub_le_add_P hk η)
    (by simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using ncard_level_sub_le_add_P hk (-η))
  rw [abs_sub_two_pow_eq_union_P,
    Set.ncard_union_eq hdisj (finite_zeros_rsModSqPCircle hk _) (finite_zeros_rsModSqPCircle hk _)]
  change Spos.ncard + Sneg.ncard = 2 * Spos.ncard; omega

/-- For $k \ge 1$ and $\eta \ne 0$, the number of zeros of $||Q_k(e^{ix})|^2 - 2^k| = |\eta| 2^k$
on `AddCircle (2 * Real.pi)` equals twice the number of zeros of
$|Q_k(e^{ix})|^2 = (1 + \eta) 2^k$. -/
theorem ncard_abs_sub_eq_two_mul_ncard_level_Q {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη : η ≠ 0) :
    {x : AddCircle (2 * Real.pi) | |rsModSqQCircle k x - (2 ^ k : ℝ)| = |η| * (2 ^ k : ℝ)}.ncard =
      2 * {x : AddCircle (2 * Real.pi) | rsModSqQCircle k x = (1 + η) * (2 ^ k : ℝ)}.ncard := by
  have hlhs :
      {x : AddCircle (2 * Real.pi) | |rsModSqQCircle k x - (2 ^ k : ℝ)| = |η| * (2 ^ k : ℝ)} =
        {x : AddCircle (2 * Real.pi) |
          |rsModSqPCircle k x - (2 ^ k : ℝ)| = |-η| * (2 ^ k : ℝ)} := by
    ext x
    have hsum := rsModSqPCircle_add_rsModSqQCircle k x; rw [pow_succ] at hsum
    simp only [Set.mem_ofPred_eq, abs_neg,
      show rsModSqQCircle k x - (2 ^ k : ℝ) = -(rsModSqPCircle k x - (2 ^ k : ℝ)) by linarith]
  have hrhs :
      {x : AddCircle (2 * Real.pi) | rsModSqQCircle k x = (1 + η) * (2 ^ k : ℝ)} =
        {x : AddCircle (2 * Real.pi) | rsModSqPCircle k x = (1 + (-η)) * (2 ^ k : ℝ)} :=
    Set.ext fun x ↦ rsModSqQCircle_eq_level_iff_P k η x
  rw [hlhs, hrhs]; exact ncard_abs_sub_eq_two_mul_ncard_level_P hk (neg_ne_zero.mpr hη)

/-- At $k = 2, \eta = 0$, the $2\times$-zero-count relation fails because both level sets coincide
with the nonempty finite set $\{x \in \mathbb{R} / 2\pi\mathbb{Z} : |P_2(e^{ix})|^2 = 4\}$. -/
theorem not_ncard_abs_sub_eq_two_mul_zero :
    {x : AddCircle (2 * Real.pi) |
        |rsModSqPCircle 2 x - (2 ^ 2 : ℝ)| = |(0 : ℝ)| * (2 ^ 2 : ℝ)}.ncard ≠
      2 * {x : AddCircle (2 * Real.pi) |
        rsModSqPCircle 2 x = (1 + 0) * (2 ^ 2 : ℝ)}.ncard := by
  let Z := {x : AddCircle (2 * Real.pi) | rsModSqPCircle 2 x = 4}
  have hlhs : {x : AddCircle (2 * Real.pi) |
      |rsModSqPCircle 2 x - (2 ^ 2 : ℝ)| = |(0 : ℝ)| * (2 ^ 2 : ℝ)} = Z := by
    ext x; simp only [Z, Set.mem_ofPred_eq, abs_zero, zero_mul, abs_eq_zero, sub_eq_zero]; norm_num
  have hrhs : {x : AddCircle (2 * Real.pi) |
      rsModSqPCircle 2 x = (1 + 0) * (2 ^ 2 : ℝ)} = Z := by
    ext x; simp only [Z, Set.mem_ofPred_eq, add_zero, one_mul]; norm_num
  have hpos : 2 ≤ Z.ncard := by
    have h := theorem_2_1_zeros_ncard_P (by decide : 1 ≤ 2); norm_num at h; exact h
  rw [hlhs, hrhs]; omega

/-! ### Saffari Band Exclusion and Localized Open-Interval Zero Counts -/

private lemma exists_zero_Ioo_between {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (ha : f a < 0) (hb : 0 < f b) : ∃ z ∈ Set.Ioo (min a b) (max a b), f z = 0 := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc hab.le hf.continuousOn ⟨ha.le, hb.le⟩
    have hza : z ≠ a := fun h ↦ by subst h; linarith
    have hzb : z ≠ b := fun h ↦ by subst h; linarith
    exact ⟨z, ⟨by rw [min_eq_left hab.le]; exact lt_of_le_of_ne hz.1 hza.symm,
      by rw [max_eq_right hab.le]; exact lt_of_le_of_ne hz.2 hzb⟩, hfz⟩
  · linarith
  · obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' hba.le hf.continuousOn ⟨ha.le, hb.le⟩
    have hzb : z ≠ b := fun h ↦ by subst h; linarith
    have hza : z ≠ a := fun h ↦ by subst h; linarith
    exact ⟨z, ⟨by rw [min_eq_right hba.le]; exact lt_of_le_of_ne hz.1 hzb.symm,
      by rw [max_eq_left hba.le]; exact lt_of_le_of_ne hz.2 hza⟩, hfz⟩

private lemma injOn_coe_addCircle_Ico :
    Set.InjOn (fun t : ℝ ↦ (t : AddCircle (2 * Real.pi))) (Set.Ico (0 : ℝ) (2 * Real.pi)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  intro t₁ ht₁ t₂ ht₂ h; dsimp only at h
  have h1 := AddCircle.equivIco_coe_eq (p := 2 * Real.pi) (a := (0 : ℝ))
    (by simpa only [zero_add] using ht₁)
  have h2 := AddCircle.equivIco_coe_eq (p := 2 * Real.pi) (a := (0 : ℝ))
    (by simpa only [zero_add] using ht₂)
  exact congrArg Subtype.val (h1.symm.trans (h ▸ h2))

private lemma rsModSqP_shift_eq_neg {k : ℕ} (t s : ℝ) (hs : s = Real.pi ∨ s = -Real.pi) :
    rsModSqP k (t + s) - (2 : ℝ) ^ k = -(rsModSqP k t - (2 : ℝ) ^ k) := by
  have hsum : ∀ u : ℝ, rsModSqP k u + rsModSqP k (u + Real.pi) = 2 * (2 ^ k : ℝ) := fun u ↦ by
    have hexp : Complex.exp (Complex.I * ((u + Real.pi : ℝ) : ℂ)) =
        -Complex.exp (Complex.I * (u : ℂ)) := by
      rw [Complex.ofReal_add, mul_add, Complex.exp_add,
        show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
        Complex.exp_pi_mul_I, mul_neg_one]
    rw [rsModSqP_def, rsModSqP_def, hexp]
    exact antipodal_norm_sq_P k (by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
  rcases hs with rfl | rfl
  · linarith [hsum t]
  · have hper := periodic_rsModSqP k (t - Real.pi)
    rw [show t - Real.pi + 2 * Real.pi = t + Real.pi by ring] at hper
    rw [← sub_eq_add_neg, ← hper]; linarith [hsum t]

private lemma two_pow_eq_two_mul_pred {k : ℕ} (hk : 1 ≤ k) : 2 ^ k = 2 * 2 ^ (k - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel hk]

private lemma dyadicAngle_half {k : ℕ} (hk : 1 ≤ k) :
    2 * Real.pi * ((2 ^ (k - 1) : ℕ) : ℝ) / (2 ^ k : ℝ) = Real.pi := by
  have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by exact_mod_cast two_pow_eq_two_mul_pred hk
  have hne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
  push_cast; rw [h2k]; field_simp [hne]

private def antipodalFin {k : ℕ} (hk : 1 ≤ k) (j : Fin (2 ^ k)) : Fin (2 ^ k) :=
  if h : j.1 < 2 ^ (k - 1) then
    ⟨j.1 + 2 ^ (k - 1), by have := two_pow_eq_two_mul_pred hk; omega⟩
  else
    ⟨j.1 - 2 ^ (k - 1), by have := j.2; have := two_pow_eq_two_mul_pred hk; omega⟩

private lemma antipodalFin_val_of_lt {k : ℕ} (hk : 1 ≤ k) {j : Fin (2 ^ k)}
    (hj : j.1 < 2 ^ (k - 1)) : (antipodalFin hk j).1 = j.1 + 2 ^ (k - 1) := by
  dsimp only [antipodalFin]; split_ifs; rfl

private lemma antipodalFin_val_of_ge {k : ℕ} (hk : 1 ≤ k) {j : Fin (2 ^ k)}
    (hj : 2 ^ (k - 1) ≤ j.1) : (antipodalFin hk j).1 = j.1 - 2 ^ (k - 1) := by
  dsimp only [antipodalFin]; split_ifs with h <;> first | omega | rfl

private lemma antipodalFin_involutive {k : ℕ} (hk : 1 ≤ k) :
    Function.Involutive (antipodalFin hk) := fun j ↦ by
  have h2k := two_pow_eq_two_mul_pred hk
  apply Fin.ext
  rcases lt_or_ge j.1 (2 ^ (k - 1)) with hj | hj
  · have h1 := antipodalFin_val_of_lt hk hj
    have h2 := antipodalFin_val_of_ge hk (j := antipodalFin hk j) (by omega)
    omega
  · have h1 := antipodalFin_val_of_ge hk hj
    have h2 := antipodalFin_val_of_lt hk (j := antipodalFin hk j) (by have := j.2; omega)
    omega

private lemma dyadicAngle_antipodalFin {k : ℕ} (hk : 1 ≤ k) (j : Fin (2 ^ k)) :
    ∃ s : ℝ, (s = Real.pi ∨ s = -Real.pi) ∧
      dyadicAngle k (antipodalFin hk j).1 = dyadicAngle k j.1 + s ∧
      dyadicAngle k ((antipodalFin hk j).1 + 1) = dyadicAngle k (j.1 + 1) + s := by
  have hhalf : 2 * Real.pi * (2 : ℝ) ^ (k - 1) / (2 : ℝ) ^ k = Real.pi := by
    simpa using dyadicAngle_half hk
  have hbase : ∃ s : ℝ, (s = Real.pi ∨ s = -Real.pi) ∧
      dyadicAngle k (antipodalFin hk j).1 = dyadicAngle k j.1 + s := by
    rcases lt_or_ge j.1 (2 ^ (k - 1)) with hj | hj
    · refine ⟨Real.pi, Or.inl rfl, ?_⟩
      rw [antipodalFin_val_of_lt hk hj, dyadicAngle_def, dyadicAngle_def]; push_cast
      linarith [show 2 * Real.pi * ((j.1 : ℝ) + (2 : ℝ) ^ (k - 1)) / (2 : ℝ) ^ k =
        2 * Real.pi * (j.1 : ℝ) / (2 : ℝ) ^ k +
          2 * Real.pi * (2 : ℝ) ^ (k - 1) / (2 : ℝ) ^ k by ring]
    · refine ⟨-Real.pi, Or.inr rfl, ?_⟩
      rw [antipodalFin_val_of_ge hk hj, dyadicAngle_def, dyadicAngle_def, Int.ofNat_sub hj]
      push_cast
      linarith [show 2 * Real.pi * ((j.1 : ℝ) - (2 : ℝ) ^ (k - 1)) / (2 : ℝ) ^ k =
        2 * Real.pi * (j.1 : ℝ) / (2 : ℝ) ^ k -
          2 * Real.pi * (2 : ℝ) ^ (k - 1) / (2 : ℝ) ^ k by ring]
  obtain ⟨s, hs, ha⟩ := hbase
  exact ⟨s, hs, ha,
    by linarith [dyadicAngle_succ_sub k (antipodalFin hk j).1, dyadicAngle_succ_sub k j.1]⟩

private lemma antipodalFin_mem_dyadicZeroIntervalsP {k : ℕ} (hk : 1 ≤ k) {j : Fin (2 ^ k)}
    (hj : j ∈ dyadicZeroIntervalsP k) : antipodalFin hk j ∈ dyadicZeroIntervalsP k := by
  rw [mem_dyadicZeroIntervalsP] at hj ⊢
  obtain ⟨t, ht, hval⟩ := hj
  obtain ⟨s, hs, ha, hb⟩ := dyadicAngle_antipodalFin hk j
  exact ⟨t + s, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    by linarith [rsModSqP_shift_eq_neg (k := k) t s hs]⟩

/-- Saffari band-exclusion count for $P_k$: for every $\eta \in (-1/2, 1/2)$ with $\eta \ne 0$
and every $\varepsilon > 0$, for all sufficiently large $k \ge 2$, more than
$\#\mathrm{dyadicZeroIntervalsP}(k) - (1 + \varepsilon) |\eta| 2^k$ zero-bearing dyadic intervals
$[t_j, t_{j+1}]$ contain a solution of $||P_k(e^{it})|^2 - 2^k| = |\eta| 2^k$ strictly inside
$(t_j, t_{j+1})$. -/
theorem abs_deviation_open_intervals_P {η ε : ℝ} (hη : |η| < 1 / 2) (hη0 : η ≠ 0) (hε : 0 < ε) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k ≥ k₀,
      ∃ G : Finset (Fin (2 ^ k)),
        G ⊆ dyadicZeroIntervalsP k ∧
        (∀ j ∈ G, ∃ t ∈ Set.Ioo (dyadicAngle k j.1) (dyadicAngle k (j.1 + 1)),
          |rsModSqP k t - (2 ^ k : ℝ)| = |η| * (2 ^ k : ℝ)) ∧
        ((dyadicZeroIntervalsP k).card : ℝ) - (1 + ε) * |η| * (2 ^ k : ℝ) < (G.card : ℝ) := by
  classical
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.mp
    (Polynomial.eventually_volume_norm_eval_rudinShapiroP_sq_sub_le (by linarith) hη0 hε)
  refine ⟨max k₁ 2, le_max_right _ _, fun k hk ↦ ?_⟩
  let B : Set ℝ := {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
    |rsModSqP k t - (2 ^ k : ℝ)| ≤ |η| * (2 ^ k : ℝ)}
  have hvolB_lt : (MeasureTheory.volume B).toReal < 2 * Real.pi * (1 + ε) * |η| := by
    convert hk₁ k (le_trans (le_max_left _ _) hk) using 3
    ext t; simp only [B, Set.mem_ofPred_eq, rsModSqP_def]
  have hvolB_ne_top : MeasureTheory.volume B ≠ ⊤ :=
    ((MeasureTheory.measure_mono (fun _ ht ↦ ht.1 : B ⊆ Set.Ico 0 (2 * Real.pi))).trans_lt
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne
  let bad : Finset (Fin (2 ^ k)) := (dyadicZeroIntervalsP k).filter fun j ↦
    ∀ t ∈ Set.Icc (dyadicAngle k j.1) (dyadicAngle k (j.1 + 1)),
      |rsModSqP k t - (2 ^ k : ℝ)| ≤ |η| * (2 ^ k : ℝ)
  have hbad_vol : (bad.card : ℝ) * (2 * Real.pi / (2 ^ k : ℝ)) ≤
      (MeasureTheory.volume B).toReal := by
    let U : Fin (2 ^ k) → Set ℝ := fun j ↦ Set.Ioo (dyadicAngle k j.1) (dyadicAngle k (j.1 + 1))
    have hsub : (⋃ j ∈ bad, U j) ⊆ B := fun t ht ↦ by
      simp only [Set.mem_iUnion, exists_prop] at ht
      obtain ⟨j, hj, htU⟩ := ht
      exact ⟨⟨le_trans (dyadicAngle_nonneg k j) htU.1.le,
        lt_of_lt_of_le htU.2 (dyadicAngle_succ_le_two_pi k j)⟩,
        (Finset.mem_filter.mp hj).2 t ⟨htU.1.le, htU.2.le⟩⟩
    have hdisj := (pairwiseDisjoint_dyadicIoo k).subset (Set.subset_univ (bad : Set _))
    have hunion_vol : MeasureTheory.volume (⋃ j ∈ bad, U j) =
        ENNReal.ofReal ((bad.card : ℝ) * (2 * Real.pi / (2 ^ k : ℝ))) := by
      rw [MeasureTheory.measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioo,
        Finset.sum_congr rfl fun j _ ↦ by rw [Real.volume_Ioo, dyadicAngle_succ_sub],
        Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hle_enn := hunion_vol ▸ MeasureTheory.measure_mono hsub
    have hnonneg : 0 ≤ (bad.card : ℝ) * (2 * Real.pi / (2 ^ k : ℝ)) := by positivity
    simpa only [ENNReal.toReal_ofReal hnonneg] using ENNReal.toReal_mono hvolB_ne_top hle_enn
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hbad_lt : (bad.card : ℝ) < (1 + ε) * |η| * (2 ^ k : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right (lt_of_le_of_lt hbad_vol hvolB_lt) h2k_pos
    have hlhs : (bad.card : ℝ) * (2 * Real.pi / (2 ^ k : ℝ)) * (2 ^ k : ℝ) =
        (bad.card : ℝ) * (2 * Real.pi) := by field_simp [h2k_pos.ne']
    have hmul : (bad.card : ℝ) * (2 * Real.pi) < 2 * Real.pi * ((1 + ε) * |η| * (2 ^ k : ℝ)) := by
      linarith
    nlinarith [Real.two_pi_pos]
  let G : Finset (Fin (2 ^ k)) := dyadicZeroIntervalsP k \ bad
  have hcard_R : (G.card : ℝ) + (bad.card : ℝ) = ((dyadicZeroIntervalsP k).card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  refine ⟨G, Finset.sdiff_subset, fun j hj ↦ ?_, by linarith⟩
  obtain ⟨hj_zero, hj_not_bad⟩ := Finset.mem_sdiff.mp hj
  obtain ⟨s₀, hs₀_mem, hs₀_val⟩ := mem_dyadicZeroIntervalsP.mp hj_zero
  have hex_gt : ∃ s₁ ∈ Set.Icc (dyadicAngle k j.1) (dyadicAngle k (j.1 + 1)),
      |η| * (2 ^ k : ℝ) < |rsModSqP k s₁ - (2 ^ k : ℝ)| := by
    by_contra hno; push Not at hno; exact hj_not_bad (Finset.mem_filter.mpr ⟨hj_zero, hno⟩)
  obtain ⟨s₁, hs₁_mem, hs₁_gt⟩ := hex_gt
  let g : ℝ → ℝ := fun t ↦ |rsModSqP k t - (2 ^ k : ℝ)| - |η| * (2 ^ k : ℝ)
  have hg_cont : Continuous g :=
    ((continuous_rsModSqP k).sub continuous_const).abs.sub continuous_const
  have hgs₀ : g s₀ < 0 := by
    simp only [g, hs₀_val, sub_self, abs_zero, zero_sub, neg_lt_zero]
    exact mul_pos (abs_pos.mpr hη0) h2k_pos
  obtain ⟨z, hz_mem, hgz⟩ := exists_zero_Ioo_between hg_cont hgs₀ (sub_pos.mpr hs₁_gt)
  exact ⟨z, ⟨lt_of_le_of_lt (le_min hs₀_mem.1 hs₁_mem.1) hz_mem.1,
    lt_of_lt_of_le hz_mem.2 (max_le hs₀_mem.2 hs₁_mem.2)⟩, sub_eq_zero.mp hgz⟩

/-- Saffari band-exclusion count for $Q_k$: for every $\eta \in (-1/2, 1/2)$ with $\eta \ne 0$
and every $\varepsilon > 0$, for all sufficiently large $k \ge 2$, more than
$\#\mathrm{dyadicZeroIntervalsQ}(k) - (1 + \varepsilon) |\eta| 2^k$ zero-bearing dyadic intervals
$[t_j, t_{j+1}]$ contain a solution of $||Q_k(e^{it})|^2 - 2^k| = |\eta| 2^k$ strictly inside
$(t_j, t_{j+1})$. -/
theorem abs_deviation_open_intervals_Q {η ε : ℝ} (hη : |η| < 1 / 2) (hη0 : η ≠ 0) (hε : 0 < ε) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k ≥ k₀,
      ∃ G : Finset (Fin (2 ^ k)),
        G ⊆ dyadicZeroIntervalsQ k ∧
        (∀ j ∈ G, ∃ t ∈ Set.Ioo (dyadicAngle k j.1) (dyadicAngle k (j.1 + 1)),
          |rsModSqQ k t - (2 ^ k : ℝ)| = |η| * (2 ^ k : ℝ)) ∧
        ((dyadicZeroIntervalsQ k).card : ℝ) - (1 + ε) * |η| * (2 ^ k : ℝ) < (G.card : ℝ) := by
  obtain ⟨k₀, hk₀2, hk₀⟩ := abs_deviation_open_intervals_P hη hη0 hε
  refine ⟨k₀, hk₀2, fun k hk ↦ ?_⟩
  obtain ⟨G, hGsub, hGzero, hGcard⟩ := hk₀ k hk
  refine ⟨G, by rwa [dyadicZeroIntervalsQ_eq_P], fun j hj ↦ ?_,
    by rwa [dyadicZeroIntervalsQ_eq_P]⟩
  obtain ⟨t, ht, hval⟩ := hGzero j hj
  have hsum := rsModSqP_add_rsModSqQ k t; rw [pow_succ] at hsum
  exact ⟨t, ht, by
    rwa [show rsModSqQ k t - (2 ^ k : ℝ) = -(rsModSqP k t - (2 ^ k : ℝ)) by linarith, abs_neg]⟩

/-- For every $\eta \in (-1/2, 1/2)$ with $\eta \ne 0$ and every $\varepsilon > 0$, for all
sufficiently large $k$, at least $(1/2 - |\eta| - \varepsilon) 2^k / 2$ zero-bearing dyadic
intervals $[t_j, t_{j+1}]$ ($j \in \mathrm{dyadicZeroIntervalsP}\ k$) contain a solution of
$|P_k(e^{it})|^2 = (1 + \eta) 2^k$ strictly inside the open interval $(t_j, t_{j+1})$. -/
theorem theorem_2_2_open_intervals_P {η ε : ℝ} (hη : |η| < 1 / 2) (hη0 : η ≠ 0) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∃ I : Finset (Fin (2 ^ k)),
        I ⊆ dyadicZeroIntervalsP k ∧
        (∀ j ∈ I, ∃ t ∈ Set.Ioo (dyadicAngle k j.1) (dyadicAngle k (j.1 + 1)),
          rsModSqP k t = (1 + η) * (2 ^ k : ℝ)) ∧
        (1 / 2 - |η| - ε) * (2 ^ k : ℝ) / 2 ≤ (I.card : ℝ) := by
  classical
  obtain ⟨k₀, hk₀2, hk₀⟩ := abs_deviation_open_intervals_P hη hη0 hε
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hk2 : 2 ≤ k := hk₀2.trans hk
  have hk1 : 1 ≤ k := by omega
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  obtain ⟨G, hGsub, hGzero, hGcard⟩ := hk₀ k hk
  let Ipos : Finset (Fin (2 ^ k)) := (dyadicZeroIntervalsP k).filter fun j ↦
    ∃ t ∈ Set.Ioo (dyadicAngle k j.1) (dyadicAngle k (j.1 + 1)),
      rsModSqP k t = (1 + η) * (2 ^ k : ℝ)
  let Ineg : Finset (Fin (2 ^ k)) := (dyadicZeroIntervalsP k).filter fun j ↦
    ∃ t ∈ Set.Ioo (dyadicAngle k j.1) (dyadicAngle k (j.1 + 1)),
      rsModSqP k t = (1 - η) * (2 ^ k : ℝ)
  have hG_union : G ⊆ Ipos ∪ Ineg := fun j hj ↦ by
    obtain ⟨z, hz_Ioo, habs⟩ := hGzero j hj
    rw [Finset.mem_union]
    rcases (abs_sub_eq_abs_mul_iff h2k_pos).mp habs with hpos | hneg
    · exact Or.inl (Finset.mem_filter.mpr ⟨hGsub hj, z, hz_Ioo, hpos⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hGsub hj, z, hz_Ioo, hneg⟩)
  have hIneg_le : Ineg.card ≤ Ipos.card := by
    have himg_sub : Ineg.image (antipodalFin hk1) ⊆ Ipos := fun j' hj' ↦ by
      obtain ⟨j, hj_neg, rfl⟩ := Finset.mem_image.mp hj'
      obtain ⟨hj_zero, t, ht_Ioo, ht_val⟩ := Finset.mem_filter.mp hj_neg
      obtain ⟨s, hs, ha, hb⟩ := dyadicAngle_antipodalFin hk1 j
      exact Finset.mem_filter.mpr ⟨antipodalFin_mem_dyadicZeroIntervalsP hk1 hj_zero,
        t + s, ⟨by linarith [ht_Ioo.1], by linarith [ht_Ioo.2]⟩,
        by linarith [rsModSqP_shift_eq_neg (k := k) t s hs]⟩
    exact (Finset.card_image_of_injective Ineg
      (antipodalFin_involutive hk1).injective).symm.trans_le (Finset.card_le_card himg_sub)
  have hG_le : G.card ≤ 2 * Ipos.card := by
    have h1 := (Finset.card_le_card hG_union).trans (Finset.card_union_le Ipos Ineg); omega
  have hG_le_R : (G.card : ℝ) ≤ 2 * (Ipos.card : ℝ) := by exact_mod_cast hG_le
  have hεη : ε * |η| * (2 ^ k : ℝ) < ε * (2 ^ k : ℝ) :=
    mul_lt_mul_of_pos_right (by nlinarith [hη, hε]) h2k_pos
  refine ⟨Ipos, Finset.filter_subset _ _, fun j hj ↦ (Finset.mem_filter.mp hj).2, ?_⟩
  linarith [theorem_2_1_intervals_P hk2]

/-- For every $\eta \in (-1/2, 1/2)$ with $\eta \ne 0$ and every $\varepsilon > 0$, for all
sufficiently large $k$, at least $(1/2 - |\eta| - \varepsilon) 2^k / 2$ zero-bearing dyadic
intervals $[t_j, t_{j+1}]$ ($j \in \mathrm{dyadicZeroIntervalsQ}\ k$) contain a solution of
$|Q_k(e^{it})|^2 = (1 + \eta) 2^k$ strictly inside the open interval $(t_j, t_{j+1})$. -/
theorem theorem_2_2_open_intervals_Q {η ε : ℝ} (hη : |η| < 1 / 2) (hη0 : η ≠ 0) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∃ I : Finset (Fin (2 ^ k)),
        I ⊆ dyadicZeroIntervalsQ k ∧
        (∀ j ∈ I, ∃ t ∈ Set.Ioo (dyadicAngle k j.1) (dyadicAngle k (j.1 + 1)),
          rsModSqQ k t = (1 + η) * (2 ^ k : ℝ)) ∧
        (1 / 2 - |η| - ε) * (2 ^ k : ℝ) / 2 ≤ (I.card : ℝ) := by
  obtain ⟨k₀, hk₀⟩ := theorem_2_2_open_intervals_P (η := -η)
    (by simpa only [abs_neg] using hη) (neg_ne_zero.mpr hη0) hε
  refine ⟨k₀, fun k hk ↦ ?_⟩
  obtain ⟨I, hIsub, hIzero, hIcard⟩ := hk₀ k hk
  refine ⟨I, by rwa [dyadicZeroIntervalsQ_eq_P], fun j hj ↦ ?_,
    by simpa only [abs_neg] using hIcard⟩
  obtain ⟨t, ht_Ioo, ht_val⟩ := hIzero j hj
  exact ⟨t, ht_Ioo, (rsModSqQ_eq_level_iff_P k η t).mpr ht_val⟩

/-! ### Asymptotic Level-Set Zero Counts and Power-Saving Subsumption -/

/-- For every $\eta \in (-1/2, 1/2)$ and $\varepsilon > 0$, there exists $k_0 \in \mathbb{N}$ such
that for all $k \ge k_0$, the equation $|P_k(e^{it})|^2 = (1 + \eta) 2^k$ has at least
$(1/2 - |\eta| - \varepsilon) 2^k / 2$ distinct zeros in $[0, 2\pi)$. -/
theorem theorem_2_2_zeros_Ico_P {η ε : ℝ} (hη : |η| < 1 / 2) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∃ S : Finset ℝ,
        (∀ t ∈ S, t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
          rsModSqP k t = (1 + η) * (2 ^ k : ℝ)) ∧
        (1 / 2 - |η| - ε) * (2 ^ k : ℝ) / 2 ≤ (S.card : ℝ) := by
  classical
  by_cases hη0 : η = 0
  · subst hη0
    refine ⟨0, fun k _ ↦ ?_⟩
    obtain ⟨S, hS, hcard⟩ := theorem_2_1_zeros_Ico_P k
    have h2k_nonneg : (0 : ℝ) ≤ (2 ^ k : ℝ) := by positivity
    refine ⟨S, fun t ht ↦ by simpa only [add_zero, one_mul] using hS t ht, ?_⟩
    simp only [abs_zero, sub_zero]; nlinarith
  · obtain ⟨k₀, hk₀⟩ := theorem_2_2_open_intervals_P hη hη0 hε
    refine ⟨k₀, fun k hk ↦ ?_⟩
    obtain ⟨I, _, hIzero, hIcard⟩ := hk₀ k hk
    let pick : Fin (2 ^ k) → ℝ := fun j ↦ if hj : j ∈ I then Classical.choose (hIzero j hj) else 0
    have hpick : ∀ j (hj : j ∈ I),
        pick j ∈ Set.Ioo (dyadicAngle k j.1) (dyadicAngle k (j.1 + 1)) ∧
          rsModSqP k (pick j) = (1 + η) * (2 ^ k : ℝ) := fun j hj ↦ by
      dsimp only [pick]; split_ifs; exact Classical.choose_spec (hIzero j hj)
    have hinj : Set.InjOn pick (I : Set (Fin (2 ^ k))) := fun j₁ hj₁ j₂ hj₂ heq ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (pairwiseDisjoint_dyadicIoo k (Set.mem_univ j₁)
        (Set.mem_univ j₂) hne) (hpick j₁ hj₁).1 (heq ▸ (hpick j₂ hj₂).1)
    refine ⟨I.image pick, fun t ht ↦ ?_, by rwa [Finset.card_image_of_injOn hinj]⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨⟨le_trans (dyadicAngle_nonneg k j) (hpick j hj).1.1.le,
      lt_of_lt_of_le (hpick j hj).1.2 (dyadicAngle_succ_le_two_pi k j)⟩, (hpick j hj).2⟩

/-- For every $\eta \in (-1/2, 1/2)$ and $\varepsilon > 0$, there exists $k_0 \in \mathbb{N}$ such
that for all $k \ge k_0$, the equation $|Q_k(e^{it})|^2 = (1 + \eta) 2^k$ has at least
$(1/2 - |\eta| - \varepsilon) 2^k / 2$ distinct zeros in $[0, 2\pi)$. -/
theorem theorem_2_2_zeros_Ico_Q {η ε : ℝ} (hη : |η| < 1 / 2) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∃ S : Finset ℝ,
        (∀ t ∈ S, t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
          rsModSqQ k t = (1 + η) * (2 ^ k : ℝ)) ∧
        (1 / 2 - |η| - ε) * (2 ^ k : ℝ) / 2 ≤ (S.card : ℝ) := by
  obtain ⟨k₀, hk₀⟩ := theorem_2_2_zeros_Ico_P (η := -η) (by simpa only [abs_neg] using hη) hε
  refine ⟨k₀, fun k hk ↦ ?_⟩
  obtain ⟨S, hS, hcard⟩ := hk₀ k hk
  exact ⟨S, fun t ht ↦ ⟨(hS t ht).1, (rsModSqQ_eq_level_iff_P k η t).mpr (hS t ht).2⟩,
    by simpa only [abs_neg] using hcard⟩

/-- For every $\eta \in (-1/2, 1/2)$ and $\varepsilon > 0$, there exists $k_0 \in \mathbb{N}$ such
that for all $k \ge k_0$, the equation $|P_k(e^{it})|^2 = (1 + \eta) 2^k$ has at least
$(1/2 - |\eta| - \varepsilon) 2^k / 2$ distinct zeros on `AddCircle (2 * Real.pi)`. -/
theorem theorem_2_2_zeros_P {η ε : ℝ} (hη : |η| < 1 / 2) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∃ S : Finset (AddCircle (2 * Real.pi)),
        (∀ t ∈ S, rsModSqPCircle k t = (1 + η) * (2 ^ k : ℝ)) ∧
        (1 / 2 - |η| - ε) * (2 ^ k : ℝ) / 2 ≤ (S.card : ℝ) := by
  classical
  obtain ⟨k₀, hk₀⟩ := theorem_2_2_zeros_Ico_P hη hε
  refine ⟨k₀, fun k hk ↦ ?_⟩
  obtain ⟨S₀, hS₀, hcard⟩ := hk₀ k hk
  refine ⟨S₀.image (fun t : ℝ ↦ (t : AddCircle (2 * Real.pi))), fun x hx ↦ ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    rw [rsModSqPCircle_coe]; exact (hS₀ t ht).2
  · rwa [Finset.card_image_of_injOn (injOn_coe_addCircle_Ico.mono fun t ht ↦ (hS₀ t ht).1)]

/-- For every $\eta \in (-1/2, 1/2)$ and $\varepsilon > 0$, there exists $k_0 \in \mathbb{N}$ such
that for all $k \ge k_0$, the equation $|Q_k(e^{it})|^2 = (1 + \eta) 2^k$ has at least
$(1/2 - |\eta| - \varepsilon) 2^k / 2$ distinct zeros on `AddCircle (2 * Real.pi)`. -/
theorem theorem_2_2_zeros_Q {η ε : ℝ} (hη : |η| < 1 / 2) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∃ S : Finset (AddCircle (2 * Real.pi)),
        (∀ t ∈ S, rsModSqQCircle k t = (1 + η) * (2 ^ k : ℝ)) ∧
        (1 / 2 - |η| - ε) * (2 ^ k : ℝ) / 2 ≤ (S.card : ℝ) := by
  obtain ⟨k₀, hk₀⟩ := theorem_2_2_zeros_P (η := -η) (by simpa only [abs_neg] using hη) hε
  refine ⟨k₀, fun k hk ↦ ?_⟩
  obtain ⟨S, hS, hcard⟩ := hk₀ k hk
  exact ⟨S, fun t ht ↦ (rsModSqQCircle_eq_level_iff_P k η t).mpr (hS t ht),
    by simpa only [abs_neg] using hcard⟩

/-- Filter form of the asymptotic distinct-zero lower bound on `AddCircle (2 * Real.pi)` for
$P_k$. -/
theorem eventually_theorem_2_2_zeros_P {η ε : ℝ} (hη : |η| < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ k in Filter.atTop,
      ∃ S : Finset (AddCircle (2 * Real.pi)),
        (∀ t ∈ S, rsModSqPCircle k t = (1 + η) * (2 ^ k : ℝ)) ∧
        (1 / 2 - |η| - ε) * (2 ^ k : ℝ) / 2 ≤ (S.card : ℝ) :=
  Filter.eventually_atTop.mpr (theorem_2_2_zeros_P hη hε)

/-- Filter form of the asymptotic distinct-zero lower bound on `AddCircle (2 * Real.pi)` for
$Q_k$. -/
theorem eventually_theorem_2_2_zeros_Q {η ε : ℝ} (hη : |η| < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ k in Filter.atTop,
      ∃ S : Finset (AddCircle (2 * Real.pi)),
        (∀ t ∈ S, rsModSqQCircle k t = (1 + η) * (2 ^ k : ℝ)) ∧
        (1 / 2 - |η| - ε) * (2 ^ k : ℝ) / 2 ≤ (S.card : ℝ) :=
  Filter.eventually_atTop.mpr (theorem_2_2_zeros_Q hη hε)

/-- `Set.ncard` lower bound on `AddCircle (2 * Real.pi)` for $P_k$: for every
$\eta \in (-1/2, 1/2)$ and $\varepsilon > 0$, there exists $k_0 \in \mathbb{N}$ such that for all
$k \ge k_0$,
$(1/2 - |\eta| - \varepsilon) 2^k / 2 \le
\#\{t \in \mathbb{R} / 2\pi\mathbb{Z} : |P_k(e^{it})|^2 = (1 + \eta) 2^k\}$. -/
theorem theorem_2_2_zeros_ncard_P {η ε : ℝ} (hη : |η| < 1 / 2) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (1 / 2 - |η| - ε) * (2 ^ k : ℝ) / 2 ≤
        ({t : AddCircle (2 * Real.pi) |
          rsModSqPCircle k t = (1 + η) * (2 ^ k : ℝ)}.ncard : ℝ) := by
  obtain ⟨k₀, hk₀⟩ := theorem_2_2_zeros_P hη hε
  refine ⟨max k₀ 1, fun k hk ↦ ?_⟩
  obtain ⟨S, hS, hcard⟩ := hk₀ k (le_trans (le_max_left _ _) hk)
  have hle : S.card ≤ {t : AddCircle (2 * Real.pi) |
      rsModSqPCircle k t = (1 + η) * (2 ^ k : ℝ)}.ncard := by
    rw [← Set.ncard_coe_finset S]
    exact Set.ncard_le_ncard (fun t ht ↦ hS t ht)
      (finite_zeros_rsModSqPCircle (le_trans (le_max_right _ _) hk) _)
  exact hcard.trans (Nat.cast_le.mpr hle)

/-- `Set.ncard` lower bound on `AddCircle (2 * Real.pi)` for $Q_k$: for every
$\eta \in (-1/2, 1/2)$ and $\varepsilon > 0$, there exists $k_0 \in \mathbb{N}$ such that for all
$k \ge k_0$,
$(1/2 - |\eta| - \varepsilon) 2^k / 2 \le
\#\{t \in \mathbb{R} / 2\pi\mathbb{Z} : |Q_k(e^{it})|^2 = (1 + \eta) 2^k\}$. -/
theorem theorem_2_2_zeros_ncard_Q {η ε : ℝ} (hη : |η| < 1 / 2) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (1 / 2 - |η| - ε) * (2 ^ k : ℝ) / 2 ≤
        ({t : AddCircle (2 * Real.pi) |
          rsModSqQCircle k t = (1 + η) * (2 ^ k : ℝ)}.ncard : ℝ) := by
  obtain ⟨k₀, hk₀⟩ := theorem_2_2_zeros_ncard_P (η := -η) (by simpa only [abs_neg] using hη) hε
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have heq : {t : AddCircle (2 * Real.pi) | rsModSqQCircle k t = (1 + η) * (2 ^ k : ℝ)} =
      {t : AddCircle (2 * Real.pi) | rsModSqPCircle k t = (1 + (-η)) * (2 ^ k : ℝ)} :=
    Set.ext fun t ↦ rsModSqQCircle_eq_level_iff_P k η t
  rw [heq]; simpa only [abs_neg] using hk₀ k hk

/-- Filter `Set.ncard` form of the asymptotic zero-count lower bound on `AddCircle (2 * Real.pi)`
for $P_k$. -/
theorem eventually_theorem_2_2_zeros_ncard_P {η ε : ℝ} (hη : |η| < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ k in Filter.atTop,
      (1 / 2 - |η| - ε) * (2 ^ k : ℝ) / 2 ≤
        ({t : AddCircle (2 * Real.pi) |
          rsModSqPCircle k t = (1 + η) * (2 ^ k : ℝ)}.ncard : ℝ) :=
  Filter.eventually_atTop.mpr (theorem_2_2_zeros_ncard_P hη hε)

/-- Filter `Set.ncard` form of the asymptotic zero-count lower bound on `AddCircle (2 * Real.pi)`
for $Q_k$. -/
theorem eventually_theorem_2_2_zeros_ncard_Q {η ε : ℝ} (hη : |η| < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ k in Filter.atTop,
      (1 / 2 - |η| - ε) * (2 ^ k : ℝ) / 2 ≤
        ({t : AddCircle (2 * Real.pi) |
          rsModSqQCircle k t = (1 + η) * (2 ^ k : ℝ)}.ncard : ℝ) :=
  Filter.eventually_atTop.mpr (theorem_2_2_zeros_ncard_Q hη hε)

/-- Uniform power-saving corollary for $|P_k(e^{it})|^2$ and $|Q_k(e^{it})|^2$: there exists an
absolute constant $A > 0$ such that for every $\eta \in \mathbb{R}$ with $|\eta| \le 2^{-11}$ and
all sufficiently large $k$, both equations $|P_k(e^{it})|^2 = (1 + \eta) 2^k$ and
$|Q_k(e^{it})|^2 = (1 + \eta) 2^k$ have at least $A (2^k)^{0.5394282}$ distinct zeros on
`AddCircle (2 * Real.pi)`. -/
theorem exists_pos_const_subsumes_ac18_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ η : ℝ, |η| ≤ (2 : ℝ) ^ (-11 : ℤ) →
      ∃ k₀ : ℕ, ∀ k ≥ k₀,
        (∃ S : Finset (AddCircle (2 * Real.pi)),
          (∀ t ∈ S, rsModSqPCircle k t = (1 + η) * (2 ^ k : ℝ)) ∧
          A * ((2 ^ k : ℝ) ^ (0.5394282 : ℝ)) ≤ (S.card : ℝ)) ∧
        (∃ S : Finset (AddCircle (2 * Real.pi)),
          (∀ t ∈ S, rsModSqQCircle k t = (1 + η) * (2 ^ k : ℝ)) ∧
          A * ((2 ^ k : ℝ) ^ (0.5394282 : ℝ)) ≤ (S.card : ℝ)) := by
  refine ⟨1 / 16, by norm_num, fun η hη_le ↦ ?_⟩
  rw [show (2 : ℝ) ^ (-11 : ℤ) = 1 / 2048 by norm_num] at hη_le
  have hη : |η| < 1 / 2 := by linarith
  have hcoeff : (1 / 16 : ℝ) ≤ (1 / 2 - |η| - 1 / 8) / 2 := by linarith
  obtain ⟨k₁, hk₁⟩ := theorem_2_2_zeros_P hη (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨k₂, hk₂⟩ := theorem_2_2_zeros_Q hη (by norm_num : (0 : ℝ) < 1 / 8)
  refine ⟨max k₁ k₂, fun k hk ↦ ?_⟩
  have h1le : (1 : ℝ) ≤ (2 ^ k : ℝ) := one_le_pow₀ (by norm_num)
  have hrpow : ((2 ^ k : ℝ) ^ (0.5394282 : ℝ)) ≤ (2 ^ k : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le h1le (by norm_num : (0.5394282 : ℝ) ≤ 1)
  have hlow : (1 / 16 : ℝ) * ((2 ^ k : ℝ) ^ (0.5394282 : ℝ)) ≤
      (1 / 2 - |η| - 1 / 8) * (2 ^ k : ℝ) / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hcoeff (by positivity : (0 : ℝ) ≤ (2 ^ k : ℝ))
    linarith
  obtain ⟨SP, hSP, hcardP⟩ := hk₁ k (le_trans (le_max_left _ _) hk)
  obtain ⟨SQ, hSQ, hcardQ⟩ := hk₂ k (le_trans (le_max_right _ _) hk)
  exact ⟨⟨SP, hSP, hlow.trans hcardP⟩, ⟨SQ, hSQ, hlow.trans hcardQ⟩⟩

/-! ### Concrete Intended-Domain Witnesses and Open-Interval Boundary Check -/

private lemma rsModSqP_two_factored (t : ℝ) :
    rsModSqP 2 t = 4 + 8 * Real.cos t * Real.sin t ^ 2 := by
  rw [rsModSqP_two, Real.cos_three_mul, Real.sin_sq]; ring

/-- Concrete intended-domain witness at $k = 2, \eta = 1/4$: the equation
$|P_2(e^{it})|^2 = (1 + 1/4) \cdot 2^2 = 5$ has at least $4$ distinct zeros in $[0, 2\pi)$. -/
theorem witness_zeros_rsModSqP_two_quarter :
    ∃ S : Finset ℝ,
      S.card = 4 ∧
      ∀ t ∈ S, t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
        rsModSqP 2 t = (1 + (1 / 4 : ℝ)) * (2 ^ 2 : ℝ) := by
  classical
  have hpi := Real.pi_pos
  let f : ℝ → ℝ := fun t ↦ rsModSqP 2 t - 5
  have hf : Continuous f := (continuous_rsModSqP 2).sub continuous_const
  have hf0 : f 0 < 0 := by simp [f, rsModSqP_two_factored]; norm_num
  have hf_pi3 : 0 < f (Real.pi / 3) := by
    simp only [f, rsModSqP_two_factored, Real.cos_pi_div_three, Real.sin_pi_div_three]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hf_pi2 : f (Real.pi / 2) < 0 := by
    simp [f, rsModSqP_two_factored, Real.cos_pi_div_two]; norm_num
  have hf_3pi2 : f (3 * Real.pi / 2) < 0 := by
    have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
    simp [f, rsModSqP_two_factored, hcos]; norm_num
  have hf_5pi3 : 0 < f (5 * Real.pi / 3) := by
    have hcos : Real.cos (5 * Real.pi / 3) = 1 / 2 := by
      rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring,
        Real.cos_two_pi_sub, Real.cos_pi_div_three]
    have hsin : Real.sin (5 * Real.pi / 3) = -(√3 / 2) := by
      rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring,
        Real.sin_two_pi_sub, Real.sin_pi_div_three]
    simp only [f, rsModSqP_two_factored, hcos, hsin, neg_sq]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hf_2pi : f (2 * Real.pi) < 0 := by
    simp [f, rsModSqP_two_factored, Real.sin_two_pi]; norm_num
  obtain ⟨z₁, hz₁, hfz₁⟩ := exists_zero_Ioo_between hf hf0 hf_pi3
  obtain ⟨z₂, hz₂, hfz₂⟩ := exists_zero_Ioo_between hf hf_pi2 hf_pi3
  obtain ⟨z₃, hz₃, hfz₃⟩ := exists_zero_Ioo_between hf hf_3pi2 hf_5pi3
  obtain ⟨z₄, hz₄, hfz₄⟩ := exists_zero_Ioo_between hf hf_2pi hf_5pi3
  rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hz₁ hz₃
  rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hz₂ hz₄
  refine ⟨({z₁, z₂, z₃, z₄} : Finset ℝ), ?_, fun t ht ↦ ?_⟩
  · rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
        exact ⟨by linarith [hz₁.2, hz₂.1], by linarith [hz₁.2, hz₃.1],
          by linarith [hz₁.2, hz₄.1]⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
        exact ⟨by linarith [hz₂.2, hz₃.1], by linarith [hz₂.2, hz₄.1]⟩),
      Finset.card_pair (by linarith [hz₃.2, hz₄.1])]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨⟨hz₁.1.le, by linarith [hz₁.2]⟩, by linarith [sub_eq_zero.mp hfz₁]⟩
    · exact ⟨⟨by linarith [hz₂.1], by linarith [hz₂.2]⟩, by linarith [sub_eq_zero.mp hfz₂]⟩
    · exact ⟨⟨by linarith [hz₃.1], by linarith [hz₃.2]⟩, by linarith [sub_eq_zero.mp hfz₃]⟩
    · exact ⟨⟨by linarith [hz₄.1], hz₄.2⟩, by linarith [sub_eq_zero.mp hfz₄]⟩

/-- Non-vacuity check at $\eta = 1/4, \varepsilon = 1/8$ (where
$1/2 - |\eta| - \varepsilon = 1/8 > 0$): for every $N \in \mathbb{N}$, there exist $k \in
\mathbb{N}$ and a finite zero set of $|P_k(e^{it})|^2 = (5/4) \cdot 2^k$ on
`AddCircle (2 * Real.pi)` of cardinality at least $N$. -/
theorem theorem_2_2_unbounded_zeros_quarter (N : ℕ) :
    ∃ k : ℕ, ∃ S : Finset (AddCircle (2 * Real.pi)),
      (∀ t ∈ S, rsModSqPCircle k t = (1 + (1 / 4 : ℝ)) * (2 ^ k : ℝ)) ∧ N ≤ S.card := by
  obtain ⟨k₀, hk₀⟩ := theorem_2_2_zeros_P (η := (1 / 4 : ℝ)) (ε := (1 / 8 : ℝ))
    (by norm_num) (by norm_num)
  let k : ℕ := max k₀ (16 * N)
  obtain ⟨S, hS, hcard⟩ := hk₀ k (le_max_left _ _)
  have hpow_ge : 16 * N ≤ 2 ^ k := (le_max_right k₀ (16 * N)).trans Nat.lt_two_pow_self.le
  have hpow_R : ((16 * N : ℕ) : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast hpow_ge
  have hN_R : (N : ℝ) ≤ (S.card : ℝ) := by
    rw [show (1 / 2 - |(1 / 4 : ℝ)| - 1 / 8) * (2 ^ k : ℝ) / 2 = (2 ^ k : ℝ) / 16 by
      norm_num; ring] at hcard
    push_cast at hpow_R; linarith
  exact ⟨k, S, hS, by exact_mod_cast hN_R⟩

/-- Boundary check at $k = 2, \eta = 0$: no open dyadic interval $(t_j, t_{j+1})$
($j \in \{0, 1, 2, 3\}$) contains a zero of $|P_2(e^{it})|^2 = 4$, showing why the localized
open-interval zero-count statement requires $\eta \ne 0$. -/
theorem no_open_dyadic_zero_rsModSqP_two (j : Fin (2 ^ 2)) :
    ¬ ∃ t ∈ Set.Ioo (dyadicAngle 2 j.1) (dyadicAngle 2 (j.1 + 1)),
      rsModSqP 2 t = (2 ^ 2 : ℝ) := by
  rintro ⟨t, ht, hval⟩
  rw [rsModSqP_two_factored] at hval
  have hmul : Real.cos t * Real.sin t ^ 2 = 0 := by linarith
  have hpi := Real.pi_pos
  have hj_lt : j.1 < 4 := j.2
  rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3) with h0 | h1 | h2 | h3
  · have hlo : 0 < t := by simpa [h0, dyadicAngle_def] using ht.1
    have hhi : t < Real.pi / 2 := by have h := ht.2; simp only [h0, dyadicAngle_def] at h; linarith
    have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, hhi⟩
    nlinarith [sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hlo (by linarith))]
  · have hlo : Real.pi / 2 < t := by have h := ht.1; simp only [h1, dyadicAngle_def] at h; linarith
    have hhi : t < Real.pi := by have h := ht.2; simp only [h1, dyadicAngle_def] at h; linarith
    have hcos : Real.cos t < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hlo (by linarith)
    nlinarith [sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) hhi)]
  · have hlo : Real.pi < t := by have h := ht.1; simp only [h2, dyadicAngle_def] at h; linarith
    have hhi : t < 3 * Real.pi / 2 := by
      have h := ht.2; simp only [h2, dyadicAngle_def] at h; linarith
    have hcos : Real.cos t < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    have hsin : Real.sin t < 0 := by
      have hpos := Real.sin_pos_of_pos_of_lt_pi (x := t - Real.pi) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at hpos; linarith
    nlinarith [sq_pos_of_neg hsin]
  · have hlo : 3 * Real.pi / 2 < t := by
      have h := ht.1; simp only [h3, dyadicAngle_def] at h; linarith
    have hhi : t < 2 * Real.pi := by have h := ht.2; simp only [h3, dyadicAngle_def] at h; linarith
    have hcos : 0 < Real.cos t := by
      simpa only [Real.cos_sub_two_pi] using Real.cos_pos_of_mem_Ioo
        (⟨by linarith, by linarith⟩ : t - 2 * Real.pi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    have hsin : Real.sin t < 0 := by
      have hpos := Real.sin_pos_of_pos_of_lt_pi (x := t - Real.pi) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at hpos; linarith
    nlinarith [sq_pos_of_neg hsin]

end Papers.arxiv_1802_02906

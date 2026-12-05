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

public import PaperLib.Analysis.Polynomial.RudinShapiro.DyadicSpectrum
public import Papers.arxiv_1802_02906.MahlerCircleMeans

/-!
# Trigonometric Polynomials, Littlewood Classes, and Rudin–Shapiro Circle Identities

This module formalizes Section 1 (`main.tex`, lines 78–120, together with the trigonometric
zero-counting step invoked at lines 195–196) of Tamás Erdélyi, *Improved results on the
oscillation of the modulus of the Rudin-Shapiro polynomials on the unit circle*
(`arXiv:1802.02906`), proved from standard Lean axioms:
- **Lines 78–80 & 195–196 ($\mathcal{P}_n^c$ and $\mathcal{T}_n$)**: `mem_degreeLE_iff_natDegree_le`
  for `Polynomial.degreeLE ℂ n`, `IsRealTrigPoly` ($\mathcal{T}_n$), algebraic/topological/periodic
  closure properties, the $2n$ distinct-zero bound `ncard_zeros_Ico_le_two_mul_of_isRealTrigPoly`
  on $[0, 2\pi)$ for nonvanishing $f \in \mathcal{T}_n$, and membership
  `isRealTrigPoly_norm_eval_exp_sq` showing $t \mapsto |p(e^{it})|^2 \in \mathcal{T}_{\deg p}$ for
  real-coefficient $p \in \mathbb{C}[X]$ (specializing to $P_k, Q_k \in \mathcal{T}_{2^k - 1}$).
- **Lines 82–87 & 92–107 ($\mathcal{L}_n \subset \mathcal{K}_n$ and Rudin–Shapiro upper bound)**:
  `IsLittlewoodClass` ($\mathcal{L}_n$), inclusion into `Polynomial.IsUnimodularPoly`
  ($\mathcal{K}_n$), $M_0(f) \le M_2(f) = \sqrt{n + 1}$ in both polynomial and circle-mean forms,
  $P_k, Q_k \in \mathcal{L}_{2^k - 1}$, and $|P_k(z)|, |Q_k(z)| \le \sqrt{2}\sqrt{2^k}$ on
  $\partial D$.
- **Lines 112–119 (unit-circle identities and reversal sign erratum)**: parallelogram step
  `eq_1_1_step`, norm identity `eq_1_1`, antipodal modulus symmetry `eq_1_2`, repaired signed
  reversal identity `erratum_reversal_repaired`, and even-$k$ counterexamples
  `erratum_reversal_counterexample_values`, `erratum_reversal_counterexample`, and
  `erratum_reversal_fails_all_even_pos`.
-/

public section

namespace Papers.arxiv_1802_02906

open Polynomial Set
open scoped Real

/-! ### Complex Algebraic Polynomials $\mathcal{P}_n^c$ and Real Trigonometric Polynomials
$\mathcal{T}_n$ -/

/-- Membership in $\mathcal{P}_n^c$ (`Polynomial.degreeLE ℂ n`) is equivalent to having natural
degree at most $n$. -/
theorem mem_degreeLE_iff_natDegree_le (n : ℕ) (p : ℂ[X]) :
    p ∈ Polynomial.degreeLE ℂ n ↔ p.natDegree ≤ n :=
  Polynomial.mem_degreeLE.trans Polynomial.natDegree_le_iff_degree_le.symm

/-- A function $f : \mathbb{R} \to \mathbb{R}$ belongs to the class $\mathcal{T}_n$ of real
trigonometric polynomials of degree at most $n$ if
$f(t) = a_0 + \sum_{m=1}^n (a_m \cos(m t) + b_m \sin(m t))$ for all $t \in \mathbb{R}$ and some
real coefficients $a, b : \mathbb{N} \to \mathbb{R}$. -/
def IsRealTrigPoly (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ a b : ℕ → ℝ, ∀ t : ℝ,
    f t = a 0 + ∑ m ∈ Finset.Icc 1 n, (a m * Real.cos (m * t) + b m * Real.sin (m * t))

/-- Explicit Fourier-expansion characterization of `IsRealTrigPoly`. -/
theorem isRealTrigPoly_def (n : ℕ) (f : ℝ → ℝ) :
    IsRealTrigPoly n f ↔ ∃ a b : ℕ → ℝ, ∀ t : ℝ,
      f t = a 0 + ∑ m ∈ Finset.Icc 1 n, (a m * Real.cos (m * t) + b m * Real.sin (m * t)) := by
  rfl

/-- Every constant function $t \mapsto c$ belongs to $\mathcal{T}_n$. -/
theorem isRealTrigPoly_const (n : ℕ) (c : ℝ) : IsRealTrigPoly n (fun _ ↦ c) := by
  refine ⟨fun m ↦ if m = 0 then c else 0, fun _ ↦ 0, fun t ↦ ?_⟩
  simp only [↓reduceIte, zero_mul, add_zero]
  rw [Finset.sum_eq_zero (fun m hm ↦ by
    have hm1 : m ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hm).1
    simp [hm1]), add_zero]

/-- Degree monotonicity $\mathcal{T}_m \subseteq \mathcal{T}_n$ for $m \le n$. -/
theorem IsRealTrigPoly.mono {m n : ℕ} {f : ℝ → ℝ} (hf : IsRealTrigPoly m f) (hmn : m ≤ n) :
    IsRealTrigPoly n f := by
  obtain ⟨a, b, hab⟩ := hf
  refine ⟨fun k ↦ if k ≤ m then a k else 0, fun k ↦ if k ≤ m then b k else 0, fun t ↦ ?_⟩
  dsimp only
  rw [hab t, ite_eq_left_iff.mpr fun h ↦ (h (Nat.zero_le m)).elim]
  congr 1
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hmn)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    simp [hkm]
  · intro k hk hnot
    have hkm : ¬ k ≤ m := fun hle ↦ hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hle⟩)
    simp [hkm]

/-- Pointwise sum closure on $\mathcal{T}_n$. -/
theorem IsRealTrigPoly.add {n : ℕ} {f g : ℝ → ℝ}
    (hf : IsRealTrigPoly n f) (hg : IsRealTrigPoly n g) :
    IsRealTrigPoly n (fun t ↦ f t + g t) := by
  obtain ⟨a₁, b₁, h₁⟩ := hf
  obtain ⟨a₂, b₂, h₂⟩ := hg
  refine ⟨fun k ↦ a₁ k + a₂ k, fun k ↦ b₁ k + b₂ k, fun t ↦ ?_⟩
  dsimp only
  rw [h₁ t, h₂ t, add_add_add_comm, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Real scalar-multiplication closure on $\mathcal{T}_n$. -/
theorem IsRealTrigPoly.const_mul {n : ℕ} {f : ℝ → ℝ} (hf : IsRealTrigPoly n f) (c : ℝ) :
    IsRealTrigPoly n (fun t ↦ c * f t) := by
  obtain ⟨a, b, hab⟩ := hf
  refine ⟨fun k ↦ c * a k, fun k ↦ c * b k, fun t ↦ ?_⟩
  dsimp only
  rw [hab t, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pointwise difference closure on $\mathcal{T}_n$. -/
theorem IsRealTrigPoly.sub {n : ℕ} {f g : ℝ → ℝ}
    (hf : IsRealTrigPoly n f) (hg : IsRealTrigPoly n g) :
    IsRealTrigPoly n (fun t ↦ f t - g t) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hf.add (hg.const_mul (-1))

/-- Adding a real constant preserves $\mathcal{T}_n$. -/
theorem IsRealTrigPoly.add_const {n : ℕ} {f : ℝ → ℝ} (hf : IsRealTrigPoly n f) (c : ℝ) :
    IsRealTrigPoly n (fun t ↦ f t + c) :=
  hf.add (isRealTrigPoly_const n c)

/-- Subtracting a real constant preserves $\mathcal{T}_n$. -/
theorem IsRealTrigPoly.sub_const {n : ℕ} {f : ℝ → ℝ} (hf : IsRealTrigPoly n f) (c : ℝ) :
    IsRealTrigPoly n (fun t ↦ f t - c) :=
  hf.sub (isRealTrigPoly_const n c)

/-- Every real trigonometric polynomial $f \in \mathcal{T}_n$ is continuous on $\mathbb{R}$. -/
theorem IsRealTrigPoly.continuous {n : ℕ} {f : ℝ → ℝ} (hf : IsRealTrigPoly n f) :
    Continuous f := by
  obtain ⟨a, b, hab⟩ := hf
  rw [funext hab]
  fun_prop

/-- Every real trigonometric polynomial $f \in \mathcal{T}_n$ is $2\pi$-periodic. -/
theorem IsRealTrigPoly.periodic {n : ℕ} {f : ℝ → ℝ} (hf : IsRealTrigPoly n f) :
    Function.Periodic f (2 * π) := by
  obtain ⟨a, b, hab⟩ := hf
  intro t
  rw [hab (t + 2 * π), hab t]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm_arg : (m : ℝ) * (t + 2 * π) = (m : ℝ) * t + m * (2 * π) := by ring
  rw [hm_arg, Real.cos_periodic.nat_mul m ((m : ℝ) * t),
    Real.sin_periodic.nat_mul m ((m : ℝ) * t)]

private lemma exp_I_mul_pow_eq_cos_add_sin (m : ℕ) (t : ℝ) :
    (Complex.exp (Complex.I * t)) ^ m =
      (Real.cos (m * t) : ℂ) + (Real.sin (m * t) : ℂ) * Complex.I := by
  rw [← Complex.exp_nat_mul, show (m : ℂ) * (Complex.I * (t : ℂ)) =
    (((m : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma exp_I_mul_inv_pow_eq_cos_sub_sin (m : ℕ) (t : ℝ) :
    (Complex.exp (Complex.I * t))⁻¹ ^ m =
      (Real.cos (m * t) : ℂ) - (Real.sin (m * t) : ℂ) * Complex.I := by
  rw [← Complex.exp_neg, ← Complex.exp_nat_mul, show (m : ℂ) * -(Complex.I * (t : ℂ)) =
    ((-((m : ℝ) * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma injOn_exp_I_mul_Ico :
    Set.InjOn (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) (Set.Ico (0 : ℝ) (2 * π)) := by
  intro t₁ ht₁ t₂ ht₂ h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have him : t₁ = t₂ + (k : ℝ) * (2 * π) := by
    simpa [mul_assoc] using congrArg Complex.im hk
  have hlt1 : k < 1 := by
    exact_mod_cast (by nlinarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2, Real.pi_pos] : (k : ℝ) < 1)
  have hgt1 : -1 < k := by
    exact_mod_cast (by nlinarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2, Real.pi_pos] : (-1 : ℝ) < k)
  have hk0 : k = 0 := by omega
  simpa [hk0] using him

/-- Every real trigonometric polynomial $f \in \mathcal{T}_n$ that is not identically zero has
finitely many zeros in $[0, 2\pi)$, and at most $2n$ distinct zeros in $[0, 2\pi)$. -/
theorem ncard_zeros_Ico_le_two_mul_of_isRealTrigPoly {n : ℕ} {f : ℝ → ℝ}
    (hf : IsRealTrigPoly n f) {t₀ : ℝ} (ht₀ : f t₀ ≠ 0) :
    {t ∈ Set.Ico (0 : ℝ) (2 * π) | f t = 0}.Finite ∧
      {t ∈ Set.Ico (0 : ℝ) (2 * π) | f t = 0}.ncard ≤ 2 * n := by
  obtain ⟨a, b, hab⟩ := hf
  let term : ℕ → ℂ[X] := fun m ↦
    C ((a m : ℂ) / 2) * (X ^ (n + m) + X ^ (n - m)) +
      C (-(Complex.I * (b m : ℂ)) / 2) * (X ^ (n + m) - X ^ (n - m))
  let Q : ℂ[X] := C (a 0 : ℂ) * X ^ n + ∑ m ∈ Finset.Icc 1 n, term m
  have hQ_deg : Q.natDegree ≤ 2 * n := by
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_X_pow_le _ _).trans (by omega))
      ((natDegree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_)))
    have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_C_mul_le _ _ |>.trans ((natDegree_add_le _ _).trans
        (max_le (natDegree_X_pow_le _ |>.trans (by omega))
          (natDegree_X_pow_le _ |>.trans (by omega))))
    · exact natDegree_C_mul_le _ _ |>.trans ((natDegree_sub_le _ _).trans
        (max_le (natDegree_X_pow_le _ |>.trans (by omega))
          (natDegree_X_pow_le _ |>.trans (by omega))))
  have hQ_eval : ∀ t : ℝ,
      Q.eval (Complex.exp (Complex.I * t)) = (Complex.exp (Complex.I * t)) ^ n * (f t : ℂ) := by
    intro t
    set z : ℂ := Complex.exp (Complex.I * t)
    have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
    have hterm_eval : ∀ m ∈ Finset.Icc 1 n, (term m).eval z =
        z ^ n * ((a m : ℂ) * (Real.cos (m * t) : ℂ) + (b m : ℂ) * (Real.sin (m * t) : ℂ)) := by
      intro m hm
      have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
      have hsub_pow : z ^ (n - m) = z ^ n * z⁻¹ ^ m := by
        refine mul_right_cancel₀ (pow_ne_zero m hz_ne) ?_
        rw [← pow_add, Nat.sub_add_cancel hmn, mul_assoc, ← mul_pow, inv_mul_cancel₀ hz_ne,
          one_pow, mul_one]
      simp only [term, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, pow_add, hsub_pow]
      rw [exp_I_mul_pow_eq_cos_add_sin m t, exp_I_mul_inv_pow_eq_cos_sub_sin m t]
      calc ((a m : ℂ) / 2) *
              (z ^ n * ((Real.cos (m * t) : ℂ) + (Real.sin (m * t) : ℂ) * Complex.I) +
                z ^ n * ((Real.cos (m * t) : ℂ) - (Real.sin (m * t) : ℂ) * Complex.I)) +
            (-(Complex.I * (b m : ℂ)) / 2) *
              (z ^ n * ((Real.cos (m * t) : ℂ) + (Real.sin (m * t) : ℂ) * Complex.I) -
                z ^ n * ((Real.cos (m * t) : ℂ) - (Real.sin (m * t) : ℂ) * Complex.I))
          = z ^ n * ((a m : ℂ) * (Real.cos (m * t) : ℂ) -
              Complex.I ^ 2 * (b m : ℂ) * (Real.sin (m * t) : ℂ)) := by ring
        _ = z ^ n * ((a m : ℂ) * (Real.cos (m * t) : ℂ) +
              (b m : ℂ) * (Real.sin (m * t) : ℂ)) := by rw [Complex.I_sq]; ring
    have heval_sum : (∑ m ∈ Finset.Icc 1 n, term m).eval z =
        ∑ m ∈ Finset.Icc 1 n, (term m).eval z := map_sum (Polynomial.evalRingHom z) term _
    simp only [Q, eval_add, eval_mul, eval_C, eval_pow, eval_X, heval_sum]
    rw [Finset.sum_congr rfl hterm_eval, ← Finset.mul_sum, hab t]
    push_cast; ring
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    have heval0 : Q.eval (Complex.exp (Complex.I * t₀)) = 0 := by simp [h0]
    rw [hQ_eval t₀] at heval0
    exact mul_ne_zero (pow_ne_zero n (Complex.exp_ne_zero _))
      (Complex.ofReal_ne_zero.mpr ht₀) heval0
  let Z : Set ℝ := {t ∈ Set.Ico (0 : ℝ) (2 * π) | f t = 0}
  let g : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * t)
  have hsub : g '' Z ⊆ (Q.roots.toFinset : Set ℂ) := by
    rintro _ ⟨t, ⟨_, hft⟩, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hQ_ne, IsRoot, hQ_eval t, hft,
      Complex.ofReal_zero, mul_zero]
  have hinj : Set.InjOn g Z := injOn_exp_I_mul_Ico.mono fun _ ht ↦ ht.1
  have hfin : Z.Finite :=
    Set.Finite.of_finite_image ((Finset.finite_toSet Q.roots.toFinset).subset hsub) hinj
  refine ⟨hfin, ?_⟩
  calc Z.ncard = (g '' Z).ncard := hinj.ncard_image.symm
    _ ≤ (Q.roots.toFinset : Set ℂ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = Q.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
    _ ≤ Q.natDegree := card_roots' Q
    _ ≤ 2 * n := hQ_deg

private lemma isRealTrigPoly_cos_nat_mul {m n : ℕ} (hmn : m ≤ n) :
    IsRealTrigPoly n (fun t : ℝ ↦ Real.cos ((m : ℝ) * t)) := by
  by_cases hm0 : m = 0
  · subst hm0; simpa using isRealTrigPoly_const n 1
  · refine ⟨fun k ↦ if k = m then 1 else 0, fun _ ↦ 0, fun t ↦ ?_⟩
    have h0m : (0 : ℕ) ≠ m := Ne.symm hm0
    simp only [h0m, ↓reduceIte, zero_add, zero_mul, add_zero]
    rw [Finset.sum_eq_single m
      (fun k _ hkm ↦ by simp [hkm])
      (fun hnot ↦ (hnot (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm0, hmn⟩)).elim)]
    simp

private lemma isRealTrigPoly_finset_sum {ι : Type*} (s : Finset ι) {n : ℕ} {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ s, IsRealTrigPoly n (g i)) :
    IsRealTrigPoly n (fun t : ℝ ↦ ∑ i ∈ s, g i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRealTrigPoly_const n 0
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hg i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- For every complex polynomial $p \in \mathbb{C}[X]$ with real coefficients
(`∀ j, (p.coeff j).im = 0`), the squared modulus $t \mapsto \|p(e^{it})\|^2$ belongs to
$\mathcal{T}_{\deg p}$. -/
theorem isRealTrigPoly_norm_eval_exp_sq {p : ℂ[X]} (hp : ∀ j, (p.coeff j).im = 0) :
    IsRealTrigPoly p.natDegree (fun t : ℝ ↦ ‖p.eval (Complex.exp (Complex.I * t))‖ ^ 2) := by
  set d : ℕ := p.natDegree
  let c : ℕ → ℝ := fun j ↦ (p.coeff j).re
  have hc_eq : ∀ j : ℕ, p.coeff j = (c j : ℂ) := fun j ↦ Complex.ext rfl (by simp [hp j])
  have hexpand : (fun t : ℝ ↦ ‖p.eval (Complex.exp (Complex.I * t))‖ ^ 2) =
      fun t : ℝ ↦ ∑ j ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1),
        (c j * c k) * Real.cos (((j : ℝ) - (k : ℝ)) * t) := by
    ext t
    set z : ℂ := Complex.exp (Complex.I * t)
    have hpeval : p.eval z = ∑ j ∈ Finset.range (d + 1), (c j : ℂ) * z ^ j := by
      rw [Polynomial.eval_eq_sum_range]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hc_eq j]
    have hsq : ‖p.eval z‖ ^ 2 = ((p.eval z) * starRingEnd ℂ (p.eval z)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hsq, hpeval, map_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [exp_I_mul_pow_eq_cos_add_sin j t, exp_I_mul_pow_eq_cos_add_sin k t]
    have hre : (((c j : ℂ) * ((Real.cos (j * t) : ℂ) + (Real.sin (j * t) : ℂ) * Complex.I)) *
        starRingEnd ℂ ((c k : ℂ) *
          ((Real.cos (k * t) : ℂ) + (Real.sin (k * t) : ℂ) * Complex.I))).re =
        (c j * c k) * (Real.cos (j * t) * Real.cos (k * t) +
          Real.sin (j * t) * Real.sin (k * t)) := by
      simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re,
        Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre, ← Real.cos_sub, show (j : ℝ) * t - (k : ℝ) * t = ((j : ℝ) - (k : ℝ)) * t by ring]
  rw [hexpand]
  refine isRealTrigPoly_finset_sum (Finset.range (d + 1)) fun j hj ↦
    isRealTrigPoly_finset_sum (Finset.range (d + 1)) fun k hk ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases hkj : k ≤ j
  · have hsub : (fun t : ℝ ↦ (c j * c k) * Real.cos (((j : ℝ) - (k : ℝ)) * t)) =
        fun t : ℝ ↦ (c j * c k) * Real.cos (((j - k : ℕ) : ℝ) * t) := by
      ext t; rw [Nat.cast_sub hkj]
    rw [hsub]; exact (isRealTrigPoly_cos_nat_mul (by omega : j - k ≤ d)).const_mul (c j * c k)
  · have hjk : j ≤ k := Nat.le_of_not_ge hkj
    have hsub : (fun t : ℝ ↦ (c j * c k) * Real.cos (((j : ℝ) - (k : ℝ)) * t)) =
        fun t : ℝ ↦ (c j * c k) * Real.cos (((k - j : ℕ) : ℝ) * t) := by
      ext t
      rw [show ((j : ℝ) - (k : ℝ)) * t = -(((k : ℝ) - (j : ℝ)) * t) by ring, Real.cos_neg,
        Nat.cast_sub hjk]
    rw [hsub]; exact (isRealTrigPoly_cos_nat_mul (by omega : k - j ≤ d)).const_mul (c j * c k)

/-- For every $k \in \mathbb{N}$, $t \mapsto \|P_k(e^{it})\|^2$ belongs to
$\mathcal{T}_{2^k - 1}$. -/
theorem isRealTrigPoly_norm_eval_rudinShapiroP_exp_sq (k : ℕ) :
    IsRealTrigPoly (2 ^ k - 1)
      (fun t : ℝ ↦ ‖(Polynomial.rudinShapiroP k).eval (Complex.exp (Complex.I * t))‖ ^ 2) :=
  Polynomial.natDegree_rudinShapiroP k ▸
    isRealTrigPoly_norm_eval_exp_sq (Polynomial.im_coeff_rudinShapiroP k)

/-- For every $k \in \mathbb{N}$, $t \mapsto \|Q_k(e^{it})\|^2$ belongs to
$\mathcal{T}_{2^k - 1}$. -/
theorem isRealTrigPoly_norm_eval_rudinShapiroQ_exp_sq (k : ℕ) :
    IsRealTrigPoly (2 ^ k - 1)
      (fun t : ℝ ↦ ‖(Polynomial.rudinShapiroQ k).eval (Complex.exp (Complex.I * t))‖ ^ 2) :=
  Polynomial.natDegree_rudinShapiroQ k ▸
    isRealTrigPoly_norm_eval_exp_sq (Polynomial.im_coeff_rudinShapiroQ k)

/-! ### Littlewood Class $\mathcal{L}_n$, Unimodular Class $\mathcal{K}_n$, and Upper Bounds -/

/-- A complex polynomial $p \in \mathbb{C}[X]$ belongs to the zero-indexed Littlewood class
$\mathcal{L}_n$ if $\deg p \le n$ and every coefficient $p_j$ ($0 \le j \le n$) lies in
$\{1, -1\}$. -/
def IsLittlewoodClass (n : ℕ) (p : ℂ[X]) : Prop :=
  p.natDegree ≤ n ∧ ∀ j ≤ n, p.coeff j = 1 ∨ p.coeff j = -1

/-- Explicit definition of `IsLittlewoodClass`. -/
theorem isLittlewoodClass_def (n : ℕ) (p : ℂ[X]) :
    IsLittlewoodClass n p ↔ p.natDegree ≤ n ∧ ∀ j ≤ n, p.coeff j = 1 ∨ p.coeff j = -1 := by rfl

/-- Coefficient characterization of `IsLittlewoodClass`. -/
@[simp, grind =] theorem isLittlewoodClass_iff (n : ℕ) (p : ℂ[X]) :
    IsLittlewoodClass n p ↔
      (∀ j ≤ n, p.coeff j = 1 ∨ p.coeff j = -1) ∧ ∀ j > n, p.coeff j = 0 := by
  rw [isLittlewoodClass_def, Polynomial.natDegree_le_iff_coeff_eq_zero, and_comm]

/-- Shifting $p$ by $X$ bridges `IsLittlewoodClass n p` to the $1$-indexed predicate
`Polynomial.IsLittlewoodPoly (n + 1) (X * p)`. -/
theorem isLittlewoodClass_iff_isLittlewoodPoly_X_mul (n : ℕ) (p : ℂ[X]) :
    IsLittlewoodClass n p ↔ Polynomial.IsLittlewoodPoly (n + 1) (Polynomial.X * p) :=
  (Polynomial.isLittlewoodPoly_X_mul_iff n p).symm

/-- Inclusion $\mathcal{L}_n \subset \mathcal{K}_n$: every polynomial in `IsLittlewoodClass n` is
unimodular of degree $n$. -/
theorem IsLittlewoodClass.isUnimodularPoly {n : ℕ} {p : ℂ[X]} (hp : IsLittlewoodClass n p) :
    Polynomial.IsUnimodularPoly n p :=
  Polynomial.isUnimodularPoly_of_isLittlewoodPoly_X_mul
    ((isLittlewoodClass_iff_isLittlewoodPoly_X_mul n p).mp hp)

/-- Every polynomial in $\mathcal{L}_n$ has exact natural degree $n$. -/
theorem IsLittlewoodClass.natDegree_eq {n : ℕ} {p : ℂ[X]} (hp : IsLittlewoodClass n p) :
    p.natDegree = n :=
  hp.isUnimodularPoly.natDegree_eq

/-- Every polynomial in $\mathcal{L}_n$ belongs to $\mathcal{P}_n^c$. -/
theorem IsLittlewoodClass.mem_degreeLE {n : ℕ} {p : ℂ[X]} (hp : IsLittlewoodClass n p) :
    p ∈ Polynomial.degreeLE ℂ n :=
  (mem_degreeLE_iff_natDegree_le n p).mpr hp.1

/-- Every polynomial in $\mathcal{L}_n$ is nonzero. -/
theorem IsLittlewoodClass.ne_zero {n : ℕ} {p : ℂ[X]} (hp : IsLittlewoodClass n p) : p ≠ 0 :=
  hp.isUnimodularPoly.ne_zero

/-- Every unimodular polynomial $p \in \mathcal{K}_n$ satisfies
$M_0(p) \le M_2(p) = \sqrt{n + 1}$ in `Polynomial.mahlerMeasure` / `Polynomial.circleLpNorm`
form. -/
theorem mahlerMeasure_le_circleLpNorm_two_eq_sqrt {n : ℕ} {p : ℂ[X]}
    (hp : Polynomial.IsUnimodularPoly n p) :
    p.mahlerMeasure ≤ p.circleLpNorm 2 ∧ p.circleLpNorm 2 = √((n : ℝ) + 1) :=
  ⟨mahlerMeasure_le_circleLpNorm p zero_lt_two, hp.circleLpNorm_two_eq_sqrt⟩

/-- Every unimodular polynomial $p \in \mathcal{K}_n$ satisfies
$M_0(p) \le M_2(p) = \sqrt{n + 1}$ in `circleMahlerMeasure` / `circleLqMean` form. -/
theorem circleMahlerMeasure_le_circleLqMean_two_eq_sqrt {n : ℕ} {p : ℂ[X]}
    (hp : Polynomial.IsUnimodularPoly n p) :
    circleMahlerMeasure (fun z ↦ p.eval z) ≤ circleLqMean 2 (fun z ↦ p.eval z) ∧
      circleLqMean 2 (fun z ↦ p.eval z) = √((n : ℝ) + 1) := by
  simpa only [circleMahlerMeasure_polynomial_eval, circleLqMean_polynomial_eval] using
    mahlerMeasure_le_circleLpNorm_two_eq_sqrt hp

/-- The $k$-th Rudin–Shapiro polynomial $P_k$ belongs to $\mathcal{L}_{2^k - 1}$. -/
theorem isLittlewoodClass_rudinShapiroP (k : ℕ) :
    IsLittlewoodClass (2 ^ k - 1) (Polynomial.rudinShapiroP k) := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [isLittlewoodClass_iff_isLittlewoodPoly_X_mul, show (2 ^ k - 1) + 1 = 2 ^ k by omega]
  exact Polynomial.isLittlewoodPoly_X_mul_rudinShapiroP k

/-- The $k$-th companion Rudin–Shapiro polynomial $Q_k$ belongs to $\mathcal{L}_{2^k - 1}$. -/
theorem isLittlewoodClass_rudinShapiroQ (k : ℕ) :
    IsLittlewoodClass (2 ^ k - 1) (Polynomial.rudinShapiroQ k) := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [isLittlewoodClass_iff_isLittlewoodPoly_X_mul, show (2 ^ k - 1) + 1 = 2 ^ k by omega]
  exact Polynomial.isLittlewoodPoly_X_mul_rudinShapiroQ k

/-- Positive witness: $1 + X$ belongs to $\mathcal{L}_1$. -/
theorem isLittlewoodClass_one_add_X : IsLittlewoodClass 1 (1 + Polynomial.X : ℂ[X]) := by
  rw [isLittlewoodClass_iff]
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · simp
    · simp [Polynomial.coeff_one, Polynomial.coeff_X]
  · rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
    simp [show j ≠ 0 by omega, show 1 ≠ j by omega]

/-- Negative witness: the zero polynomial never belongs to $\mathcal{L}_n$. -/
theorem not_isLittlewoodClass_zero (n : ℕ) : ¬ IsLittlewoodClass n (0 : ℂ[X]) :=
  fun h ↦ h.ne_zero rfl

/-- Strictness witness for $\mathcal{L}_1 \subsetneq \mathcal{K}_1$: $1 + i X$ is unimodular of
degree $1$ but does not belong to $\mathcal{L}_1$. -/
theorem isUnimodularPoly_not_isLittlewoodClass_one_add_I_mul_X :
    Polynomial.IsUnimodularPoly 1 (1 + Polynomial.C Complex.I * Polynomial.X) ∧
      ¬ IsLittlewoodClass 1 (1 + Polynomial.C Complex.I * Polynomial.X) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [Polynomial.isUnimodularPoly_iff]
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · simp
      · simp [Polynomial.coeff_one]
    · rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      simp [show j ≠ 0 by omega, show 1 ≠ j by omega]
  · have h1 := ((isLittlewoodClass_iff 1 _).mp h).1 1 le_rfl
    rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X] at h1
    simp only [one_ne_zero, ↓reduceIte, mul_one, zero_add] at h1
    rcases h1 with hI | hI <;>
      exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrArg Complex.im hI)

/-- Littlewood upper bound for $P_k$ on the unit circle:
$\|P_k(z)\| \le \sqrt{2} \sqrt{2^k}$ whenever $\|z\| = 1$. -/
theorem norm_eval_rudinShapiroP_le_sqrt_two_mul (k : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(Polynomial.rudinShapiroP k).eval z‖ ≤ √2 * √((2 : ℝ) ^ k) := by
  have hsq : ‖(Polynomial.rudinShapiroP k).eval z‖ ^ 2 ≤ 2 * (2 : ℝ) ^ k := by
    have hid := Polynomial.norm_eval_rudinShapiroP_sq_add_Q_sq hz k
    have hnn : 0 ≤ ‖(Polynomial.rudinShapiroQ k).eval z‖ ^ 2 := sq_nonneg _
    rw [pow_succ' (2 : ℝ) k] at hid; linarith
  calc ‖(Polynomial.rudinShapiroP k).eval z‖
      = √(‖(Polynomial.rudinShapiroP k).eval z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(2 * (2 : ℝ) ^ k) := Real.sqrt_le_sqrt hsq
    _ = √2 * √((2 : ℝ) ^ k) := Real.sqrt_mul zero_le_two _

/-- Littlewood upper bound for $Q_k$ on the unit circle:
$\|Q_k(z)\| \le \sqrt{2} \sqrt{2^k}$ whenever $\|z\| = 1$. -/
theorem norm_eval_rudinShapiroQ_le_sqrt_two_mul (k : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(Polynomial.rudinShapiroQ k).eval z‖ ≤ √2 * √((2 : ℝ) ^ k) := by
  have hsq : ‖(Polynomial.rudinShapiroQ k).eval z‖ ^ 2 ≤ 2 * (2 : ℝ) ^ k := by
    have hid := Polynomial.norm_eval_rudinShapiroP_sq_add_Q_sq hz k
    have hnn : 0 ≤ ‖(Polynomial.rudinShapiroP k).eval z‖ ^ 2 := sq_nonneg _
    rw [pow_succ' (2 : ℝ) k] at hid; linarith
  calc ‖(Polynomial.rudinShapiroQ k).eval z‖
      = √(‖(Polynomial.rudinShapiroQ k).eval z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(2 * (2 : ℝ) ^ k) := Real.sqrt_le_sqrt hsq
    _ = √2 * √((2 : ℝ) ^ k) := Real.sqrt_mul zero_le_two _

/-- Unit-circle supremum bound $M_\infty(P_k) \le \sqrt{2^{k+1}}$. -/
theorem circleSupNorm_rudinShapiroP_le (k : ℕ) :
    (Polynomial.rudinShapiroP k).circleSupNorm ≤ √((2 : ℝ) ^ (k + 1)) := by
  rw [Polynomial.circleSupNorm_def]
  refine csSup_le ⟨‖(Polynomial.rudinShapiroP k).eval 1‖, 1, by simp, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [pow_succ', Real.sqrt_mul zero_le_two]
  exact norm_eval_rudinShapiroP_le_sqrt_two_mul k (by simpa using hz)

/-- Unit-circle supremum bound $M_\infty(Q_k) \le \sqrt{2^{k+1}}$. -/
theorem circleSupNorm_rudinShapiroQ_le (k : ℕ) :
    (Polynomial.rudinShapiroQ k).circleSupNorm ≤ √((2 : ℝ) ^ (k + 1)) := by
  rw [Polynomial.circleSupNorm_def]
  refine csSup_le ⟨‖(Polynomial.rudinShapiroQ k).eval 1‖, 1, by simp, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [pow_succ', Real.sqrt_mul zero_le_two]
  exact norm_eval_rudinShapiroQ_le_sqrt_two_mul k (by simpa using hz)

/-! ### Rudin–Shapiro Unit-Circle Identities and Reversal Sign Discrepancy -/

/-- One-step parallelogram recurrence on the unit circle:
$|P_{k+1}(z)|^2 + |Q_{k+1}(z)|^2 = 2(|P_k(z)|^2 + |Q_k(z)|^2)$ for $|z| = 1$. -/
theorem eq_1_1_step (k : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(Polynomial.rudinShapiroP (k + 1)).eval z‖ ^ 2 +
        ‖(Polynomial.rudinShapiroQ (k + 1)).eval z‖ ^ 2 =
      2 * (‖(Polynomial.rudinShapiroP k).eval z‖ ^ 2 +
        ‖(Polynomial.rudinShapiroQ k).eval z‖ ^ 2) :=
  Polynomial.norm_eval_rudinShapiroP_sq_add_Q_sq_succ hz k

/-- Rudin–Shapiro unit-circle norm identity: $|P_k(z)|^2 + |Q_k(z)|^2 = 2^{k+1}$ for $|z| = 1$. -/
theorem eq_1_1 (k : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(Polynomial.rudinShapiroP k).eval z‖ ^ 2 +
      ‖(Polynomial.rudinShapiroQ k).eval z‖ ^ 2 = (2 : ℝ) ^ (k + 1) :=
  Polynomial.norm_eval_rudinShapiroP_sq_add_Q_sq hz k

/-- Unit-circle antipodal modulus symmetry $|Q_k(-z)| = |P_k(z)|$ for $|z| = 1$. -/
theorem eq_1_2 (k : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(Polynomial.rudinShapiroQ k).eval (-z)‖ = ‖(Polynomial.rudinShapiroP k).eval z‖ :=
  Polynomial.norm_eval_rudinShapiroQ_neg_eq_P k hz

/-- Sharp signed reversal identity on the unit circle:
$Q_k(-z) = (-1)^{k-1} z^{2^k - 1} P_k(z^{-1})$ for every $k \ge 1$ and $|z| = 1$. -/
theorem erratum_reversal_repaired {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : ‖z‖ = 1) :
    (Polynomial.rudinShapiroQ k).eval (-z) =
      (-1 : ℂ) ^ (k - 1) * z ^ (2 ^ k - 1) * (Polynomial.rudinShapiroP k).eval z⁻¹ :=
  Polynomial.eval_rudinShapiroQ_neg_eq_pow_eval_inv hk
    (norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero))

private lemma eval_rudinShapiro_two_mul_one (m : ℕ) :
    (Polynomial.rudinShapiroP (2 * m)).eval 1 = (2 : ℂ) ^ m ∧
      (Polynomial.rudinShapiroQ (2 * m)).eval 1 = (2 : ℂ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    refine ⟨?_, ?_⟩
    · rw [Polynomial.rudinShapiroP_succ, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul,
        Polynomial.rudinShapiroP_succ, Polynomial.rudinShapiroQ_succ, Polynomial.eval_add,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        one_pow, one_mul, ih.1, ih.2, pow_succ]
      ring
    · rw [Polynomial.rudinShapiroQ_succ, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul,
        Polynomial.rudinShapiroP_succ, Polynomial.rudinShapiroQ_succ, Polynomial.eval_add,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        one_pow, one_mul, ih.1, ih.2, pow_succ]
      ring

/-- Exact values at $k = 2, z = 1$ witnessing the reversal sign discrepancy:
$Q_2(-1) = -2$ while $1^{2^2 - 1} P_2(1^{-1}) = 2$. -/
theorem erratum_reversal_counterexample_values :
    (Polynomial.rudinShapiroQ 2).eval (-(1 : ℂ)) = -2 ∧
      (1 : ℂ) ^ (2 ^ 2 - 1) * (Polynomial.rudinShapiroP 2).eval (1 : ℂ)⁻¹ = 2 := by
  have hP2 : (Polynomial.rudinShapiroP 2).eval 1 = 2 := by
    simpa using (eval_rudinShapiro_two_mul_one 1).1
  have hQ2 : (Polynomial.rudinShapiroQ 2).eval (-(1 : ℂ)) = -2 := by
    have hrep := erratum_reversal_repaired (k := 2) (by omega) (z := (1 : ℂ)) norm_one
    simpa [hP2] using hrep
  exact ⟨hQ2, by simp [hP2]⟩

/-- Counterexample at $k = 2, z = 1$ refuting the unsigned reversal relation
$Q_k(-z) = z^{2^k - 1} P_k(z^{-1})$. -/
theorem erratum_reversal_counterexample :
    (Polynomial.rudinShapiroQ 2).eval (-(1 : ℂ)) ≠
      (1 : ℂ) ^ (2 ^ 2 - 1) * (Polynomial.rudinShapiroP 2).eval (1 : ℂ)⁻¹ := by
  obtain ⟨hQ, hP⟩ := erratum_reversal_counterexample_values
  rw [hQ, hP]; norm_num

/-- The unsigned reversal relation $Q_k(-z) = z^{2^k - 1} P_k(z^{-1})$ fails at $z = 1$ for every
positive even index $k = 2m$ ($m \ge 1$). -/
theorem erratum_reversal_fails_all_even_pos {m : ℕ} (hm : 1 ≤ m) :
    (Polynomial.rudinShapiroQ (2 * m)).eval (-(1 : ℂ)) ≠
      (1 : ℂ) ^ (2 ^ (2 * m) - 1) * (Polynomial.rudinShapiroP (2 * m)).eval (1 : ℂ)⁻¹ := by
  have hP : (Polynomial.rudinShapiroP (2 * m)).eval 1 = (2 : ℂ) ^ m :=
    (eval_rudinShapiro_two_mul_one m).1
  have hrep := erratum_reversal_repaired (k := 2 * m) (by omega) (z := (1 : ℂ)) norm_one
  have hsign : (-1 : ℂ) ^ (2 * m - 1) = -1 := by
    rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega]
    exact Odd.neg_one_pow ⟨m - 1, rfl⟩
  rw [hrep, hsign, one_pow, inv_one, hP]
  intro heq
  have h2m_ne : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hzero : (2 : ℂ) * (2 : ℂ) ^ m = 0 := by linear_combination -heq
  exact mul_ne_zero (by norm_num) h2m_ne hzero

end Papers.arxiv_1802_02906

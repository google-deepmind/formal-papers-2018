module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mélodie Lapointe, "Number of Orbits of Discrete Interval Exchanges", arXiv:1810.13000
(DMTCS 21(3), #17, 2019; DOI: 10.23638/DMTCS-21-3-17), https://arxiv.org/abs/1810.13000.
Original paper copyright © 2019 by the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_1810_13000.Defs
public import TauCeti.GroupTheory.Perm.Partition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclic Type of Symmetric Discrete Interval Exchanges for Small Lengths (Section 5)

This module formalizes Section 5 (, lines 708–763) together with the length-2
and length-3 minimality criteria from Section 1 (lines 84–85) of Mélodie Lapointe,
*Number of Orbits of Discrete Interval Exchanges* (`arXiv:1810.13000`; DMTCS **21**(3), 2019,
#17), under standard Lean axioms.

The cyclic type of a symmetric discrete interval exchange $T_\lambda$ (counting all orbits,
including fixed points of length $1$) is represented canonically by
`Equiv.Perm.fullCycleType (dietPerm c) : Multiset ℕ` from `TauCeti.GroupTheory.Perm.Partition`.

## Main declarations

1. **Length-1 compositions**:
   - `dietPerm_single`, `fullCycleType_dietPerm_single`, `orbitCount_dietPerm_single`,
     `isCircular_single_iff`.
2. **Length-2 compositions (folklore Lemma , lines 84 & 713–716)**:
   - `compTwo`: the two-part composition $(a, b)$ of $a + b$.
   - `dietPerm_compTwo_val`: $T_{(a, b)}(x) = (x + b) \bmod (a + b)$ on `Fin (a + b)`.
   - `sameCycle_dietPerm_two_iff_zmod` and `sameCycle_dietPerm_two_iff`: orbit relation of
     $T_{(a, b)}$ via `AddSubgroup.zmultiples (b : ZMod (a + b))` and congruence modulo
     $\gcd(a, b)$.
   - `fullCycleType_dietPerm_two` and `fullCycleType_dietPerm_of_length_two`: cyclic type
     $\bigl(\frac{a + b}{\gcd(a, b)}\bigr)^{\gcd(a, b)}$.
   - `orbitCount_dietPerm_two`, `orbitCount_dietPerm_of_length_two`, `isCircular_compTwo_iff`,
     and `isCircular_of_length_two_iff`: orbit count $\gcd(a, b)$ and coprimality criterion.
3. **Length-3 compositions (Lemma , Theorem , Corollary
   , and Pak–Redlich minimality, lines 85 & 720–759)**:
   - `compThree`: the three-part composition $(a_1, a_2, a_3)$ of $a_1 + a_2 + a_3$.
   - `dvd_transParam_three` and `dvd_transParam_of_length_three`: every translation parameter
     $s_i$ of $(a_1, a_2, a_3)$ is divisible by $d = \gcd(a_1 + a_2, a_2 + a_3)$.
   - `sameCycle_dietPerm_three_iff`, `orbit_dietPerm_three_eq`,
     `image_add_one_orbit_dietPerm_three_eq`, and `sameCycle_dietPerm_of_length_three_iff`:
     complete orbit characterization modulo $d = \gcd(a_1 + a_2, a_2 + a_3)$.
   - `fullCycleType_dietPerm_three`, `fullCycleType_dietPerm_three_of_dvd`, and
     `fullCycleType_dietPerm_of_length_three`: cyclic type $(q + 1)^r q^{d - r}$ where
     $n = q d + r$ ($0 \le r < d$), simplifying to $q^d$ when $r = 0$.
   - `orbitCount_dietPerm_three` and `orbitCount_dietPerm_of_length_three`:
     $\gamma(T_{(a_1, a_2, a_3)}) = \gcd(a_1 + a_2, a_2 + a_3)$.
   - `isCircular_three_iff_gcd_eq_one` and `isCircular_of_length_three_iff`: Pak–Redlich criterion
     `IsCircular c ↔ Nat.gcd (a₁ + a₂) (a₂ + a₃) = 1`.
4. **Worked examples (lines 711 & 740)**:
   - `fullCycleType_dietPerm_comp3542`: cyclic type $8^1 3^2$ (`{8, 3, 3}`) for $(3, 5, 4, 2)$.
   - `comp914`, `dietPerm_comp914_eq_formPerm`, `orbit_dietPerm_comp914_eight`,
     `fullCycleType_dietPerm_comp914`, `orbitCount_dietPerm_comp914`: cycle decomposition,
     explicit orbit $\{4, 9, 14\}$ (0-indexed $\{3, 8, 13\}$), cyclic type $3^4 2^1$
     (`{3, 3, 3, 3, 2}`), and orbit count $5$ for $(9, 1, 4)$.

## Source correspondence

- `number_orbits_diet.tex`:
  - Section 1, line 84: `isCircular_compTwo_iff`, `isCircular_of_length_two_iff`.
  - Section 1, line 85 (Pak–Redlich): `isCircular_three_iff_gcd_eq_one`,
    `isCircular_of_length_three_iff`.
  - Section 5, line 711: `fullCycleType_dietPerm_comp3542`.
  - Section 5, Lemma  (lines 713–716): `fullCycleType_dietPerm_two`,
    `fullCycleType_dietPerm_of_length_two`, `orbitCount_dietPerm_two`,
    `orbitCount_dietPerm_of_length_two`.
  - Section 5, Lemma  (lines 720–729): `dvd_transParam_three`,
    `dvd_transParam_of_length_three`.
  - Section 5, Theorem  (lines 734–748): `sameCycle_dietPerm_three_iff`,
    `orbit_dietPerm_three_eq`, `image_add_one_orbit_dietPerm_three_eq`,
    `sameCycle_dietPerm_of_length_three_iff`.
  - Section 5, line 740: `comp914`, `dietPerm_comp914_eq_formPerm`,
    `orbit_dietPerm_comp914_eight`, `fullCycleType_dietPerm_comp914`,
    `orbitCount_dietPerm_comp914`.
  - Section 5, Corollary  (lines 750–759):
    `fullCycleType_dietPerm_three`, `fullCycleType_dietPerm_three_of_dvd`,
    `fullCycleType_dietPerm_of_length_three`, `orbitCount_dietPerm_three`,
    `orbitCount_dietPerm_of_length_three`.

## Formalization Notes (`arXiv:1810.13000`)

1. **Theorem  (line 736) and Corollary  proof
   (line 758)**: the set-builder formula writes $k \in \mathbb{N}$ where $k \in \mathbb{Z}$ is
   intended (as used immediately in line 740: $\{9 + 5k \mid -8/5 \le k \le 5/5\} = \{4, 9, 14\}$
   with $k \in \{-1, 0, 1\}$). In addition, lines 742–748 explicitly prove only the forward
   inclusion $\mathrm{orbit}(x) \subseteq \{x + k d\}$; we prove both inclusions completely.
2. **Proof of Lemma  (line 728)**: writes $s_2 = |\lambda_3 - \lambda_1|$,
   whereas by Definition  $s_2 = \lambda_3 - \lambda_1 =
   (\lambda_2 + \lambda_3) - (\lambda_1 + \lambda_2)$ (signed); divisibility by
   $\gcd(\lambda_1 + \lambda_2, \lambda_2 + \lambda_3)$ holds identically.
3. **Worked example $T_{(9, 1, 4)}$ (line 740)**: writes the third cycle as $(3, 8, 14)$,
   repeating $14$ and omitting $13$; the actual third cycle is $(3, 8, 13)$
   (`dietPerm_comp914_eq_formPerm`).
4. **Proof of Corollary  (line 759)**: swaps the inequalities
   $x \bmod d < r$ and $x \bmod d \ge r$ in prose when counting residue class sizes, whereas the
   statement of Corollary  ($(q + 1)^r q^{d - r}$, line 753) is exact.
-/

@[expose] public section

namespace Papers.arxiv_1810_13000

open Equiv Equiv.Perm

/-! ### General Modular Orbit and Fiber-Counting Lemmas -/

section ModularOrbitHelpers

private lemma nat_mod_eq_of_int_dvd_sub {a b d : ℕ} (h : (d : ℤ) ∣ ((a : ℤ) - (b : ℤ))) :
    a % d = b % d := by
  rcases h with ⟨k, hk⟩
  by_cases hd : d = 0
  · subst hd
    have hab : a = b := by omega
    rw [hab]
  · have : NeZero d := ⟨hd⟩
    have hab : (a : ℤ) = (b : ℤ) + k * (d : ℤ) := by linarith
    have hz : (a : ZMod d) = (b : ZMod d) := by
      have hc := congrArg (Int.cast : ℤ → ZMod d) hab
      simpa [ZMod.natCast_self] using hc
    simpa only [ZMod.val_natCast] using congrArg ZMod.val hz

private lemma sameCycle_emb_add_mul_mod {n m : ℕ} (σ : Perm (Fin n)) (hm_pos : 0 < m)
    (hm_le : m ≤ n) (t : ℕ)
    (hstep : ∀ u : Fin m,
      σ.SameCycle ⟨u.1, lt_of_lt_of_le u.isLt hm_le⟩
        ⟨(u.1 + t) % m, lt_of_lt_of_le (Nat.mod_lt _ hm_pos) hm_le⟩)
    (k : ℕ) (u : Fin m) :
    σ.SameCycle ⟨u.1, lt_of_lt_of_le u.isLt hm_le⟩
      ⟨(u.1 + k * t) % m, lt_of_lt_of_le (Nat.mod_lt _ hm_pos) hm_le⟩ := by
  induction k with
  | zero =>
    have hu : (u.1 + 0 * t) % m = u.1 := by
      rw [Nat.zero_mul, add_zero]
      exact Nat.mod_eq_of_lt u.isLt
    rw [show (⟨(u.1 + 0 * t) % m, lt_of_lt_of_le (Nat.mod_lt _ hm_pos) hm_le⟩ : Fin n) =
        ⟨u.1, lt_of_lt_of_le u.isLt hm_le⟩ from Fin.ext hu]
  | succ k ih =>
    let u' : Fin m := ⟨(u.1 + k * t) % m, Nat.mod_lt _ hm_pos⟩
    have hnext := hstep u'
    have hmod : (u'.1 + t) % m = (u.1 + (k + 1) * t) % m := by
      dsimp [u']
      rw [Nat.mod_add_mod]
      congr 1
      ring
    rw [show (⟨(u'.1 + t) % m, lt_of_lt_of_le (Nat.mod_lt _ hm_pos) hm_le⟩ : Fin n) =
        ⟨(u.1 + (k + 1) * t) % m, lt_of_lt_of_le (Nat.mod_lt _ hm_pos) hm_le⟩ from
      Fin.ext hmod] at hnext
    exact ih.trans hnext

private lemma sameCycle_emb_add_gcd_mod {n m : ℕ} (σ : Perm (Fin n)) (hm_pos : 0 < m)
    (hm_le : m ≤ n) (s : ℕ)
    (hstep : ∀ u : Fin m,
      σ.SameCycle ⟨u.1, lt_of_lt_of_le u.isLt hm_le⟩
        ⟨(u.1 + s) % m, lt_of_lt_of_le (Nat.mod_lt _ hm_pos) hm_le⟩)
    (u : Fin m) :
    σ.SameCycle ⟨u.1, lt_of_lt_of_le u.isLt hm_le⟩
      ⟨(u.1 + Nat.gcd m s) % m, lt_of_lt_of_le (Nat.mod_lt _ hm_pos) hm_le⟩ := by
  have : NeZero m := ⟨by omega⟩
  let b : ℤ := Nat.gcdB m s
  let k : ℕ := (b : ZMod m).val
  have hk : (k : ZMod m) = (b : ZMod m) := ZMod.natCast_zmod_val (b : ZMod m)
  have hzmod : ((u.1 + k * s : ℕ) : ZMod m) = ((u.1 + Nat.gcd m s : ℕ) : ZMod m) := by
    have hbez : ((Nat.gcd m s : ℕ) : ZMod m) = (((Nat.gcd m s : ℕ) : ℤ) : ZMod m) := by simp
    push_cast
    rw [hbez, Nat.gcd_eq_gcd_ab m s]
    push_cast
    rw [ZMod.natCast_self, zero_mul, zero_add, ← hk]
    ring
  have hmod : (u.1 + k * s) % m = (u.1 + Nat.gcd m s) % m := by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val hzmod
  have hfin :
      (⟨(u.1 + k * s) % m, lt_of_lt_of_le (Nat.mod_lt _ hm_pos) hm_le⟩ : Fin n) =
        ⟨(u.1 + Nat.gcd m s) % m, lt_of_lt_of_le (Nat.mod_lt _ hm_pos) hm_le⟩ :=
    Fin.ext hmod
  simpa [hfin] using sameCycle_emb_add_mul_mod σ hm_pos hm_le s hstep k u

private lemma sameCycle_emb_of_mod_gcd_eq {n m : ℕ} (σ : Perm (Fin n)) (hm_pos : 0 < m)
    (hm_le : m ≤ n) (s : ℕ)
    (hstep : ∀ u : Fin m,
      σ.SameCycle ⟨u.1, lt_of_lt_of_le u.isLt hm_le⟩
        ⟨(u.1 + s) % m, lt_of_lt_of_le (Nat.mod_lt _ hm_pos) hm_le⟩)
    {u v : Fin m} (huv : u.1 % Nat.gcd m s = v.1 % Nat.gcd m s) :
    σ.SameCycle ⟨u.1, lt_of_lt_of_le u.isLt hm_le⟩ ⟨v.1, lt_of_lt_of_le v.isLt hm_le⟩ := by
  let d := Nat.gcd m s
  have hstep_d := sameCycle_emb_add_gcd_mod σ hm_pos hm_le s hstep
  let r : Fin m := ⟨u.1 % d, lt_of_le_of_lt (Nat.mod_le u.1 d) u.isLt⟩
  have hu_eq : (r.1 + (u.1 / d) * d) % m = u.1 := by
    have h1 : r.1 + (u.1 / d) * d = u.1 := by
      dsimp [r]
      have hdiv := Nat.div_add_mod u.1 d
      linarith [mul_comm d (u.1 / d)]
    rw [h1]
    exact Nat.mod_eq_of_lt u.isLt
  have hv_eq : (r.1 + (v.1 / d) * d) % m = v.1 := by
    have h1 : r.1 + (v.1 / d) * d = v.1 := by
      dsimp [r, d]
      rw [huv]
      have hdiv := Nat.div_add_mod v.1 d
      linarith [mul_comm d (v.1 / d)]
    rw [h1]
    exact Nat.mod_eq_of_lt v.isLt
  have hru := sameCycle_emb_add_mul_mod σ hm_pos hm_le d hstep_d (u.1 / d) r
  have hrv := sameCycle_emb_add_mul_mod σ hm_pos hm_le d hstep_d (v.1 / d) r
  have hfin_u :
      (⟨(r.1 + (u.1 / d) * d) % m, lt_of_lt_of_le (Nat.mod_lt _ hm_pos) hm_le⟩ : Fin n) =
        ⟨u.1, lt_of_lt_of_le u.isLt hm_le⟩ := Fin.ext hu_eq
  have hfin_v :
      (⟨(r.1 + (v.1 / d) * d) % m, lt_of_lt_of_le (Nat.mod_lt _ hm_pos) hm_le⟩ : Fin n) =
        ⟨v.1, lt_of_lt_of_le v.isLt hm_le⟩ := Fin.ext hv_eq
  rw [hfin_u] at hru
  rw [hfin_v] at hrv
  exact hru.symm.trans hrv

private lemma sameCycle_imp_mod_eq_of_step_mod {n d : ℕ} (σ : Perm (Fin n))
    (hmod : ∀ z : Fin n, (σ z).1 % d = z.1 % d) {x y : Fin n} (hxy : σ.SameCycle x y) :
    x.1 % d = y.1 % d := by
  have hzpow : ∀ (k : ℤ) (z : Fin n), ((σ ^ k) z).1 % d = z.1 % d := by
    intro k
    induction k using Int.induction_on with
    | zero => intro z; simp
    | succ k ih => intro z; rw [zpow_add_one, Perm.mul_apply, ih, hmod]
    | pred k ih =>
      intro z
      rw [zpow_sub_one, Perm.mul_apply, ih]
      simpa using (hmod (σ⁻¹ z)).symm
  rcases hxy with ⟨k, rfl⟩
  exact (hzpow k x).symm

private lemma card_filter_mod_eq {n d c : ℕ} (hc : c < d) :
    (Finset.univ.filter (fun x : Fin n ↦ x.1 % d = c)).card =
      if c < n % d then n / d + 1 else n / d := by
  have hd_pos : 0 < d := Nat.zero_lt_of_lt hc
  let q := n / d
  let r := n % d
  have hdiv_n : d * q + r = n := Nat.div_add_mod n d
  have hr_lt : r < d := Nat.mod_lt n hd_pos
  let m := if c < r then q + 1 else q
  have hm_bound : ∀ k < m, d * k + c < n := by
    intro k hk
    dsimp [m] at hk
    split_ifs at hk with hcr
    · have hmul : d * k ≤ d * q := Nat.mul_le_mul_left d (Nat.lt_succ_iff.mp hk)
      omega
    · have hmul : d * (k + 1) ≤ d * q := Nat.mul_le_mul_left d hk
      have hexp : d * (k + 1) = d * k + d := by ring
      omega
  have hm_conv : ∀ k, d * k + c < n → k < m := by
    intro k hlt
    dsimp [m]
    split_ifs with hcr
    · by_contra hge
      have hmul : d * (q + 1) ≤ d * k := Nat.mul_le_mul_left d (by omega)
      have hexp : d * (q + 1) = d * q + d := by ring
      omega
    · by_contra hge
      have hmul : d * q ≤ d * k := Nat.mul_le_mul_left d (by omega)
      omega
  symm
  change m = _
  rw [← Finset.card_range m]
  refine Finset.card_bij (fun k hk ↦ (⟨d * k + c, hm_bound k (Finset.mem_range.mp hk)⟩ : Fin n))
    (fun k _ ↦ ?_) (fun k₁ _ k₂ _ heq ↦ ?_) (fun x hx ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  · have hval : d * k₁ + c = d * k₂ + c := congrArg Fin.val heq
    exact Nat.eq_of_mul_eq_mul_left hd_pos (by omega)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hx_div : d * (x.1 / d) + c = x.1 := hx ▸ Nat.div_add_mod x.1 d
    exact ⟨x.1 / d, Finset.mem_range.mpr (hm_conv (x.1 / d) (hx_div.symm ▸ x.isLt)),
      Fin.ext hx_div⟩

private lemma map_range_add_ite (r k q : ℕ) :
    ((Finset.range (r + k)).val.map fun c ↦ if c < r then q + 1 else q) =
      Multiset.replicate r (q + 1) + Multiset.replicate k q := by
  rw [Finset.range_val]
  induction k with
  | zero =>
    rw [add_zero, Multiset.replicate_zero, add_zero, Multiset.eq_replicate]
    refine ⟨by simp, fun x hx ↦ ?_⟩
    rcases Multiset.mem_map.mp hx with ⟨c, hc, rfl⟩
    exact ite_eq_left_iff.mpr fun h ↦ absurd (Multiset.mem_range.mp hc) h
  | succ k ih =>
    rw [← add_assoc, Multiset.range_succ, Multiset.map_cons, ih]
    have hnot : ¬ r + k < r := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, Multiset.replicate_succ]
    simp [add_comm]

private lemma fullCycleType_of_sameCycle_iff_mod_eq {n d : ℕ} (σ : Perm (Fin n)) (hd_pos : 0 < d)
    (hd_le : d ≤ n) (h : ∀ x y : Fin n, σ.SameCycle x y ↔ x.1 % d = y.1 % d) :
    σ.fullCycleType =
      Multiset.replicate (n % d) (n / d + 1) + Multiset.replicate (d - n % d) (n / d) := by
  rw [Equiv.Perm.fullCycleType_eq_map_card_filter σ (fun x : Fin n ↦ x.1 % d) h]
  have himg :
      @Finset.image _ _ (Classical.decEq ℕ) (fun x : Fin n ↦ x.1 % d) Finset.univ =
        Finset.range d := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ Nat.mod_lt x.1 hd_pos,
      fun hc ↦ ⟨⟨c, lt_of_lt_of_le hc hd_le⟩, Nat.mod_eq_of_lt hc⟩⟩
  rw [himg]
  have hcongr :
      ((Finset.range d).val.map fun c ↦
          (@Finset.filter (Fin n) (fun x : Fin n ↦ x.1 % d = c)
            (Classical.decPred _) Finset.univ).card) =
        ((Finset.range d).val.map fun c ↦ if c < n % d then n / d + 1 else n / d) := by
    refine Multiset.map_congr rfl fun c hc ↦ ?_
    have hfilt :
        @Finset.filter (Fin n) (fun x : Fin n ↦ x.1 % d = c) (Classical.decPred _) Finset.univ =
          Finset.univ.filter (fun x : Fin n ↦ x.1 % d = c) := by
      ext x
      simp
    rw [hfilt]
    exact card_filter_mod_eq (Finset.mem_range.mp hc)
  rw [hcongr]
  have hr_le : n % d ≤ d := le_of_lt (Nat.mod_lt n hd_pos)
  have hrng : Finset.range d = Finset.range (n % d + (d - n % d)) :=
    congrArg Finset.range (Nat.add_sub_of_le hr_le).symm
  rw [hrng]
  exact map_range_add_ite (n % d) (d - n % d) (n / d)

private lemma orbitCount_of_sameCycle_iff_mod_eq {n d : ℕ} (σ : Perm (Fin n)) (hd_pos : 0 < d)
    (hd_le : d ≤ n) (h : ∀ x y : Fin n, σ.SameCycle x y ↔ x.1 % d = y.1 % d) :
    TauCeti.orbitCount σ = d := by
  rw [Equiv.Perm.orbitCount_eq_card_parts_partition, ← Equiv.Perm.fullCycleType_def,
    fullCycleType_of_sameCycle_iff_mod_eq σ hd_pos hd_le h, Multiset.card_add,
    Multiset.card_replicate, Multiset.card_replicate]
  exact Nat.add_sub_of_le (le_of_lt (Nat.mod_lt n hd_pos))

end ModularOrbitHelpers

/-! ### Length-1 Compositions ($r = 1$) -/

section LengthOne

/-- For the single-block composition `(n)` of `n > 0`, the discrete interval exchange is the
identity permutation on `Fin n`. -/
@[simp]
theorem dietPerm_single (n : ℕ) (hn : 0 < n) :
    dietPerm (Composition.single n hn) = 1 := by
  ext x
  have hz := dietPerm_apply_coe (Composition.single n hn) x
  have hidx : (Composition.single n hn).index x = ⟨0, by simp⟩ := by
    apply Fin.ext
    have hlt := ((Composition.single n hn).index x).isLt
    simp only [Composition.single_length] at hlt
    exact Nat.lt_one_iff.mp hlt
  have htp : transParam (Composition.single n hn) ⟨0, by simp⟩ = 0 := by
    rw [transParam_eq_sub_sizeUpTo]
    simp [Composition.single, Composition.sizeUpTo]
  rw [hidx, htp, add_zero] at hz
  exact Nat.cast_injective hz

/-- The cyclic type of the single-block discrete interval exchange $T_{(n)}$ is $1^n$. -/
theorem fullCycleType_dietPerm_single (n : ℕ) (hn : 0 < n) :
    (dietPerm (Composition.single n hn)).fullCycleType = Multiset.replicate n 1 := by
  rw [dietPerm_single, Equiv.Perm.fullCycleType_one, Fintype.card_fin]

/-- The single-block discrete interval exchange $T_{(n)}$ has $n$ orbits (all fixed points). -/
theorem orbitCount_dietPerm_single (n : ℕ) (hn : 0 < n) :
    TauCeti.orbitCount (dietPerm (Composition.single n hn)) = n := by
  rw [dietPerm_single, TauCeti.orbitCount_one, Nat.card_fin]

/-- A single-block composition `(n)` is circular if and only if `n = 1`. -/
@[simp]
theorem isCircular_single_iff (n : ℕ) (hn : 0 < n) :
    IsCircular (Composition.single n hn) ↔ n = 1 := by
  rw [isCircular_iff, orbitCount_dietPerm_single]

end LengthOne

/-! ### Length-2 Compositions ($r = 2$, Folklore Lemma) -/

section LengthTwo

/-- The two-part composition $(a, b)$ of $a + b$ for positive integers $a, b > 0$. -/
def compTwo (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Composition (a + b) where
  blocks := [a, b]
  blocks_pos {x} hx := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  blocks_sum := by simp

@[simp]
lemma compTwo_blocks (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (compTwo a b ha hb).blocks = [a, b] := rfl

@[simp]
lemma compTwo_length (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (compTwo a b ha hb).length = 2 := rfl

lemma compTwo_blocksFun_zero (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (compTwo a b ha hb).blocksFun ⟨0, by simp⟩ = a := rfl

lemma compTwo_blocksFun_one (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (compTwo a b ha hb).blocksFun ⟨1, by simp⟩ = b := rfl

private lemma compTwo_sizeUpTo (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (compTwo a b ha hb).sizeUpTo 0 = 0 ∧
      (compTwo a b ha hb).sizeUpTo 1 = a ∧
      (compTwo a b ha hb).sizeUpTo 2 = a + b := by
  simp [Composition.sizeUpTo]

lemma transParam_compTwo_zero (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    transParam (compTwo a b ha hb) ⟨0, by simp⟩ = (b : ℤ) := by
  obtain ⟨h0, h1, _⟩ := compTwo_sizeUpTo a b ha hb
  rw [transParam_eq_sub_sizeUpTo]
  dsimp; rw [h0, h1]; push_cast; ring

lemma transParam_compTwo_one (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    transParam (compTwo a b ha hb) ⟨1, by simp⟩ = -(a : ℤ) := by
  obtain ⟨_, h1, h2⟩ := compTwo_sizeUpTo a b ha hb
  rw [transParam_eq_sub_sizeUpTo]
  dsimp; rw [h1, h2]; push_cast; ring

/-- On `Fin (a + b)`, the two-interval exchange $T_{(a, b)}$ is modular rotation by $+b$ modulo
$a + b$. -/
theorem dietPerm_compTwo_val {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (x : Fin (a + b)) :
    (dietPerm (compTwo a b ha hb) x).1 = (x.1 + b) % (a + b) := by
  let c := compTwo a b ha hb
  obtain ⟨h0, h1, h2⟩ := compTwo_sizeUpTo a b ha hb
  have hz := dietPerm_apply_coe c x
  by_cases hxa : x.1 < a
  · have hidx : c.index x = ⟨0, by simp [c]⟩ := by
      rw [← mem_dietBlock_iff, mem_dietBlock_iff_le_lt]
      dsimp
      rw [h0, h1]
      exact ⟨Nat.zero_le _, hxa⟩
    rw [hidx, transParam_compTwo_zero] at hz
    have hval : (dietPerm c x).1 = x.1 + b := by omega
    rw [hval, Nat.mod_eq_of_lt (by omega)]
  · have hidx : c.index x = ⟨1, by simp [c]⟩ := by
      rw [← mem_dietBlock_iff, mem_dietBlock_iff_le_lt]
      dsimp
      rw [h1, h2]
      exact ⟨by omega, x.isLt⟩
    rw [hidx, transParam_compTwo_one] at hz
    have hval : (dietPerm c x).1 = x.1 - a := by omega
    have hsum : x.1 + b = (x.1 - a) + (a + b) := by omega
    rw [hval, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma dietPerm_compTwo_zpow_zmod {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (k : ℤ)
    (x : Fin (a + b)) :
    ((((dietPerm (compTwo a b ha hb)) ^ k) x).1 : ZMod (a + b)) =
      (x.1 : ZMod (a + b)) + k • (b : ZMod (a + b)) := by
  let σ := dietPerm (compTwo a b ha hb)
  have hstep : ∀ z : Fin (a + b), ((σ z).1 : ZMod (a + b)) = (z.1 : ZMod (a + b)) + b := by
    intro z
    rw [dietPerm_compTwo_val ha hb z]
    simp
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Perm.mul_apply, ih (σ x), hstep x, add_smul, one_smul]
    ring
  | pred k ih =>
    rw [zpow_sub_one, Perm.mul_apply, ih (σ⁻¹ x), sub_smul, one_smul]
    have hinv := hstep (σ⁻¹ x)
    have hsx : σ (σ⁻¹ x) = x := by
      change (σ * σ⁻¹) x = x
      simp
    rw [hsx] at hinv
    linear_combination -hinv

/-- Two elements of `Fin (a + b)` lie in the same orbit of $T_{(a, b)}$ if and only if their
difference in `ZMod (a + b)` belongs to the subgroup generated by `b`. -/
theorem sameCycle_dietPerm_two_iff_zmod {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (x y : Fin (a + b)) :
    (dietPerm (compTwo a b ha hb)).SameCycle x y ↔
      (x.1 : ZMod (a + b)) - (y.1 : ZMod (a + b)) ∈
        AddSubgroup.zmultiples (b : ZMod (a + b)) := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨-k, ?_⟩
    rw [dietPerm_compTwo_zpow_zmod ha hb k x, neg_smul]
    ring
  · intro hmem
    rw [AddSubgroup.mem_zmultiples_iff] at hmem
    rcases hmem with ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have hz := dietPerm_compTwo_zpow_zmod ha hb (-k) x
    have heq_zmod :
        ((((dietPerm (compTwo a b ha hb)) ^ (-k)) x).1 : ZMod (a + b)) =
          (y.1 : ZMod (a + b)) := by
      rw [hz, zsmul_eq_mul, Int.cast_neg]
      rw [zsmul_eq_mul] at hk
      linear_combination -hk
    have : NeZero (a + b) := ⟨by omega⟩
    apply Fin.ext
    have hv1 := ZMod.val_natCast_of_lt (((dietPerm (compTwo a b ha hb)) ^ (-k)) x).isLt
    have hv2 := ZMod.val_natCast_of_lt y.isLt
    rw [← hv1, ← hv2, heq_zmod]

/-- Two elements of `Fin (a + b)` lie in the same orbit of $T_{(a, b)}$ if and only if they are
congruent modulo $\gcd(a, b)$. -/
theorem sameCycle_dietPerm_two_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (x y : Fin (a + b)) :
    (dietPerm (compTwo a b ha hb)).SameCycle x y ↔ x.1 % Nat.gcd a b = y.1 % Nat.gcd a b := by
  let c := compTwo a b ha hb
  have hgcd : Nat.gcd (a + b) b = Nat.gcd a b := by
    rw [Nat.gcd_comm, Nat.gcd_add_self_right, Nat.gcd_comm]
  constructor
  · refine sameCycle_imp_mod_eq_of_step_mod (dietPerm c) fun z ↦ ?_
    rw [dietPerm_compTwo_val ha hb z]
    have hd_ab : Nat.gcd a b ∣ a + b := dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
    have hd_b : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
    rw [Nat.mod_mod_of_dvd _ hd_ab, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hd_b, add_zero,
      Nat.mod_mod]
  · intro hxy
    have hstep :
        ∀ u : Fin (a + b),
          (dietPerm c).SameCycle u ⟨(u.1 + b) % (a + b), Nat.mod_lt _ (by omega)⟩ :=
      fun u ↦ ⟨1, Fin.ext (by simpa using dietPerm_compTwo_val ha hb u)⟩
    rw [← hgcd] at hxy
    exact sameCycle_emb_of_mod_gcd_eq (dietPerm c) (by omega) le_rfl b hstep hxy

/-- The cyclic type of the symmetric two-interval exchange $T_{(a, b)}$ is
$\bigl(\frac{a + b}{\gcd(a, b)}\bigr)^{\gcd(a, b)}$. -/
theorem fullCycleType_dietPerm_two (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (dietPerm (compTwo a b ha hb)).fullCycleType =
      Multiset.replicate (Nat.gcd a b) ((a + b) / Nat.gcd a b) := by
  let d := Nat.gcd a b
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b ha
  have hd_le : d ≤ a + b :=
    le_trans (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) (Nat.le_add_right a b)
  have hd_dvd : d ∣ a + b := dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  have hmod0 : (a + b) % d = 0 := Nat.dvd_iff_mod_eq_zero.mp hd_dvd
  rw [fullCycleType_of_sameCycle_iff_mod_eq (dietPerm (compTwo a b ha hb)) hd_pos hd_le
    (sameCycle_dietPerm_two_iff ha hb), hmod0, Nat.sub_zero, Multiset.replicate_zero, zero_add]

/-- The number of orbits of the symmetric two-interval exchange $T_{(a, b)}$ is $\gcd(a, b)$. -/
theorem orbitCount_dietPerm_two (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    TauCeti.orbitCount (dietPerm (compTwo a b ha hb)) = Nat.gcd a b := by
  have hd_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hd_le : Nat.gcd a b ≤ a + b :=
    le_trans (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) (Nat.le_add_right a b)
  exact orbitCount_of_sameCycle_iff_mod_eq (dietPerm (compTwo a b ha hb)) hd_pos hd_le
    (sameCycle_dietPerm_two_iff ha hb)

/-- A two-part composition $(a, b)$ is circular (minimal) if and only if $a$ and $b$ are
coprime. -/
theorem isCircular_compTwo_iff (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    IsCircular (compTwo a b ha hb) ↔ Nat.Coprime a b := by
  rw [isCircular_iff, orbitCount_dietPerm_two, Nat.coprime_iff_gcd_eq_one]

private lemma eq_compTwo_of_length_two {n : ℕ} (c : Composition n) (hc : c.length = 2) :
    ∃ (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (_ : n = a + b), HEq c (compTwo a b ha hb) := by
  obtain ⟨l, h⟩ : ∃ l, c.blocks = l := ⟨c.blocks, rfl⟩
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · exfalso; have hl : c.blocks.length = 2 := hc; simp [h] at hl
  · exfalso; have hl : c.blocks.length = 2 := hc; simp [h] at hl
  · have hl : l = [] := by
      have hlen : c.blocks.length = 2 := hc
      rw [h, List.length_cons, List.length_cons] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    subst hl
    have ha : 0 < a := c.blocks_pos (by simp [h])
    have hb : 0 < b := c.blocks_pos (by simp [h])
    have hn : n = a + b := by
      have hs := c.blocks_sum; rw [h] at hs
      simp only [List.sum_cons, List.sum_nil, add_zero] at hs; omega
    subst hn
    exact ⟨a, b, ha, hb, rfl, heq_of_eq (Composition.ext h)⟩

/-- Cyclic type formula for any composition `c : Composition n` of length `2`. -/
theorem fullCycleType_dietPerm_of_length_two {n : ℕ} (c : Composition n) (hc : c.length = 2) :
    (dietPerm c).fullCycleType =
      Multiset.replicate
        (Nat.gcd (c.blocksFun ⟨0, by omega⟩) (c.blocksFun ⟨1, by omega⟩))
        (n / Nat.gcd (c.blocksFun ⟨0, by omega⟩) (c.blocksFun ⟨1, by omega⟩)) := by
  obtain ⟨a, b, ha, hb, rfl, hc_heq⟩ := eq_compTwo_of_length_two c hc
  cases hc_heq
  exact fullCycleType_dietPerm_two a b ha hb

/-- Orbit count formula for any composition `c : Composition n` of length `2`. -/
theorem orbitCount_dietPerm_of_length_two {n : ℕ} (c : Composition n) (hc : c.length = 2) :
    TauCeti.orbitCount (dietPerm c) =
      Nat.gcd (c.blocksFun ⟨0, by omega⟩) (c.blocksFun ⟨1, by omega⟩) := by
  obtain ⟨a, b, ha, hb, rfl, hc_heq⟩ := eq_compTwo_of_length_two c hc
  cases hc_heq
  exact orbitCount_dietPerm_two a b ha hb

/-- Minimality criterion for any composition `c : Composition n` of length `2`: `c` is circular if
and only if its two parts are coprime. -/
theorem isCircular_of_length_two_iff {n : ℕ} (c : Composition n) (hc : c.length = 2) :
    IsCircular c ↔ Nat.Coprime (c.blocksFun ⟨0, by omega⟩) (c.blocksFun ⟨1, by omega⟩) := by
  rw [isCircular_iff, orbitCount_dietPerm_of_length_two c hc, Nat.coprime_iff_gcd_eq_one]

end LengthTwo

/-! ### Length-3 Compositions ($r = 3$: Orbits, Cyclic Type, and Pak–Redlich Criterion) -/

section LengthThree

/-- The three-part composition $(a_1, a_2, a_3)$ of $a_1 + a_2 + a_3$ for $a_1, a_2, a_3 > 0$. -/
def compThree (a₁ a₂ a₃ : ℕ) (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    Composition (a₁ + a₂ + a₃) where
  blocks := [a₁, a₂, a₃]
  blocks_pos {x} hx := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  blocks_sum := by simp [add_assoc]

@[simp]
lemma compThree_blocks (a₁ a₂ a₃ : ℕ) (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    (compThree a₁ a₂ a₃ h₁ h₂ h₃).blocks = [a₁, a₂, a₃] := rfl

@[simp]
lemma compThree_length (a₁ a₂ a₃ : ℕ) (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    (compThree a₁ a₂ a₃ h₁ h₂ h₃).length = 3 := rfl

lemma compThree_blocksFun_zero (a₁ a₂ a₃ : ℕ) (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    (compThree a₁ a₂ a₃ h₁ h₂ h₃).blocksFun ⟨0, by simp⟩ = a₁ := rfl

lemma compThree_blocksFun_one (a₁ a₂ a₃ : ℕ) (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    (compThree a₁ a₂ a₃ h₁ h₂ h₃).blocksFun ⟨1, by simp⟩ = a₂ := rfl

lemma compThree_blocksFun_two (a₁ a₂ a₃ : ℕ) (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    (compThree a₁ a₂ a₃ h₁ h₂ h₃).blocksFun ⟨2, by simp⟩ = a₃ := rfl

private lemma compThree_sizeUpTo (a₁ a₂ a₃ : ℕ) (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    (compThree a₁ a₂ a₃ h₁ h₂ h₃).sizeUpTo 0 = 0 ∧
      (compThree a₁ a₂ a₃ h₁ h₂ h₃).sizeUpTo 1 = a₁ ∧
      (compThree a₁ a₂ a₃ h₁ h₂ h₃).sizeUpTo 2 = a₁ + a₂ ∧
      (compThree a₁ a₂ a₃ h₁ h₂ h₃).sizeUpTo 3 = a₁ + a₂ + a₃ := by
  simp [Composition.sizeUpTo, add_assoc]

lemma transParam_compThree_zero (a₁ a₂ a₃ : ℕ) (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    transParam (compThree a₁ a₂ a₃ h₁ h₂ h₃) ⟨0, by simp⟩ = ((a₂ + a₃ : ℕ) : ℤ) := by
  obtain ⟨h0, h1, _, _⟩ := compThree_sizeUpTo a₁ a₂ a₃ h₁ h₂ h₃
  rw [transParam_eq_sub_sizeUpTo]
  dsimp; rw [h0, h1]; push_cast; ring

lemma transParam_compThree_one (a₁ a₂ a₃ : ℕ) (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    transParam (compThree a₁ a₂ a₃ h₁ h₂ h₃) ⟨1, by simp⟩ = (a₃ : ℤ) - (a₁ : ℤ) := by
  obtain ⟨_, h1, h2, _⟩ := compThree_sizeUpTo a₁ a₂ a₃ h₁ h₂ h₃
  rw [transParam_eq_sub_sizeUpTo]
  dsimp; rw [h1, h2]; push_cast; ring

lemma transParam_compThree_two (a₁ a₂ a₃ : ℕ) (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    transParam (compThree a₁ a₂ a₃ h₁ h₂ h₃) ⟨2, by simp⟩ = -((a₁ + a₂ : ℕ) : ℤ) := by
  obtain ⟨_, _, h2, h3⟩ := compThree_sizeUpTo a₁ a₂ a₃ h₁ h₂ h₃
  rw [transParam_eq_sub_sizeUpTo]
  dsimp; rw [h2, h3]; push_cast; ring

/-- Each translation parameter $s_1, s_2, s_3$ of a three-part composition $(a_1, a_2, a_3)$ is an
integer multiple of $\gcd(a_1 + a_2, a_2 + a_3)$. -/
theorem dvd_transParam_three {a₁ a₂ a₃ : ℕ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃)
    (i : Fin (compThree a₁ a₂ a₃ h₁ h₂ h₃).length) :
    (Nat.gcd (a₁ + a₂) (a₂ + a₃) : ℤ) ∣ transParam (compThree a₁ a₂ a₃ h₁ h₂ h₃) i := by
  let d := Nat.gcd (a₁ + a₂) (a₂ + a₃)
  have hd1 : (d : ℤ) ∣ ((a₁ + a₂ : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hd2 : (d : ℤ) ∣ ((a₂ + a₃ : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  rcases i with ⟨i, hi⟩
  have hi3 : i < 3 := hi
  interval_cases i
  · rw [transParam_compThree_zero]
    exact hd2
  · rw [transParam_compThree_one]
    have hdiff : (a₃ : ℤ) - (a₁ : ℤ) = ((a₂ + a₃ : ℕ) : ℤ) - ((a₁ + a₂ : ℕ) : ℤ) := by
      push_cast; ring
    rw [hdiff]
    exact dvd_sub hd2 hd1
  · rw [transParam_compThree_two]
    exact dvd_neg.mpr hd1

private lemma dietPerm_compThree_val {a₁ a₂ a₃ : ℕ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃)
    (z : Fin (a₁ + a₂ + a₃)) :
    (if z.1 < a₁ then (dietPerm (compThree a₁ a₂ a₃ h₁ h₂ h₃) z).1 = z.1 + (a₂ + a₃)
     else if z.1 < a₁ + a₂ then
       (dietPerm (compThree a₁ a₂ a₃ h₁ h₂ h₃) z).1 + (a₁ + a₂) = z.1 + (a₂ + a₃)
     else (dietPerm (compThree a₁ a₂ a₃ h₁ h₂ h₃) z).1 = z.1 - (a₁ + a₂)) := by
  obtain ⟨sz0, sz1, sz2, sz3⟩ := compThree_sizeUpTo a₁ a₂ a₃ h₁ h₂ h₃
  have hz := dietPerm_apply_coe (compThree a₁ a₂ a₃ h₁ h₂ h₃) z
  split_ifs with hlt1 hlt2
  · have hidx : (compThree a₁ a₂ a₃ h₁ h₂ h₃).index z = ⟨0, by simp⟩ := by
      rw [← mem_dietBlock_iff, mem_dietBlock_iff_le_lt]
      dsimp; rw [sz0, sz1]
      exact ⟨Nat.zero_le _, hlt1⟩
    rw [hidx, transParam_compThree_zero] at hz
    omega
  · have hidx : (compThree a₁ a₂ a₃ h₁ h₂ h₃).index z = ⟨1, by simp⟩ := by
      rw [← mem_dietBlock_iff, mem_dietBlock_iff_le_lt]
      dsimp; rw [sz1, sz2]
      exact ⟨by omega, hlt2⟩
    rw [hidx, transParam_compThree_one] at hz
    omega
  · have hidx : (compThree a₁ a₂ a₃ h₁ h₂ h₃).index z = ⟨2, by simp⟩ := by
      rw [← mem_dietBlock_iff, mem_dietBlock_iff_le_lt]
      dsimp; rw [sz2, sz3]
      exact ⟨by omega, z.isLt⟩
    rw [hidx, transParam_compThree_two] at hz
    omega

private lemma sameCycle_dietPerm_three_mod_add_left {a₁ a₂ a₃ : ℕ} (h₁ : 0 < a₁) (h₂ : 0 < a₂)
    (h₃ : 0 < a₃) (z : Fin (a₁ + a₂ + a₃)) :
    (dietPerm (compThree a₁ a₂ a₃ h₁ h₂ h₃)).SameCycle z
      ⟨z.1 % (a₁ + a₂), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩ := by
  let c := compThree a₁ a₂ a₃ h₁ h₂ h₃
  have hm_pos : 0 < a₁ + a₂ := by omega
  suffices ∀ k : ℕ, ∀ w : Fin (a₁ + a₂ + a₃), w.1 = k →
      (dietPerm c).SameCycle w ⟨w.1 % (a₁ + a₂), lt_trans (Nat.mod_lt _ hm_pos) (by omega)⟩ from
    this z.1 z rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro w hwk
    by_cases hwm : w.1 < a₁ + a₂
    · rw [show (⟨w.1 % (a₁ + a₂), lt_trans (Nat.mod_lt _ hm_pos) (by omega)⟩ :
          Fin (a₁ + a₂ + a₃)) = w from Fin.ext (Nat.mod_eq_of_lt hwm)]
    · have hval := dietPerm_compThree_val h₁ h₂ h₃ w
      have hnot1 : ¬ w.1 < a₁ := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hwm] at hval
      dsimp only [c] at *
      have hstep1 : (dietPerm (compThree a₁ a₂ a₃ h₁ h₂ h₃)).SameCycle w
          (dietPerm (compThree a₁ a₂ a₃ h₁ h₂ h₃) w) := ⟨1, by simp⟩
      have hlt_k : (dietPerm (compThree a₁ a₂ a₃ h₁ h₂ h₃) w).1 < k := by omega
      have hrec := ih (dietPerm (compThree a₁ a₂ a₃ h₁ h₂ h₃) w).1 hlt_k
        (dietPerm (compThree a₁ a₂ a₃ h₁ h₂ h₃) w) rfl
      have hmod_eq :
          (dietPerm (compThree a₁ a₂ a₃ h₁ h₂ h₃) w).1 % (a₁ + a₂) = w.1 % (a₁ + a₂) := by
        have hsum : w.1 = (dietPerm (compThree a₁ a₂ a₃ h₁ h₂ h₃) w).1 + (a₁ + a₂) := by omega
        conv_rhs => rw [hsum, Nat.add_mod_right]
      rw [show (⟨(dietPerm (compThree a₁ a₂ a₃ h₁ h₂ h₃) w).1 % (a₁ + a₂),
            lt_trans (Nat.mod_lt _ hm_pos) (by omega)⟩ : Fin (a₁ + a₂ + a₃)) =
          ⟨w.1 % (a₁ + a₂), lt_trans (Nat.mod_lt _ hm_pos) (by omega)⟩ from
        Fin.ext hmod_eq] at hrec
      exact hstep1.trans hrec

/-- Two elements `x, y : Fin (a₁ + a₂ + a₃)` lie in the same orbit of $T_{(a_1, a_2, a_3)}$ if and
only if they are congruent modulo $d = \gcd(a_1 + a_2, a_2 + a_3)$. -/
theorem sameCycle_dietPerm_three_iff {a₁ a₂ a₃ : ℕ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃)
    (x y : Fin (a₁ + a₂ + a₃)) :
    (dietPerm (compThree a₁ a₂ a₃ h₁ h₂ h₃)).SameCycle x y ↔
      x.1 % Nat.gcd (a₁ + a₂) (a₂ + a₃) = y.1 % Nat.gcd (a₁ + a₂) (a₂ + a₃) := by
  let c := compThree a₁ a₂ a₃ h₁ h₂ h₃
  let m := a₁ + a₂
  let s := a₂ + a₃
  let d := Nat.gcd m s
  have hm_pos : 0 < m := by omega
  have hm_le : m ≤ a₁ + a₂ + a₃ := by omega
  constructor
  · refine sameCycle_imp_mod_eq_of_step_mod (dietPerm c) fun z ↦ ?_
    have hz := dietPerm_apply_coe c z
    have hdvd : (d : ℤ) ∣ (((dietPerm c z : ℕ) : ℤ) - (z.1 : ℤ)) := by
      have hdiff : (((dietPerm c z : ℕ) : ℤ) - (z.1 : ℤ)) = transParam c (c.index z) := by
        linarith
      rw [hdiff]
      exact dvd_transParam_three h₁ h₂ h₃ (c.index z)
    exact nat_mod_eq_of_int_dvd_sub hdvd
  · intro hxy
    have hstep :
        ∀ u : Fin m,
          (dietPerm c).SameCycle ⟨u.1, lt_of_lt_of_le u.isLt hm_le⟩
            ⟨(u.1 + s) % m, lt_of_lt_of_le (Nat.mod_lt _ hm_pos) hm_le⟩ := by
      intro u
      let u' : Fin (a₁ + a₂ + a₃) := ⟨u.1, lt_of_lt_of_le u.isLt hm_le⟩
      have h1_step : (dietPerm c).SameCycle u' (dietPerm c u') := ⟨1, by simp⟩
      have h2_step := sameCycle_dietPerm_three_mod_add_left h₁ h₂ h₃ (dietPerm c u')
      have hval := dietPerm_compThree_val h₁ h₂ h₃ u'
      have hmod_eq : (dietPerm c u').1 % m = (u.1 + s) % m := by
        by_cases hu1 : u.1 < a₁
        · have hu1' : u'.1 < a₁ := hu1
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hu1' h] at hval
          rw [hval]
        · have hu1' : ¬ u'.1 < a₁ := hu1
          have hu2' : u'.1 < a₁ + a₂ := u.isLt
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu1',
            ite_eq_left_iff.mpr fun h ↦ absurd hu2' h] at hval
          have hmod_sum : ((dietPerm c u').1 + m) % m = (u.1 + s) % m :=
            congrArg (· % m) hval
          rwa [Nat.add_mod_right] at hmod_sum
      rw [show (⟨(dietPerm c u').1 % (a₁ + a₂),
            lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin (a₁ + a₂ + a₃)) =
          ⟨(u.1 + s) % m, lt_of_lt_of_le (Nat.mod_lt _ hm_pos) hm_le⟩ from
        Fin.ext hmod_eq] at h2_step
      exact h1_step.trans h2_step
    let ux : Fin m := ⟨x.1 % m, Nat.mod_lt _ hm_pos⟩
    let uy : Fin m := ⟨y.1 % m, Nat.mod_lt _ hm_pos⟩
    have hux_d : ux.1 % d = x.1 % d := Nat.mod_mod_of_dvd x.1 (Nat.gcd_dvd_left m s)
    have huy_d : uy.1 % d = y.1 % d := Nat.mod_mod_of_dvd y.1 (Nat.gcd_dvd_left m s)
    have huv : ux.1 % d = uy.1 % d := by rw [hux_d, huy_d, hxy]
    have hx_ux := sameCycle_dietPerm_three_mod_add_left h₁ h₂ h₃ x
    have hy_uy := sameCycle_dietPerm_three_mod_add_left h₁ h₂ h₃ y
    have hmid := sameCycle_emb_of_mod_gcd_eq (dietPerm c) hm_pos hm_le s hstep huv
    exact (hx_ux.trans hmid).trans hy_uy.symm

/-- Explicit orbit set of $x \in \mathrm{Fin}(a_1 + a_2 + a_3)$ under $T_{(a_1, a_2, a_3)}$ as the
arithmetic progression modulo $d = \gcd(a_1 + a_2, a_2 + a_3)$ with integer step multiplier
$k \in \mathbb{Z}$. -/
theorem orbit_dietPerm_three_eq {a₁ a₂ a₃ : ℕ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃)
    (x : Fin (a₁ + a₂ + a₃)) :
    {y : Fin (a₁ + a₂ + a₃) | (dietPerm (compThree a₁ a₂ a₃ h₁ h₂ h₃)).SameCycle x y} =
      {y : Fin (a₁ + a₂ + a₃) |
        ∃ k : ℤ, (y.1 : ℤ) = (x.1 : ℤ) + k * (Nat.gcd (a₁ + a₂) (a₂ + a₃) : ℤ)} := by
  let d := Nat.gcd (a₁ + a₂) (a₂ + a₃)
  ext y
  simp only [Set.mem_ofPred, sameCycle_dietPerm_three_iff h₁ h₂ h₃ x y]
  constructor
  · intro hmod
    refine ⟨(y.1 / d : ℤ) - (x.1 / d : ℤ), ?_⟩
    have hx_div := Nat.div_add_mod x.1 d
    have hy_div := Nat.div_add_mod y.1 d
    have hmod' : x.1 % d = y.1 % d := hmod
    rw [hmod'] at hx_div
    have hx_z : (d : ℤ) * (x.1 / d : ℤ) + (y.1 % d : ℤ) = (x.1 : ℤ) := by exact_mod_cast hx_div
    have hy_z : (d : ℤ) * (y.1 / d : ℤ) + (y.1 % d : ℤ) = (y.1 : ℤ) := by exact_mod_cast hy_div
    linear_combination hx_z - hy_z
  · rintro ⟨k, hk⟩
    exact nat_mod_eq_of_int_dvd_sub ⟨-k, by linear_combination -hk⟩

/-- Explicit 1-indexed bounded-$k$ form of the orbit of $x$ under $T_{(a_1, a_2, a_3)}$ on
$\llbracket 1, n \rrbracket$: writing $x_1 = x + 1 \in \llbracket 1, n \rrbracket$, the 1-indexed
orbit is $\{x_1 + k d \mid k \in \mathbb{Z},\; 1 - x_1 \le k d \le n - x_1\}$. -/
theorem image_add_one_orbit_dietPerm_three_eq {a₁ a₂ a₃ : ℕ} (h₁ : 0 < a₁) (h₂ : 0 < a₂)
    (h₃ : 0 < a₃) (x : Fin (a₁ + a₂ + a₃)) :
    ((fun y : Fin (a₁ + a₂ + a₃) ↦ ((y.1 : ℤ) + 1)) ''
        {y : Fin (a₁ + a₂ + a₃) | (dietPerm (compThree a₁ a₂ a₃ h₁ h₂ h₃)).SameCycle x y}) =
      {z : ℤ | ∃ k : ℤ,
        1 - ((x.1 : ℤ) + 1) ≤ k * (Nat.gcd (a₁ + a₂) (a₂ + a₃) : ℤ) ∧
          k * (Nat.gcd (a₁ + a₂) (a₂ + a₃) : ℤ) ≤
            ((a₁ + a₂ + a₃ : ℕ) : ℤ) - ((x.1 : ℤ) + 1) ∧
          z = ((x.1 : ℤ) + 1) + k * (Nat.gcd (a₁ + a₂) (a₂ + a₃) : ℤ)} := by
  rw [orbit_dietPerm_three_eq h₁ h₂ h₃ x]
  let n := a₁ + a₂ + a₃
  let d := Nat.gcd (a₁ + a₂) (a₂ + a₃)
  ext z
  simp only [Set.mem_image, Set.mem_ofPred]
  constructor
  · rintro ⟨y, ⟨k, hk⟩, rfl⟩
    refine ⟨k, ?_, ?_, by linarith⟩
    · have hy0 : (0 : ℤ) ≤ (y.1 : ℤ) := Nat.cast_nonneg y.1
      linarith
    · have hyn : (y.1 : ℤ) < (n : ℤ) := Nat.cast_lt.mpr y.isLt
      linarith
  · rintro ⟨k, hlow, hhigh, rfl⟩
    have hnonneg : 0 ≤ (x.1 : ℤ) + k * (d : ℤ) := by linarith
    have hlt : ((x.1 : ℤ) + k * (d : ℤ)).toNat < n := by
      have hcast : (((x.1 : ℤ) + k * (d : ℤ)).toNat : ℤ) = (x.1 : ℤ) + k * (d : ℤ) :=
        Int.toNat_of_nonneg hnonneg
      have hlt_z : (((x.1 : ℤ) + k * (d : ℤ)).toNat : ℤ) < (n : ℤ) := by linarith
      exact Nat.cast_lt.mp hlt_z
    refine ⟨⟨((x.1 : ℤ) + k * (d : ℤ)).toNat, hlt⟩, ⟨k, Int.toNat_of_nonneg hnonneg⟩, ?_⟩
    dsimp
    rw [Int.toNat_of_nonneg hnonneg]
    ring

/-- Cyclic type of a symmetric three-interval exchange $T_{(a_1, a_2, a_3)}$: writing
$n = a_1 + a_2 + a_3$, $d = \gcd(a_1 + a_2, a_2 + a_3)$, $q = n / d$, and $r = n \bmod d$, the
cyclic type is $(q + 1)^r q^{d - r}$ (which simplifies to $q^d$ when $r = 0$). -/
theorem fullCycleType_dietPerm_three (a₁ a₂ a₃ : ℕ) (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    let n := a₁ + a₂ + a₃
    let d := Nat.gcd (a₁ + a₂) (a₂ + a₃)
    (dietPerm (compThree a₁ a₂ a₃ h₁ h₂ h₃)).fullCycleType =
      Multiset.replicate (n % d) (n / d + 1) + Multiset.replicate (d - n % d) (n / d) := by
  dsimp only
  let d := Nat.gcd (a₁ + a₂) (a₂ + a₃)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hd_le : d ≤ a₁ + a₂ + a₃ :=
    le_trans (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) (Nat.le_add_right _ _)
  exact fullCycleType_of_sameCycle_iff_mod_eq (dietPerm (compThree a₁ a₂ a₃ h₁ h₂ h₃))
    hd_pos hd_le (sameCycle_dietPerm_three_iff h₁ h₂ h₃)

/-- When $d = \gcd(a_1 + a_2, a_2 + a_3)$ divides $n = a_1 + a_2 + a_3$ (i.e. $r = 0$), the cyclic
type of $T_{(a_1, a_2, a_3)}$ simplifies to $q^d$. -/
theorem fullCycleType_dietPerm_three_of_dvd {a₁ a₂ a₃ : ℕ} (h₁ : 0 < a₁) (h₂ : 0 < a₂)
    (h₃ : 0 < a₃) (hdvd : Nat.gcd (a₁ + a₂) (a₂ + a₃) ∣ a₁ + a₂ + a₃) :
    (dietPerm (compThree a₁ a₂ a₃ h₁ h₂ h₃)).fullCycleType =
      Multiset.replicate (Nat.gcd (a₁ + a₂) (a₂ + a₃))
        ((a₁ + a₂ + a₃) / Nat.gcd (a₁ + a₂) (a₂ + a₃)) := by
  rw [fullCycleType_dietPerm_three a₁ a₂ a₃ h₁ h₂ h₃, Nat.dvd_iff_mod_eq_zero.mp hdvd,
    Nat.sub_zero, Multiset.replicate_zero, zero_add]

/-- The number of orbits $\gamma(T_{(a_1, a_2, a_3)})$ of a symmetric three-interval exchange is
$\gcd(a_1 + a_2, a_2 + a_3)$. -/
theorem orbitCount_dietPerm_three (a₁ a₂ a₃ : ℕ) (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    TauCeti.orbitCount (dietPerm (compThree a₁ a₂ a₃ h₁ h₂ h₃)) =
      Nat.gcd (a₁ + a₂) (a₂ + a₃) := by
  let d := Nat.gcd (a₁ + a₂) (a₂ + a₃)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hd_le : d ≤ a₁ + a₂ + a₃ :=
    le_trans (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) (Nat.le_add_right _ _)
  exact orbitCount_of_sameCycle_iff_mod_eq (dietPerm (compThree a₁ a₂ a₃ h₁ h₂ h₃))
    hd_pos hd_le (sameCycle_dietPerm_three_iff h₁ h₂ h₃)

/-- Pak–Redlich criterion: a three-part composition $(a_1, a_2, a_3)$ is circular (minimal) if and
only if $\gcd(a_1 + a_2, a_2 + a_3) = 1$. -/
theorem isCircular_three_iff_gcd_eq_one (a₁ a₂ a₃ : ℕ) (h₁ : 0 < a₁) (h₂ : 0 < a₂)
    (h₃ : 0 < a₃) :
    IsCircular (compThree a₁ a₂ a₃ h₁ h₂ h₃) ↔ Nat.gcd (a₁ + a₂) (a₂ + a₃) = 1 := by
  rw [isCircular_iff, orbitCount_dietPerm_three]

private lemma eq_compThree_of_length_three {n : ℕ} (c : Composition n) (hc : c.length = 3) :
    ∃ (a₁ a₂ a₃ : ℕ) (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) (_ : n = a₁ + a₂ + a₃),
      HEq c (compThree a₁ a₂ a₃ h₁ h₂ h₃) := by
  obtain ⟨l, h⟩ : ∃ l, c.blocks = l := ⟨c.blocks, rfl⟩
  rcases l with _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, l⟩⟩⟩
  · exfalso; have hl : c.blocks.length = 3 := hc; simp [h] at hl
  · exfalso; have hl : c.blocks.length = 3 := hc; simp [h] at hl
  · exfalso; have hl : c.blocks.length = 3 := hc; simp [h] at hl
  · have hl : l = [] := by
      have hlen : c.blocks.length = 3 := hc
      rw [h, List.length_cons, List.length_cons, List.length_cons] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    subst hl
    have h₁ : 0 < a₁ := c.blocks_pos (by simp [h])
    have h₂ : 0 < a₂ := c.blocks_pos (by simp [h])
    have h₃ : 0 < a₃ := c.blocks_pos (by simp [h])
    have hn : n = a₁ + a₂ + a₃ := by
      have hs := c.blocks_sum; rw [h] at hs
      simp only [List.sum_cons, List.sum_nil, add_zero] at hs; omega
    subst hn
    exact ⟨a₁, a₂, a₃, h₁, h₂, h₃, rfl, heq_of_eq (Composition.ext h)⟩

/-- Divisibility of all translation parameters for any composition `c : Composition n` of
length `3`. -/
theorem dvd_transParam_of_length_three {n : ℕ} (c : Composition n) (hc : c.length = 3)
    (i : Fin c.length) :
    (Nat.gcd (c.blocksFun ⟨0, by omega⟩ + c.blocksFun ⟨1, by omega⟩)
        (c.blocksFun ⟨1, by omega⟩ + c.blocksFun ⟨2, by omega⟩) : ℤ) ∣
      transParam c i := by
  obtain ⟨a₁, a₂, a₃, h₁, h₂, h₃, rfl, hc_heq⟩ := eq_compThree_of_length_three c hc
  cases hc_heq
  exact dvd_transParam_three h₁ h₂ h₃ i

/-- Orbit congruence characterization for any composition `c : Composition n` of length `3`. -/
theorem sameCycle_dietPerm_of_length_three_iff {n : ℕ} (c : Composition n) (hc : c.length = 3)
    (x y : Fin n) :
    (dietPerm c).SameCycle x y ↔
      x.1 %
          Nat.gcd (c.blocksFun ⟨0, by omega⟩ + c.blocksFun ⟨1, by omega⟩)
            (c.blocksFun ⟨1, by omega⟩ + c.blocksFun ⟨2, by omega⟩) =
        y.1 %
          Nat.gcd (c.blocksFun ⟨0, by omega⟩ + c.blocksFun ⟨1, by omega⟩)
            (c.blocksFun ⟨1, by omega⟩ + c.blocksFun ⟨2, by omega⟩) := by
  obtain ⟨a₁, a₂, a₃, h₁, h₂, h₃, rfl, hc_heq⟩ := eq_compThree_of_length_three c hc
  cases hc_heq
  exact sameCycle_dietPerm_three_iff h₁ h₂ h₃ x y

/-- Cyclic type formula for any composition `c : Composition n` of length `3`. -/
theorem fullCycleType_dietPerm_of_length_three {n : ℕ} (c : Composition n) (hc : c.length = 3) :
    let d := Nat.gcd (c.blocksFun ⟨0, by omega⟩ + c.blocksFun ⟨1, by omega⟩)
      (c.blocksFun ⟨1, by omega⟩ + c.blocksFun ⟨2, by omega⟩)
    (dietPerm c).fullCycleType =
      Multiset.replicate (n % d) (n / d + 1) + Multiset.replicate (d - n % d) (n / d) := by
  obtain ⟨a₁, a₂, a₃, h₁, h₂, h₃, rfl, hc_heq⟩ := eq_compThree_of_length_three c hc
  cases hc_heq
  exact fullCycleType_dietPerm_three a₁ a₂ a₃ h₁ h₂ h₃

/-- Orbit count formula for any composition `c : Composition n` of length `3`. -/
theorem orbitCount_dietPerm_of_length_three {n : ℕ} (c : Composition n) (hc : c.length = 3) :
    TauCeti.orbitCount (dietPerm c) =
      Nat.gcd (c.blocksFun ⟨0, by omega⟩ + c.blocksFun ⟨1, by omega⟩)
        (c.blocksFun ⟨1, by omega⟩ + c.blocksFun ⟨2, by omega⟩) := by
  obtain ⟨a₁, a₂, a₃, h₁, h₂, h₃, rfl, hc_heq⟩ := eq_compThree_of_length_three c hc
  cases hc_heq
  exact orbitCount_dietPerm_three a₁ a₂ a₃ h₁ h₂ h₃

/-- Pak–Redlich minimality criterion for any composition `c : Composition n` of length `3`. -/
theorem isCircular_of_length_three_iff {n : ℕ} (c : Composition n) (hc : c.length = 3) :
    IsCircular c ↔
      Nat.gcd (c.blocksFun ⟨0, by omega⟩ + c.blocksFun ⟨1, by omega⟩)
        (c.blocksFun ⟨1, by omega⟩ + c.blocksFun ⟨2, by omega⟩) = 1 := by
  rw [isCircular_iff, orbitCount_dietPerm_of_length_three c hc]

end LengthThree

/-! ### Worked Examples: $(3, 5, 4, 2)$ and $(9, 1, 4)$ -/

section WorkedExamples

/-- The cyclic type of $T_{(3, 5, 4, 2)}$ is the partition $8^1 3^2$, i.e. `{8, 3, 3}`. -/
theorem fullCycleType_dietPerm_comp3542 :
    (dietPerm comp3542).fullCycleType = {8, 3, 3} := by
  have hnot : (dietPerm comp3542).IsCycleNotation
      [[0, 11, 5, 8, 2, 13, 1, 12], [3, 6, 9], [4, 7, 10]] := by
    refine ⟨by decide, by decide, ?_⟩
    rw [List.map_cons, List.map_cons, List.map_singleton, List.prod_cons, List.prod_cons,
      List.prod_singleton, ← mul_assoc, ← dietPerm_comp3542_eq_formPerm]
  rw [Equiv.Perm.fullCycleType_def, hnot.parts_partition_eq]
  simp
  rfl

/-- The three-part composition $(9, 1, 4)$ of $14$. -/
def comp914 : Composition 14 :=
  compThree 9 1 4 (by decide) (by decide) (by decide)

lemma comp914_def : comp914 = compThree 9 1 4 (by decide) (by decide) (by decide) := rfl

private lemma comp914_dietPerm_val (x : Fin 14) :
    ((dietPerm comp914) x : ℕ) =
      if x.1 < 9 then x.1 + 5 else if x.1 < 10 then x.1 - 5 else x.1 - 10 := by
  rw [comp914_def]
  have hv := dietPerm_compThree_val (a₁ := 9) (a₂ := 1) (a₃ := 4)
    (by decide) (by decide) (by decide) x
  change (if x.1 < 9 then (dietPerm _ x).1 = x.1 + 5
    else if x.1 < 10 then (dietPerm _ x).1 + 10 = x.1 + 5
    else (dietPerm _ x).1 = x.1 - 10) at hv
  split_ifs at hv ⊢ <;> omega

/-- Explicit cycle decomposition of $T_{(9, 1, 4)}$ on `Fin 14` (0-indexed
$(0, 5, 10)(1, 6, 11)(2, 7, 12)(3, 8, 13)(4, 9)$, corresponding to 1-indexed
$(1, 6, 11)(2, 7, 12)(3, 8, 13)(4, 9, 14)(5, 10)$). -/
theorem dietPerm_comp914_eq_formPerm :
    dietPerm comp914 =
      List.formPerm [0, 5, 10] *
        List.formPerm [1, 6, 11] *
        List.formPerm [2, 7, 12] *
        List.formPerm [3, 8, 13] *
        List.formPerm [4, 9] := by
  ext x
  rw [comp914_dietPerm_val x]
  fin_cases x <;> decide

/-- Under $T_{(9, 1, 4)}$, the orbit of `8 : Fin 14` (1-indexed `9`) is `{3, 8, 13}`
(1-indexed `{4, 9, 14}`). -/
theorem orbit_dietPerm_comp914_eight :
    {y : Fin 14 | (dietPerm comp914).SameCycle 8 y} = ({3, 8, 13} : Set (Fin 14)) := by
  ext y
  rw [comp914_def, Set.mem_ofPred, sameCycle_dietPerm_three_iff]
  fin_cases y <;> decide

/-- The cyclic type of $T_{(9, 1, 4)}$ is $3^4 2^1$, i.e. `{3, 3, 3, 3, 2}`. -/
theorem fullCycleType_dietPerm_comp914 :
    (dietPerm comp914).fullCycleType = {3, 3, 3, 3, 2} := by
  rw [comp914_def, fullCycleType_dietPerm_three]
  rfl

/-- The symmetric discrete interval exchange $T_{(9, 1, 4)}$ has $5$ orbits. -/
theorem orbitCount_dietPerm_comp914 :
    TauCeti.orbitCount (dietPerm comp914) = 5 := by
  rw [comp914_def, orbitCount_dietPerm_three]
  decide

/-- Counterexample to the literal $k \in \mathbb{N}$ restriction in Theorem
(line 736): for `(9, 1, 4)`, `3` (1-indexed `4`) lies in the orbit of `8` (1-indexed `9`), yet
cannot be written as `8 + 5k` with `k : ℕ`. -/
theorem not_orbit_comp914_nat_mul :
    (dietPerm comp914).SameCycle 8 3 ∧
      ¬ ∃ k : ℕ, ((3 : Fin 14) : ℤ) =
        ((8 : Fin 14) : ℤ) + (k : ℤ) * (Nat.gcd (9 + 1) (1 + 4) : ℤ) := by
  refine ⟨?_, ?_⟩
  · rw [comp914_def, sameCycle_dietPerm_three_iff]
    decide
  · rintro ⟨k, hk⟩
    have hgcd : Nat.gcd (9 + 1) (1 + 4) = 5 := by decide
    have hv3 : ((3 : Fin 14) : ℤ) = 3 := rfl
    have hv8 : ((8 : Fin 14) : ℤ) = 8 := rfl
    rw [hgcd, hv3, hv8] at hk
    omega

/-- Counterexample to the printed cycle `(3, 8, 14)` on line 740: for $T_{(9, 1, 4)}$, 0-indexed `7`
(1-indexed `8`) maps to `12` (1-indexed `13`), and `13` (1-indexed `14`) maps to `3`
(1-indexed `4`). -/
theorem dietPerm_comp914_seven_and_thirteen :
    (dietPerm comp914) 7 = 12 ∧ (dietPerm comp914) 13 = 3 := by
  rw [dietPerm_comp914_eq_formPerm]
  decide

/-- Counterexample to the swapped residue-class size rule on line 759 (`|γ(x)| = [n/d]` if
`x mod d < r`): for `(9, 1, 4)` ($n = 14$, $d = 5$, $r = 4$), 1-indexed `1` (0-indexed `0`,
satisfying `1 % 5 < 4`) has orbit cardinality `3 = 14 / 5 + 1`, whereas 1-indexed `5`
(0-indexed `4`, satisfying `5 % 5 < 4`) has orbit cardinality `2 = 14 / 5`. -/
theorem card_orbit_comp914_zero_and_four :
    (Finset.univ.filter fun y : Fin 14 ↦ (dietPerm comp914).SameCycle 0 y).card = 3 ∧
      (Finset.univ.filter fun y : Fin 14 ↦ (dietPerm comp914).SameCycle 4 y).card = 2 := by
  have heq0 : (Finset.univ.filter fun y : Fin 14 ↦ (dietPerm comp914).SameCycle 0 y) =
      ({0, 5, 10} : Finset (Fin 14)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [comp914_def, sameCycle_dietPerm_three_iff]
    fin_cases y <;> decide
  have heq4 : (Finset.univ.filter fun y : Fin 14 ↦ (dietPerm comp914).SameCycle 4 y) =
      ({4, 9} : Finset (Fin 14)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [comp914_def, sameCycle_dietPerm_three_iff]
    fin_cases y <;> decide
  rw [heq0, heq4]
  decide

end WorkedExamples

end Papers.arxiv_1810_13000

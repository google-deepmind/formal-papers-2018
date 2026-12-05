module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shavkat Ayupov, Karimbergen Kudaybergenov,
   "Local automorphisms on finite-dimensional Lie and Leibniz algebras", arXiv:1803.03142,
   https://arxiv.org/abs/1803.03142. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Lie.LocalMaps
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.Algebra.Lie.NilpotentGeneration
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Local Automorphisms of Filiform Lie Algebras (Section 4 of arXiv:1803.03142)

This file formalizes Section 4 of Shavkat Ayupov and Karimbergen Kudaybergenov,
*"Local automorphisms on finite-dimensional Lie and Leibniz algebras"* (`arXiv:1803.03142`),
under standard Lean axioms:

* `IsFiliform`: finite-dimensional nilpotent Lie algebras `L` with
  `Module.finrank K (LieModule.lowerCentralSeries K L L k) = Module.finrank K L - k - 1` for all
  `1 ≤ k ≤ Module.finrank K L - 1`.
* `IsVergneBasis` and `exists_vergneBasis_of_isFiliform`: self-contained proof over any infinite
  field `K` of Vergne's adapted basis theorem, producing a basis `{e₁, ..., eₙ}` with
  `⁅e₁, eᵢ⁆ = e_{i+1}` for `2 ≤ i ≤ n - 1` (0-indexed: `⁅b 0, b i⁆ = b (i + 1)` for `1 ≤ i`).
* Structure lemmas for Vergne bases: explicit span and coordinate-vanishing descriptions of the
  lower central series (`lowerCentralSeries_eq_span_vergneBasis`,
  `mem_lowerCentralSeries_iff_repr_eq_zero`), centrality of `eₙ` (`vergneBasis_last_mem_center`),
  and vanishing of `[eᵢ, e_{n-1}]` for `i ≥ 3` (`vergneBasis_lie_penultimate_eq_zero`).
* `filiformOp` and `filiformOp_isLieAutomorphism_iff` (Lemma 4.2): `Φ(x) = x + α x₂ e_{n-1} + x₃ eₙ`
  is a Lie automorphism if and only if `α = 1`.
* `filiformPsiEquiv`, `filiformOp_zero_isLocalAutomorphism`, and
  `filiformOp_zero_isProperLocalAutomorphism` (Lemma 4.3): at `α = 0`, `Δ(x) = x + x₃ eₙ` is a
  proper local Lie automorphism.
* `exists_isProperLocalAutomorphism_of_isFiliform` (Theorem 4.1): every finite-dimensional filiform
  Lie algebra of dimension `≥ 3` over a field of characteristic zero admits a proper local Lie
  automorphism.
* `isFiliform_heisenberg`, `three_le_finrank_heisenberg`, and
  `heisenberg_exists_isProperLocalAutomorphism`: non-vacuity witnesses for `TauCeti.heisenberg K`.
-/

public section

namespace Papers.arxiv_1803_03142

open LieModule Module

/-! ### 1. Filiform Lie algebras -/

section FiliformDefs

variable (K : Type*) (L : Type*) [Field K] [LieRing L] [LieAlgebra K L]

/-- A finite-dimensional nilpotent Lie algebra `L` over a field `K` is *filiform* if its lower
central series satisfies
`dim (lowerCentralSeries K L L k) = dim L - k - 1` for all `1 ≤ k ≤ dim L - 1`. -/
def IsFiliform : Prop :=
  FiniteDimensional K L ∧ LieRing.IsNilpotent L ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ Module.finrank K L - 1 →
      Module.finrank K (LieModule.lowerCentralSeries K L L k) = Module.finrank K L - k - 1

/-- Unfolded characterization of `IsFiliform`. -/
theorem isFiliform_iff :
    IsFiliform K L ↔
      FiniteDimensional K L ∧ LieRing.IsNilpotent L ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ Module.finrank K L - 1 →
          Module.finrank K (LieModule.lowerCentralSeries K L L k) = Module.finrank K L - k - 1 :=
  Iff.rfl

end FiliformDefs

section FiliformAPI

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

theorem IsFiliform.finiteDimensional (hL : IsFiliform K L) : FiniteDimensional K L :=
  hL.1

theorem IsFiliform.isNilpotent (hL : IsFiliform K L) : LieRing.IsNilpotent L :=
  hL.2.1

theorem IsFiliform.finrank_lowerCentralSeries (hL : IsFiliform K L) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Module.finrank K L - 1) :
    Module.finrank K (LieModule.lowerCentralSeries K L L k) = Module.finrank K L - k - 1 :=
  hL.2.2 k hk1 hk2

/-- In a filiform Lie algebra of dimension `n ≥ 2`, the `(n - 1)`-st lower central series term
vanishes. -/
theorem IsFiliform.lowerCentralSeries_finrank_sub_one_eq_bot (hL : IsFiliform K L)
    (hn : 2 ≤ Module.finrank K L) :
    LieModule.lowerCentralSeries K L L (Module.finrank K L - 1) = ⊥ := by
  have hfd : FiniteDimensional K L := hL.finiteDimensional
  have h0 : Module.finrank K
      (LieModule.lowerCentralSeries K L L (Module.finrank K L - 1)).toSubmodule = 0 := by
    change Module.finrank K (LieModule.lowerCentralSeries K L L (Module.finrank K L - 1)) = 0
    rw [hL.finrank_lowerCentralSeries (by omega) (le_refl _)]
    omega
  exact LieSubmodule.toSubmodule_injective (Submodule.finrank_eq_zero.mp h0)

/-- The lower central series of a filiform Lie algebra of dimension `n ≥ 2` decreases strictly up
to step `n - 1`. -/
theorem IsFiliform.lowerCentralSeries_ssubset (hL : IsFiliform K L)
    (hn : 2 ≤ Module.finrank K L) {k : ℕ} (hk : k ≤ Module.finrank K L - 2) :
    LieModule.lowerCentralSeries K L L (k + 1) < LieModule.lowerCentralSeries K L L k := by
  have hfd : FiniteDimensional K L := hL.finiteDimensional
  have hle : LieModule.lowerCentralSeries K L L (k + 1) ≤ LieModule.lowerCentralSeries K L L k :=
    LieModule.antitone_lowerCentralSeries K L L (Nat.le_succ k)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hfin := congrArg (fun I : LieIdeal K L ↦ Module.finrank K I) heq
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [hL.finrank_lowerCentralSeries (by omega) (by omega),
      LieModule.lowerCentralSeries_zero] at hfin
    have htop : Module.finrank K (⊤ : LieIdeal K L) = Module.finrank K L :=
      finrank_top K L
    rw [htop] at hfin
    omega
  · rw [hL.finrank_lowerCentralSeries (by omega) (by omega),
      hL.finrank_lowerCentralSeries hkpos (by omega)] at hfin
    omega

/-- The `(n - 2)`-nd lower central series term of a filiform Lie algebra of dimension `≥ 3` has
dimension `1`. -/
theorem IsFiliform.finrank_lowerCentralSeries_sub_two (hL : IsFiliform K L)
    (hn : 3 ≤ Module.finrank K L) :
    Module.finrank K (LieModule.lowerCentralSeries K L L (Module.finrank K L - 2)) = 1 := by
  rw [hL.finrank_lowerCentralSeries (by omega) (by omega)]
  omega

end FiliformAPI

/-! ### 2. Vergne adapted basis -/

section VergneBasis

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- A basis `b : Basis (Fin n) K L` is a *Vergne adapted basis* if `⁅b 0, b i⁆ = b (i + 1)`
for all `1 ≤ i` with `i + 1 < n` (in 1-based notation, `⁅e₁, eᵢ⁆ = e_{i+1}` for
`2 ≤ i ≤ n - 1`). -/
def IsVergneBasis {n : ℕ} (b : Module.Basis (Fin n) K L) : Prop :=
  ∀ (i : Fin n), 1 ≤ (i : ℕ) → ∀ (hi : (i : ℕ) + 1 < n),
    ⁅b ⟨0, Nat.zero_lt_of_lt hi⟩, b i⁆ = b ⟨(i : ℕ) + 1, hi⟩

/-- Unfolded characterization of `IsVergneBasis`. -/
theorem isVergneBasis_iff {n : ℕ} (b : Module.Basis (Fin n) K L) :
    IsVergneBasis b ↔
      ∀ (i : Fin n), 1 ≤ (i : ℕ) → ∀ (hi : (i : ℕ) + 1 < n),
        ⁅b ⟨0, Nat.zero_lt_of_lt hi⟩, b i⁆ = b ⟨(i : ℕ) + 1, hi⟩ :=
  Iff.rfl

theorem IsVergneBasis.lie_zero_succ {n : ℕ} {b : Module.Basis (Fin n) K L}
    (hb : IsVergneBasis b) {i : Fin n} (hi1 : 1 ≤ (i : ℕ)) (hi2 : (i : ℕ) + 1 < n) :
    ⁅b ⟨0, Nat.zero_lt_of_lt hi2⟩, b i⁆ = b ⟨(i : ℕ) + 1, hi2⟩ :=
  hb i hi1 hi2

private lemma lcs_toSubmodule_eq_span_add {k : ℕ} (hL : IsFiliform K L)
    (hk1 : 1 ≤ k) (hk2 : k ≤ Module.finrank K L - 2) {v : L}
    (hv : v ∈ LieModule.lowerCentralSeries K L L k)
    (hvnot : v ∉ LieModule.lowerCentralSeries K L L (k + 1)) :
    (LieModule.lowerCentralSeries K L L (k + 1)).toSubmodule ⊔ Submodule.span K {v} =
      (LieModule.lowerCentralSeries K L L k).toSubmodule := by
  have hfd : FiniteDimensional K L := hL.finiteDimensional
  have hn : 3 ≤ Module.finrank K L := by omega
  have hle : (LieModule.lowerCentralSeries K L L (k + 1)).toSubmodule ⊔ Submodule.span K {v} ≤
      (LieModule.lowerCentralSeries K L L k).toSubmodule := by
    refine sup_le ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
    exact LieModule.antitone_lowerCentralSeries K L L (Nat.le_succ k)
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have h1 : Module.finrank K
      ((LieModule.lowerCentralSeries K L L (k + 1)).toSubmodule ⊔ Submodule.span K {v} :
        Submodule K L) =
      Module.finrank K (LieModule.lowerCentralSeries K L L (k + 1)).toSubmodule + 1 :=
    Submodule.finrank_sup_span_singleton (v := v)
      (p := (LieModule.lowerCentralSeries K L L (k + 1)).toSubmodule) hvnot
  rw [h1]
  change Module.finrank K (LieModule.lowerCentralSeries K L L (k + 1)) + 1 =
    Module.finrank K (LieModule.lowerCentralSeries K L L k)
  rw [hL.finrank_lowerCentralSeries (by omega) (by omega),
    hL.finrank_lowerCentralSeries hk1 (by omega)]
  omega

private def adLeftIntoSubmodule (W : Submodule K L) : Submodule K L where
  carrier := {x : L | ∀ y : L, ⁅x, y⁆ ∈ W}
  zero_mem' y := by simp
  add_mem' hx hy y := by rw [add_lie]; exact W.add_mem (hx y) (hy y)
  smul_mem' c x hx y := by rw [smul_lie]; exact W.smul_mem c (hx y)

private def adRightElementSubmodule (v : L) (W : Submodule K L) : Submodule K L where
  carrier := {x : L | ⁅x, v⁆ ∈ W}
  zero_mem' := by simp
  add_mem' {a b} hx hy := by change ⁅a + b, v⁆ ∈ W; rw [add_lie]; exact W.add_mem hx hy
  smul_mem' c x hx := by change ⁅c • x, v⁆ ∈ W; rw [smul_lie]; exact W.smul_mem c hx

private lemma adLeftIntoSubmodule_lcs2_ne_top (hL : IsFiliform K L)
    (hn : 3 ≤ Module.finrank K L) :
    adLeftIntoSubmodule
        (LieModule.lowerCentralSeries K L L 2).toSubmodule ≠ ⊤ := by
  intro htop
  have hle : (LieModule.lowerCentralSeries K L L 1).toSubmodule ≤
      (LieModule.lowerCentralSeries K L L 2).toSubmodule := by
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
      Submodule.span_le]
    rintro _ ⟨x, -, y, -, rfl⟩
    have hx : x ∈ adLeftIntoSubmodule (LieModule.lowerCentralSeries K L L 2).toSubmodule := by
      rw [htop]; trivial
    exact hx y
  have hlt := hL.lowerCentralSeries_ssubset (by omega) (k := 1) (by omega)
  exact hlt.not_ge hle

private lemma adRightElementSubmodule_ne_top (hL : IsFiliform K L) {k : ℕ}
    (hk2 : k + 1 ≤ Module.finrank K L - 2) {v : L}
    (hvsup : (LieModule.lowerCentralSeries K L L (k + 1)).toSubmodule ⊔ Submodule.span K {v} =
      (LieModule.lowerCentralSeries K L L k).toSubmodule) :
    adRightElementSubmodule v
        (LieModule.lowerCentralSeries K L L (k + 2)).toSubmodule ≠ ⊤ := by
  intro htop
  have hle : (LieModule.lowerCentralSeries K L L (k + 1)).toSubmodule ≤
      (LieModule.lowerCentralSeries K L L (k + 2)).toSubmodule := by
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
      Submodule.span_le]
    rintro _ ⟨x, -, y, hy, rfl⟩
    have hy' : y ∈ (LieModule.lowerCentralSeries K L L (k + 1)).toSubmodule ⊔
        Submodule.span K {v} := by
      rw [hvsup]; exact hy
    rcases Submodule.mem_sup.mp hy' with ⟨w, hw, z, hz, rfl⟩
    rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
    rw [lie_add, lie_smul]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ c ?_)
    · exact LieModule.lie_mem_lowerCentralSeries_succ x hw
    · have hx : x ∈ adRightElementSubmodule v
          (LieModule.lowerCentralSeries K L L (k + 2)).toSubmodule := by
        rw [htop]; trivial
      exact hx
  have hlt := hL.lowerCentralSeries_ssubset (by omega) (k := k + 1) hk2
  exact hlt.not_ge hle

private noncomputable def vergneSeq (e₁ e₂ : L) : ℕ → L
  | 0 => e₁
  | 1 => e₂
  | k + 2 => ⁅e₁, vergneSeq e₁ e₂ (k + 1)⁆

private lemma vergneSeq_zero (e₁ e₂ : L) : vergneSeq e₁ e₂ 0 = e₁ := rfl

private lemma vergneSeq_one (e₁ e₂ : L) : vergneSeq e₁ e₂ 1 = e₂ := rfl

private lemma vergneSeq_succ (e₁ e₂ : L) {i : ℕ} (hi : 1 ≤ i) :
    ⁅e₁, vergneSeq e₁ e₂ i⁆ = vergneSeq e₁ e₂ (i + 1) := by
  cases i with
  | zero => omega
  | succ k => rfl

/-- **Vergne's theorem (existence of an adapted basis)**: over any infinite field `K`, every
finite-dimensional filiform Lie algebra `L` with `dim L ≥ 3` admits a basis `b : Basis (Fin n) K L`
such that `⁅b 0, b i⁆ = b (i + 1)` for all `1 ≤ i` with `i + 1 < n`. -/
theorem exists_vergneBasis_of_isFiliform [Infinite K] (hL : IsFiliform K L)
    (hdim : 3 ≤ Module.finrank K L) :
    ∃ b : Module.Basis (Fin (Module.finrank K L)) K L, IsVergneBasis b := by
  have hfd : FiniteDimensional K L := hL.finiteDimensional
  have hn : 3 ≤ Module.finrank K L := hdim
  let n : ℕ := Module.finrank K L
  have hpick : ∀ j : Fin (n - 2),
      ∃ v : L, v ∈ LieModule.lowerCentralSeries K L L (j.1 + 1) ∧
        v ∉ LieModule.lowerCentralSeries K L L (j.1 + 2) := by
    intro j
    have hlt := hL.lowerCentralSeries_ssubset (by omega) (k := j.1 + 1) (by omega)
    exact IsConcreteLE.exists_of_lt hlt
  choose v hv_mem hv_not using hpick
  have hvsup : ∀ j : Fin (n - 2),
      (LieModule.lowerCentralSeries K L L (j.1 + 2)).toSubmodule ⊔ Submodule.span K {v j} =
        (LieModule.lowerCentralSeries K L L (j.1 + 1)).toSubmodule :=
    fun j ↦ lcs_toSubmodule_eq_span_add hL (by omega) (by omega) (hv_mem j) (hv_not j)
  let fam : Option (Option (Fin (n - 3))) → Submodule K L
    | none => (LieModule.lowerCentralSeries K L L 1).toSubmodule
    | some none => adLeftIntoSubmodule (LieModule.lowerCentralSeries K L L 2).toSubmodule
    | some (some j) =>
        adRightElementSubmodule (v ⟨j.1, by omega⟩)
          (LieModule.lowerCentralSeries K L L (j.1 + 3)).toSubmodule
  have hfam_ne : ∀ idx, fam idx ≠ ⊤ := by
    rintro (rfl | rfl | j)
    · intro htop
      have hlt := hL.lowerCentralSeries_ssubset (by omega) (k := 0) (by omega)
      rw [LieModule.lowerCentralSeries_zero] at hlt
      exact hlt.not_ge (le_of_eq (LieSubmodule.toSubmodule_injective htop).symm)
    · exact adLeftIntoSubmodule_lcs2_ne_top hL hdim
    · exact adRightElementSubmodule_ne_top hL (k := j.1 + 1) (by omega)
        (hvsup ⟨j.1, by omega⟩)
  obtain ⟨e₁, he₁⟩ := Submodule.exists_forall_notMem_of_forall_ne_top fam hfam_ne
  have he₁_not_lcs1 : e₁ ∉ LieModule.lowerCentralSeries K L L 1 := he₁ none
  have he₁_ad : ∃ e₂ : L, ⁅e₁, e₂⁆ ∉ LieModule.lowerCentralSeries K L L 2 := by
    by_contra hnot
    push Not at hnot
    exact he₁ (some none) hnot
  obtain ⟨e₂, he₂⟩ := he₁_ad
  have he₁_v : ∀ j : Fin (n - 3),
      ⁅e₁, v ⟨j.1, by omega⟩⁆ ∉ LieModule.lowerCentralSeries K L L (j.1 + 3) :=
    fun j ↦ he₁ (some (some j))
  have hseq_mem : ∀ m : ℕ, 1 ≤ m → m ≤ n - 2 →
      vergneSeq e₁ e₂ (m + 1) ∈ LieModule.lowerCentralSeries K L L m ∧
        vergneSeq e₁ e₂ (m + 1) ∉ LieModule.lowerCentralSeries K L L (m + 1) := by
    intro m hm1 hm2
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · refine ⟨?_, ?_⟩
        · rw [vergneSeq]
          exact LieModule.lie_mem_lowerCentralSeries_succ e₁ (LieSubmodule.mem_top e₂)
        · rw [vergneSeq]
          exact he₂
      · obtain ⟨ih_mem, ih_not⟩ := ih hmpos (by omega)
        have hm3 : m - 1 < n - 3 := by omega
        have hsup := hvsup ⟨m - 1, by omega⟩
        have hidx1 : (⟨m - 1, by omega⟩ : Fin (n - 2)).1 + 1 = m := by simp; omega
        have hidx2 : (⟨m - 1, by omega⟩ : Fin (n - 2)).1 + 2 = m + 1 := by simp; omega
        rw [hidx1, hidx2] at hsup
        have hmem_sup : vergneSeq e₁ e₂ (m + 1) ∈
            (LieModule.lowerCentralSeries K L L (m + 1)).toSubmodule ⊔
              (K ∙ v ⟨m - 1, by omega⟩) := by
          rw [hsup]
          exact ih_mem
        rcases Submodule.mem_sup.mp hmem_sup with ⟨w, hw, z, hz, hwz⟩
        rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
        have hc0 : c ≠ 0 := by
          rintro rfl
          rw [zero_smul, add_zero] at hwz
          exact ih_not (hwz ▸ hw)
        have hnext : vergneSeq e₁ e₂ (m + 2) = ⁅e₁, w⁆ + c • ⁅e₁, v ⟨m - 1, by omega⟩⁆ := by
          rw [← vergneSeq_succ e₁ e₂ (by omega), ← hwz, lie_add, lie_smul]
        refine ⟨?_, ?_⟩
        · rw [← vergneSeq_succ e₁ e₂ (by omega)]
          exact LieModule.lie_mem_lowerCentralSeries_succ e₁ ih_mem
        · intro hbad
          rw [hnext] at hbad
          have hbad' : c • ⁅e₁, v ⟨m - 1, by omega⟩⁆ ∈
              LieModule.lowerCentralSeries K L L (m + 2) := by
            have hw2 : ⁅e₁, w⁆ ∈ LieModule.lowerCentralSeries K L L (m + 2) :=
              LieModule.lie_mem_lowerCentralSeries_succ e₁ hw
            simpa using (LieModule.lowerCentralSeries K L L (m + 2)).sub_mem hbad hw2
          have hbad'' : ⁅e₁, v ⟨m - 1, by omega⟩⁆ ∈ LieModule.lowerCentralSeries K L L (m + 2) :=
            (LieModule.lowerCentralSeries K L L (m + 2)).smul_mem c⁻¹ hbad' |>
              fun h ↦ by simpa [hc0] using h
          have hnotv := he₁_v ⟨m - 1, hm3⟩
          have hidx3 : (⟨m - 1, hm3⟩ : Fin (n - 3)).1 + 3 = m + 2 := by simp; omega
          rw [hidx3] at hnotv
          exact hnotv hbad''
  have hli : LinearIndependent K (fun i : Fin n ↦ vergneSeq e₁ e₂ i.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg_decomp : g ⟨0, by omega⟩ • e₁ + g ⟨1, by omega⟩ • e₂ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.1), g i • vergneSeq e₁ e₂ i.1 = 0 := by
      have huniv : (Finset.univ : Finset (Fin n)) =
          insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩
            (Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.1))) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
          Fin.ext_iff]
        omega
      rw [huniv, Finset.sum_insert, Finset.sum_insert] at hg
      · simpa only [vergneSeq_zero, vergneSeq_one, add_assoc] using hg
      · simp
      · simp [Fin.ext_iff]
    have htail_mem : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.1),
        g i • vergneSeq e₁ e₂ i.1 ∈ LieModule.lowerCentralSeries K L L 1 := by
      refine Submodule.sum_mem _ fun i hi ↦ ?_
      have hi2 : 2 ≤ i.1 := (Finset.mem_filter.mp hi).2
      have hmi := (hseq_mem (i.1 - 1) (by omega) (by omega)).1
      have hidx : (i.1 - 1) + 1 = i.1 := by omega
      rw [hidx] at hmi
      exact (LieModule.lowerCentralSeries K L L 1).smul_mem (g i)
        (LieModule.antitone_lowerCentralSeries K L L (by omega) hmi)
    have hg1 : g ⟨1, by omega⟩ = 0 := by
      have hbr := congrArg (fun x ↦ ⁅e₁, x⁆) hg_decomp
      rw [lie_zero, lie_add, lie_add, lie_smul, lie_smul, lie_self, smul_zero, zero_add] at hbr
      have htail2 : ⁅e₁, ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.1),
          g i • vergneSeq e₁ e₂ i.1⁆ ∈ LieModule.lowerCentralSeries K L L 2 :=
        LieModule.lie_mem_lowerCentralSeries_succ e₁ htail_mem
      have hterm : g ⟨1, by omega⟩ • ⁅e₁, e₂⁆ ∈ LieModule.lowerCentralSeries K L L 2 := by
        have hneg : -(⁅e₁, ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.1),
            g i • vergneSeq e₁ e₂ i.1⁆) ∈ LieModule.lowerCentralSeries K L L 2 :=
          (LieModule.lowerCentralSeries K L L 2).neg_mem htail2
        rw [← eq_neg_of_add_eq_zero_left hbr] at hneg
        exact hneg
      by_contra hne
      have hmem2 : ⁅e₁, e₂⁆ ∈ LieModule.lowerCentralSeries K L L 2 := by
        have := (LieModule.lowerCentralSeries K L L 2).smul_mem (g ⟨1, by omega⟩)⁻¹ hterm
        simpa [hne] using this
      exact he₂ hmem2
    have hg0 : g ⟨0, by omega⟩ = 0 := by
      rw [hg1, zero_smul, add_zero] at hg_decomp
      have hterm : g ⟨0, by omega⟩ • e₁ ∈ LieModule.lowerCentralSeries K L L 1 := by
        have hneg := (LieModule.lowerCentralSeries K L L 1).neg_mem htail_mem
        rw [← eq_neg_of_add_eq_zero_left hg_decomp] at hneg
        exact hneg
      by_contra hne
      have hmem1 : e₁ ∈ LieModule.lowerCentralSeries K L L 1 := by
        have := (LieModule.lowerCentralSeries K L L 1).smul_mem (g ⟨0, by omega⟩)⁻¹ hterm
        simpa [hne] using this
      exact he₁_not_lcs1 hmem1
    have hcoeff_ge : ∀ m : ℕ, ∀ hmn : m < n, g ⟨m, hmn⟩ = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hmn
        rcases Nat.lt_trichotomy m 1 with hm0 | hm1 | hm2
        · obtain rfl : m = 0 := by omega
          exact hg0
        · obtain rfl : m = 1 := hm1
          exact hg1
        · have hzero : ∀ i : Fin n, i.1 < m → g i = 0 := fun i hi ↦ ih i.1 hi (by omega)
          have hm_decomp : g ⟨m, hmn⟩ • vergneSeq e₁ e₂ m +
              ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m < i.1),
                g i • vergneSeq e₁ e₂ i.1 = 0 := by
            have hsum_eq : ∑ i : Fin n, g i • vergneSeq e₁ e₂ i.1 =
                g ⟨m, hmn⟩ • vergneSeq e₁ e₂ m +
                  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m < i.1),
                    g i • vergneSeq e₁ e₂ i.1 := by
              have hsplit : ∑ i : Fin n, g i • vergneSeq e₁ e₂ i.1 =
                  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ i.1),
                    g i • vergneSeq e₁ e₂ i.1 := by
                refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
                intro i _ hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
                rw [hzero i hi, zero_smul]
              rw [hsplit]
              have hfilt : Finset.univ.filter (fun i : Fin n ↦ m ≤ i.1) =
                  insert ⟨m, hmn⟩ (Finset.univ.filter (fun i : Fin n ↦ m < i.1)) := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff]
                omega
              rw [hfilt, Finset.sum_insert]
              simp
            rwa [← hsum_eq]
          have htail_m : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m < i.1),
              g i • vergneSeq e₁ e₂ i.1 ∈ LieModule.lowerCentralSeries K L L m := by
            refine Submodule.sum_mem _ fun i hi ↦ ?_
            have him : m < i.1 := (Finset.mem_filter.mp hi).2
            have hmi := (hseq_mem (i.1 - 1) (by omega) (by omega)).1
            have hidx : (i.1 - 1) + 1 = i.1 := by omega
            rw [hidx] at hmi
            exact (LieModule.lowerCentralSeries K L L m).smul_mem (g i)
              (LieModule.antitone_lowerCentralSeries K L L (by omega) hmi)
          have hterm_m : g ⟨m, hmn⟩ • vergneSeq e₁ e₂ m ∈ LieModule.lowerCentralSeries K L L m := by
            have hneg := (LieModule.lowerCentralSeries K L L m).neg_mem htail_m
            rw [← eq_neg_of_add_eq_zero_left hm_decomp] at hneg
            exact hneg
          by_contra hne
          have hbad : vergneSeq e₁ e₂ m ∈ LieModule.lowerCentralSeries K L L m := by
            have := (LieModule.lowerCentralSeries K L L m).smul_mem (g ⟨m, hmn⟩)⁻¹ hterm_m
            simpa [hne] using this
          have hnot_m := (hseq_mem (m - 1) (by omega) (by omega)).2
          have hidx1 : (m - 1) + 1 = m := by omega
          rw [hidx1] at hnot_m
          exact hnot_m hbad
    intro i
    exact hcoeff_ge i.1 i.2
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' (fun i : Fin n ↦ vergneSeq e₁ e₂ i.1)
    hli (Fintype.card_fin n), ?_⟩
  intro i hi1 hi2
  simp only [coe_basisOfLinearIndependentOfCardEqFinrank']
  exact vergneSeq_succ e₁ e₂ hi1

end VergneBasis

/-! ### 3. Structure of Vergne bases -/

section VergneStructure

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

private lemma vergneBasis_finrank_eq {n : ℕ} (b : Module.Basis (Fin n) K L) :
    Module.finrank K L = n := by
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- In a Vergne basis `b`, every basis vector `b i` with `k + 1 ≤ i` lies in
`lowerCentralSeries K L L k`. -/
theorem vergneBasis_mem_lowerCentralSeries {n : ℕ} {b : Module.Basis (Fin n) K L}
    (hb : IsVergneBasis b) {k : ℕ} {i : Fin n} (hi : k + 1 ≤ (i : ℕ)) :
    b i ∈ LieModule.lowerCentralSeries K L L k := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [LieModule.lowerCentralSeries_zero]; exact LieSubmodule.mem_top _
  · have hmem : ∀ m : ℕ, ∀ hm : m + 2 < n,
        b ⟨m + 2, hm⟩ ∈ LieModule.lowerCentralSeries K L L (m + 1) := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hbr := hb.lie_zero_succ (i := ⟨1, by omega⟩) (by simp) (by simpa using hm)
        change ⁅b ⟨0, Nat.zero_lt_of_lt hm⟩, b ⟨1, by omega⟩⁆ = b ⟨2, hm⟩ at hbr
        rw [← hbr]
        exact LieModule.lie_mem_lowerCentralSeries_succ _ (LieSubmodule.mem_top _)
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        have hbr := hb.lie_zero_succ (i := ⟨m + 2, by omega⟩) (by simp) (by simpa using hm)
        change ⁅b ⟨0, Nat.zero_lt_of_lt hm⟩, b ⟨m + 2, by omega⟩⁆ = b ⟨m + 3, hm⟩ at hbr
        rw [← hbr]
        exact LieModule.lie_mem_lowerCentralSeries_succ _ hprev
    have hm : (i : ℕ) - 2 + 2 < n := by omega
    have hi_eq : (⟨(i : ℕ) - 2 + 2, hm⟩ : Fin n) = i := by ext; simp; omega
    have hb_mem := hmem ((i : ℕ) - 2) hm
    rw [hi_eq] at hb_mem
    exact LieModule.antitone_lowerCentralSeries K L L (by omega) hb_mem

/-- For `1 ≤ k ≤ n - 1`, `lowerCentralSeries K L L k` is spanned by `{b i | k + 1 ≤ i}`. -/
theorem lowerCentralSeries_eq_span_vergneBasis (hL : IsFiliform K L) {n : ℕ}
    {b : Module.Basis (Fin n) K L} (hb : IsVergneBasis b) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) :
    (LieModule.lowerCentralSeries K L L k).toSubmodule =
      Submodule.span K (b '' {i : Fin n | k + 1 ≤ (i : ℕ)}) := by
  have hn_eq : Module.finrank K L = n := vergneBasis_finrank_eq b
  have hfd : FiniteDimensional K L := hL.finiteDimensional
  have hle : Submodule.span K (b '' {i : Fin n | k + 1 ≤ (i : ℕ)}) ≤
      (LieModule.lowerCentralSeries K L L k).toSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact vergneBasis_mem_lowerCentralSeries hb hi
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have him : b '' {i : Fin n | k + 1 ≤ (i : ℕ)} =
      Set.range (fun j : {i : Fin n // k + 1 ≤ (i : ℕ)} ↦ b j.1) := by
    ext x
    simp [Set.mem_image, Set.mem_range]
  rw [him]
  have hli : LinearIndependent K (fun j : {i : Fin n // k + 1 ≤ (i : ℕ)} ↦ b j.1) :=
    b.linearIndependent.comp Subtype.val Subtype.coe_injective
  rw [finrank_span_eq_card hli]
  change Fintype.card {i : Fin n // k + 1 ≤ (i : ℕ)} =
    Module.finrank K (LieModule.lowerCentralSeries K L L k)
  rw [hL.finrank_lowerCentralSeries hk1 (hn_eq.symm ▸ hk2), hn_eq]
  have hcard : Fintype.card {i : Fin n // k + 1 ≤ (i : ℕ)} = n - k - 1 := by
    let e : {i : Fin n // k + 1 ≤ (i : ℕ)} ≃ Fin (n - (k + 1)) :=
      { toFun := fun i ↦ ⟨i.1.1 - (k + 1), by have := i.2; omega⟩
        invFun := fun j ↦ ⟨⟨j.1 + (k + 1), by omega⟩, by simp⟩
        left_inv := fun i ↦ by ext; simp; have := i.2; omega
        right_inv := fun j ↦ by ext; simp }
    rw [Fintype.card_congr e, Fintype.card_fin]
    omega
  exact hcard

/-- An element `x : L` belongs to `lowerCentralSeries K L L k` (`1 ≤ k ≤ n - 1`) if and only if
its first `k + 1` Vergne-basis coordinates vanish (`b.repr x i = 0` for `i ≤ k`). -/
theorem mem_lowerCentralSeries_iff_repr_eq_zero (hL : IsFiliform K L) {n : ℕ}
    {b : Module.Basis (Fin n) K L} (hb : IsVergneBasis b) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) (x : L) :
    x ∈ LieModule.lowerCentralSeries K L L k ↔ ∀ i : Fin n, (i : ℕ) ≤ k → b.repr x i = 0 := by
  rw [← LieSubmodule.mem_toSubmodule, lowerCentralSeries_eq_span_vergneBasis hL hb hk1 hk2]
  constructor
  · intro hx j hj
    have hle : Submodule.span K (b '' {i : Fin n | k + 1 ≤ (i : ℕ)}) ≤
        LinearMap.ker (b.coord j) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have hi' : k + 1 ≤ (i : ℕ) := hi
      rw [SetLike.mem_coe, LinearMap.mem_ker, Module.Basis.coord_apply, Module.Basis.repr_self]
      have hne : j ≠ i := by intro h; subst h; omega
      exact Finsupp.single_eq_of_ne hne
    exact LinearMap.mem_ker.mp (hle hx)
  · intro hzero
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rcases le_or_gt (i : ℕ) k with hik | hik
    · rw [hzero i hik, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hik, rfl⟩)

/-- The last Vergne basis vector `b (n - 1)` lies in the center of `L`. -/
theorem vergneBasis_last_mem_center (hL : IsFiliform K L) {n : ℕ}
    {b : Module.Basis (Fin n) K L} (hb : IsVergneBasis b) (hn : 3 ≤ n) :
    b ⟨n - 1, by omega⟩ ∈ LieAlgebra.center K L := by
  have hn_eq : Module.finrank K L = n := vergneBasis_finrank_eq b
  have hmem : b ⟨n - 1, by omega⟩ ∈ LieModule.lowerCentralSeries K L L (n - 2) :=
    vergneBasis_mem_lowerCentralSeries hb (by simp; omega)
  have hbot : LieModule.lowerCentralSeries K L L ((n - 2) + 1) = ⊥ := by
    have h := hL.lowerCentralSeries_finrank_sub_one_eq_bot (by rw [hn_eq]; omega)
    rw [hn_eq, show n - 1 = n - 2 + 1 by omega] at h
    exact h
  exact LieModule.lowerCentralSeries_le_center_of_succ_eq_bot hbot hmem

/-- Equation `(10)` of `arXiv:1803.03142`: `[eᵢ, e_{n-1}] = 0` for all `i ≥ 3`
(0-indexed: `⁅b i, b (n - 2)⁆ = 0` for `2 ≤ i`). -/
theorem vergneBasis_lie_penultimate_eq_zero (hL : IsFiliform K L) {n : ℕ}
    {b : Module.Basis (Fin n) K L} (hb : IsVergneBasis b) (hn : 3 ≤ n)
    {i : Fin n} (hi : 2 ≤ (i : ℕ)) :
    ⁅b i, b ⟨n - 2, by omega⟩⁆ = 0 := by
  have hn_eq : Module.finrank K L = n := vergneBasis_finrank_eq b
  have hi_mem : b i ∈ LieModule.lowerCentralSeries K L L 1 :=
    vergneBasis_mem_lowerCentralSeries hb (by omega)
  have hp_mem : b ⟨n - 2, by omega⟩ ∈ LieModule.lowerCentralSeries K L L (n - 3) := by
    rcases Nat.eq_or_lt_of_le hn with h3 | h4
    · subst h3
      rw [show (3 - 3 : ℕ) = 0 by rfl, LieModule.lowerCentralSeries_zero]
      exact LieSubmodule.mem_top _
    · exact vergneBasis_mem_lowerCentralSeries hb (by simp; omega)
  have hbr := LieModule.lowerCentralSeries_bracket_le (R := K) (L := L) 1 (n - 3)
    (LieSubmodule.lie_mem_lie hi_mem hp_mem)
  have hbot : LieModule.lowerCentralSeries K L L (1 + (n - 3) + 1) = ⊥ := by
    have h := hL.lowerCentralSeries_finrank_sub_one_eq_bot (by rw [hn_eq]; omega)
    rw [hn_eq, show n - 1 = 1 + (n - 3) + 1 by omega] at h
    exact h
  rw [hbot, LieSubmodule.mem_bot] at hbr
  exact hbr

private lemma repr_lie_one (hL : IsFiliform K L) {n : ℕ} {b : Module.Basis (Fin n) K L}
    (hb : IsVergneBasis b) (hn : 3 ≤ n) (x y : L) :
    b.repr ⁅x, y⁆ ⟨1, by omega⟩ = 0 := by
  have hxy : ⁅x, y⁆ ∈ LieModule.lowerCentralSeries K L L 1 :=
    LieModule.lie_mem_lowerCentralSeries_succ x (LieSubmodule.mem_top y)
  exact (mem_lowerCentralSeries_iff_repr_eq_zero hL hb (by omega) (by omega) ⁅x, y⁆).mp hxy
    ⟨1, by omega⟩ (by simp)

private lemma repr_lie_two (hL : IsFiliform K L) {n : ℕ} {b : Module.Basis (Fin n) K L}
    (hb : IsVergneBasis b) (hn : 3 ≤ n) (x y : L) :
    b.repr ⁅x, y⁆ ⟨2, by omega⟩ =
      b.repr x ⟨0, by omega⟩ * b.repr y ⟨1, by omega⟩ -
        b.repr x ⟨1, by omega⟩ * b.repr y ⟨0, by omega⟩ := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let x' : L := x - b.repr x i0 • b i0 - b.repr x i1 • b i1
  let y' : L := y - b.repr y i0 • b i0 - b.repr y i1 • b i1
  have hx'_mem : x' ∈ LieModule.lowerCentralSeries K L L 1 := by
    rw [mem_lowerCentralSeries_iff_repr_eq_zero hL hb (by omega) (by omega)]
    intro i hi
    have hi_cases : i = i0 ∨ i = i1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with h | h
      · left; ext; exact h
      · right; ext; exact h
    rcases hi_cases with rfl | rfl <;> simp [x', i0, i1]
  have hy'_mem : y' ∈ LieModule.lowerCentralSeries K L L 1 := by
    rw [mem_lowerCentralSeries_iff_repr_eq_zero hL hb (by omega) (by omega)]
    intro i hi
    have hi_cases : i = i0 ∨ i = i1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with h | h
      · left; ext; exact h
      · right; ext; exact h
    rcases hi_cases with rfl | rfl <;> simp [y', i0, i1]
  have hx_eq : x = (b.repr x i0 • b i0 + b.repr x i1 • b i1) + x' := by simp [x']
  have hy_eq : y = (b.repr y i0 • b i0 + b.repr y i1 • b i1) + y' := by simp [y']
  have hz_mem : ⁅b.repr x i0 • b i0 + b.repr x i1 • b i1, y'⁆ + ⁅x', y⁆ ∈
      LieModule.lowerCentralSeries K L L 2 := by
    refine (LieModule.lowerCentralSeries K L L 2).add_mem ?_ ?_
    · exact LieModule.lie_mem_lowerCentralSeries_succ _ hy'_mem
    · rw [← lie_skew]
      exact (LieModule.lowerCentralSeries K L L 2).neg_mem
        (LieModule.lie_mem_lowerCentralSeries_succ _ hx'_mem)
  have hz0 : b.repr (⁅b.repr x i0 • b i0 + b.repr x i1 • b i1, y'⁆ + ⁅x', y⁆) i2 = 0 :=
    (mem_lowerCentralSeries_iff_repr_eq_zero hL hb (by omega) (by omega) _).mp hz_mem i2
      (by simp [i2])
  have hbr01 : ⁅b i0, b i1⁆ = b i2 :=
    hb.lie_zero_succ (i := i1) (by simp [i1]) (by simp [i1]; omega)
  have hbr10 : ⁅b i1, b i0⁆ = -b i2 := by rw [← lie_skew, hbr01]
  have hlie_head : ⁅b.repr x i0 • b i0 + b.repr x i1 • b i1,
      b.repr y i0 • b i0 + b.repr y i1 • b i1⁆ =
      (b.repr x i0 * b.repr y i1 - b.repr x i1 * b.repr y i0) • b i2 := by
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, zero_add, add_zero,
      hbr01, hbr10, smul_neg]
    module
  have hlie : ⁅x, y⁆ = (b.repr x i0 * b.repr y i1 - b.repr x i1 * b.repr y i0) • b i2 +
      (⁅b.repr x i0 • b i0 + b.repr x i1 • b i1, y'⁆ + ⁅x', y⁆) := by
    conv_lhs => rw [hx_eq]
    rw [add_lie]
    conv_lhs =>
      arg 1
      rw [hy_eq, lie_add]
    rw [add_assoc, hlie_head]
  rw [hlie, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, hz0, add_zero,
    Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

end VergneStructure

/-!
### 4. Operators `Φ` and `Ψ_β`, Lemma 4.2 (`filider`), Lemma 4.3 (`locfili`), Theorem 4.1 (`pure`)
-/

section FiliformOperators

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- The linear operator `(11)` of `arXiv:1803.03142`:
`Φ(x) = x + α x₂ e_{n-1} + x₃ eₙ` (0-indexed: coordinates `⟨1, _⟩` and `⟨2, _⟩`, basis
vectors `b ⟨n - 2, _⟩` and `b ⟨n - 1, _⟩`). -/
noncomputable def filiformOp {n : ℕ} (b : Module.Basis (Fin n) K L) (hn : 3 ≤ n) (α : K) :
    L →ₗ[K] L :=
  LinearMap.id +
    (α • b.coord ⟨1, by omega⟩).smulRight (b ⟨n - 2, by omega⟩) +
    (b.coord ⟨2, by omega⟩).smulRight (b ⟨n - 1, by omega⟩)

/-- Unfolding equation for `filiformOp`. -/
theorem filiformOp_def {n : ℕ} (b : Module.Basis (Fin n) K L) (hn : 3 ≤ n) (α : K) :
    filiformOp b hn α =
      LinearMap.id +
        (α • b.coord ⟨1, by omega⟩).smulRight (b ⟨n - 2, by omega⟩) +
        (b.coord ⟨2, by omega⟩).smulRight (b ⟨n - 1, by omega⟩) := by
  rfl

@[simp, grind =]
theorem filiformOp_apply {n : ℕ} (b : Module.Basis (Fin n) K L) (hn : 3 ≤ n) (α : K) (x : L) :
    filiformOp b hn α x =
      x + (α * b.repr x ⟨1, by omega⟩) • b ⟨n - 2, by omega⟩ +
        (b.repr x ⟨2, by omega⟩) • b ⟨n - 1, by omega⟩ := by
  rfl

/-- Characterization of bracket preservation for `filiformOp b hn α`: it is a Lie algebra
homomorphism if and only if `α = 1`. -/
theorem filiformOp_map_lie_iff (hL : IsFiliform K L) {n : ℕ} {b : Module.Basis (Fin n) K L}
    (hb : IsVergneBasis b) (hn : 3 ≤ n) (α : K) :
    (∀ x y : L, filiformOp b hn α ⁅x, y⁆ = ⁅filiformOp b hn α x, filiformOp b hn α y⁆) ↔
      α = 1 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let ip : Fin n := ⟨n - 2, by omega⟩
  let il : Fin n := ⟨n - 1, by omega⟩
  have hil_center : b il ∈ LieAlgebra.center K L := vergneBasis_last_mem_center hL hb hn
  have hbp : ⁅b i0, b ip⁆ = b il := by
    convert hb.lie_zero_succ (i := ip) (by simp [ip]; omega) (by simp [ip]; omega)
    simp [ip]; omega
  have hlie_pen : ∀ u : L, ⁅u, b ip⁆ =
      b.repr u i0 • b il + b.repr u i1 • ⁅b i1, b ip⁆ := by
    intro u
    have hu_exp : u = b.repr u i0 • b i0 + b.repr u i1 • b i1 +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.1), b.repr u i • b i := by
      conv_lhs => rw [← b.sum_repr u]
      have huniv : (Finset.univ : Finset (Fin n)) =
          insert i0 (insert i1 (Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.1))) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
          Fin.ext_iff, i0, i1]
        omega
      conv_lhs =>
        rw [huniv, Finset.sum_insert (by simp [i0, i1, Fin.ext_iff]),
          Finset.sum_insert (by simp [i1])]
      simp [add_assoc]
    have htail0 : ⁅∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.1),
        b.repr u i • b i, b ip⁆ = 0 := by
      rw [sum_lie]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi2 : 2 ≤ i.1 := (Finset.mem_filter.mp hi).2
      rw [smul_lie, vergneBasis_lie_penultimate_eq_zero hL hb hn hi2, smul_zero]
    conv_lhs => rw [hu_exp]
    rw [add_lie, add_lie, smul_lie, smul_lie, hbp, htail0, add_zero]
  have hlhs : ∀ x y : L, filiformOp b hn α ⁅x, y⁆ =
      ⁅x, y⁆ + (b.repr x i0 * b.repr y i1 - b.repr x i1 * b.repr y i0) • b il := by
    intro x y
    rw [filiformOp_apply, repr_lie_one hL hb hn x y, mul_zero, zero_smul, add_zero,
      repr_lie_two hL hb hn x y]
  have hrhs : ∀ x y : L, ⁅filiformOp b hn α x, filiformOp b hn α y⁆ =
      ⁅x, y⁆ + (α * (b.repr x i0 * b.repr y i1 - b.repr x i1 * b.repr y i0)) • b il := by
    intro x y
    have hzy : ∀ w : L, ⁅w, b il⁆ = 0 := fun w ↦ hil_center w
    have hzw : ∀ w : L, ⁅b il, w⁆ = 0 := fun w ↦ by
      rw [← lie_skew, hil_center w, neg_zero]
    rw [filiformOp_apply, filiformOp_apply]
    change ⁅x + (α * b.repr x i1) • b ip + (b.repr x i2) • b il,
        y + (α * b.repr y i1) • b ip + (b.repr y i2) • b il⁆ =
      ⁅x, y⁆ + (α * (b.repr x i0 * b.repr y i1 - b.repr x i1 * b.repr y i0)) • b il
    simp only [add_lie, lie_add, smul_lie, lie_smul, hzy, hzw, smul_zero, add_zero, lie_self]
    have hdiff : (α * b.repr x i1) • ⁅b ip, y⁆ + (α * b.repr y i1) • ⁅x, b ip⁆ =
        (α * (b.repr x i0 * b.repr y i1 - b.repr x i1 * b.repr y i0)) • b il := by
      rw [add_comm, ← lie_skew (b ip) y, smul_neg, hlie_pen x, hlie_pen y, smul_add, smul_add,
        smul_smul, smul_smul, smul_smul, smul_smul]
      have h1 : (α * b.repr y i1 * b.repr x i1) • ⁅b i1, b ip⁆ -
          (α * b.repr x i1 * b.repr y i1) • ⁅b i1, b ip⁆ = 0 := by
        rw [← sub_smul, show α * b.repr y i1 * b.repr x i1 -
          α * b.repr x i1 * b.repr y i1 = 0 by ring, zero_smul]
      have h2 : (α * b.repr y i1 * b.repr x i0) • b il -
          (α * b.repr x i1 * b.repr y i0) • b il =
          (α * (b.repr x i0 * b.repr y i1 - b.repr x i1 * b.repr y i0)) • b il := by
        rw [← sub_smul]
        congr 1
        ring
      calc
        (α * b.repr y i1 * b.repr x i0) • b il + (α * b.repr y i1 * b.repr x i1) • ⁅b i1, b ip⁆ +
            -((α * b.repr x i1 * b.repr y i0) • b il +
              (α * b.repr x i1 * b.repr y i1) • ⁅b i1, b ip⁆)
          = ((α * b.repr y i1 * b.repr x i0) • b il - (α * b.repr x i1 * b.repr y i0) • b il) +
              ((α * b.repr y i1 * b.repr x i1) • ⁅b i1, b ip⁆ -
                (α * b.repr x i1 * b.repr y i1) • ⁅b i1, b ip⁆) := by abel
        _ = (α * (b.repr x i0 * b.repr y i1 - b.repr x i1 * b.repr y i0)) • b il := by
            rw [h1, add_zero, h2]
    rw [add_assoc, hdiff]
  constructor
  · intro h
    have h01 := h (b i0) (b i1)
    rw [hlhs, hrhs] at h01
    have hdet : b.repr (b i0) i0 * b.repr (b i1) i1 - b.repr (b i0) i1 * b.repr (b i1) i0 = 1 := by
      simp [i0, i1]
    rw [hdet, one_smul, mul_one] at h01
    have hsmul : b il = α • b il := add_left_cancel h01
    have hcoord := congrArg (fun z : L ↦ b.repr z il) hsmul
    simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] at hcoord
    exact hcoord.symm
  · rintro rfl x y
    rw [hlhs, hrhs, one_mul]

private lemma filiformOp_one_injective {n : ℕ} (b : Module.Basis (Fin n) K L) (hn : 3 ≤ n)
    [NeZero (2 : K)] : Function.Injective (filiformOp b hn 1) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [filiformOp_apply, one_mul] at hx
  have hrepr1 : b.repr x ⟨1, by omega⟩ = 0 := by
    have h1 := congrArg (fun z : L ↦ b.repr z ⟨1, by omega⟩) hx
    rcases Nat.eq_or_lt_of_le hn with h3 | h4
    · subst h3
      simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Module.Basis.repr_self,
        map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
      have h2x : (2 : K) * b.repr x ⟨1, by omega⟩ = 0 := by
        calc
          (2 : K) * b.repr x ⟨1, by omega⟩ = b.repr x ⟨1, by omega⟩ + b.repr x ⟨1, by omega⟩ :=
            two_mul _
          _ = b.repr x ⟨1, by omega⟩ + b.repr x ⟨1, by omega⟩ * 1 + b.repr x ⟨2, by omega⟩ * 0 := by
            ring
          _ = 0 := by simpa [Finsupp.single_apply, Fin.ext_iff] using h1
      exact (mul_eq_zero.mp h2x).resolve_left (NeZero.ne (2 : K))
    · have hne1 : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hne2 : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simpa [hne1, hne2] using h1
  have hrepr2 : b.repr x ⟨2, by omega⟩ = 0 := by
    have h2 := congrArg (fun z : L ↦ b.repr z ⟨2, by omega⟩) hx
    rw [hrepr1, zero_smul, add_zero] at h2
    rcases Nat.eq_or_lt_of_le hn with h3 | h4
    · subst h3
      simp only [Nat.reduceSub, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
        Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one, map_zero,
        Finsupp.coe_zero, Pi.zero_apply] at h2
      have h2x : (2 : K) * b.repr x ⟨2, by omega⟩ = 0 := by
        calc
          (2 : K) * b.repr x ⟨2, by omega⟩ = b.repr x ⟨2, by omega⟩ + b.repr x ⟨2, by omega⟩ :=
            two_mul _
          _ = 0 := h2
      exact (mul_eq_zero.mp h2x).resolve_left (NeZero.ne (2 : K))
    · have hne2 : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simpa [hne2] using h2
  rw [hrepr1, hrepr2, zero_smul, zero_smul, add_zero, add_zero] at hx
  exact hx

/-- The global Lie automorphism `filiformOp b hn 1` (over any field with `(2 : K) ≠ 0`). -/
noncomputable def filiformOpEquiv (hL : IsFiliform K L) {n : ℕ}
    {b : Module.Basis (Fin n) K L} (hb : IsVergneBasis b) (hn : 3 ≤ n) [NeZero (2 : K)] :
    L ≃ₗ⁅K⁆ L :=
  have _ : FiniteDimensional K L := hL.finiteDimensional
  let e : L ≃ₗ[K] L := (filiformOp b hn 1).linearEquivOfInjective
    (filiformOp_one_injective b hn) rfl
  { e with
    map_lie' := fun {x y} ↦
      ((filiformOp_map_lie_iff hL hb hn 1).mpr rfl) x y }

@[simp, grind =]
theorem filiformOpEquiv_apply (hL : IsFiliform K L) {n : ℕ} {b : Module.Basis (Fin n) K L}
    (hb : IsVergneBasis b) (hn : 3 ≤ n) [NeZero (2 : K)] (x : L) :
    filiformOpEquiv hL hb hn x = filiformOp b hn 1 x := by
  rfl

/-- **Lemma 4.2 (`filider`)**: the linear operator `filiformOp b hn α` is a Lie algebra
automorphism if and only if `α = 1`. -/
theorem filiformOp_isLieAutomorphism_iff (hL : IsFiliform K L) {n : ℕ}
    {b : Module.Basis (Fin n) K L} (hb : IsVergneBasis b) (hn : 3 ≤ n) [NeZero (2 : K)]
    (α : K) :
    (∃ φ : L ≃ₗ⁅K⁆ L, φ.toLinearEquiv.toLinearMap = filiformOp b hn α) ↔ α = 1 := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine (filiformOp_map_lie_iff hL hb hn α).mp fun x y ↦ ?_
    have hx : filiformOp b hn α x = φ x := by rw [← hφ]; rfl
    have hy : filiformOp b hn α y = φ y := by rw [← hφ]; rfl
    have hxy : filiformOp b hn α ⁅x, y⁆ = φ ⁅x, y⁆ := by rw [← hφ]; rfl
    rw [hxy, hx, hy, φ.map_lie]
  · rintro rfl
    exact ⟨filiformOpEquiv hL hb hn, by ext x; simp⟩

/-- The shear operator `Ψ_β(u) = u + β u₂ eₙ` from the proof of Lemma 4.3 of
`arXiv:1803.03142v2`. -/
noncomputable def filiformPsi {n : ℕ} (b : Module.Basis (Fin n) K L) (hn : 3 ≤ n) (β : K) :
    L →ₗ[K] L :=
  LinearMap.id + (β • b.coord ⟨1, by omega⟩).smulRight (b ⟨n - 1, by omega⟩)

/-- Unfolding equation for `filiformPsi`. -/
theorem filiformPsi_def {n : ℕ} (b : Module.Basis (Fin n) K L) (hn : 3 ≤ n) (β : K) :
    filiformPsi b hn β =
      LinearMap.id + (β • b.coord ⟨1, by omega⟩).smulRight (b ⟨n - 1, by omega⟩) := by
  rfl

@[simp, grind =]
theorem filiformPsi_apply {n : ℕ} (b : Module.Basis (Fin n) K L) (hn : 3 ≤ n) (β : K) (u : L) :
    filiformPsi b hn β u = u + (β * b.repr u ⟨1, by omega⟩) • b ⟨n - 1, by omega⟩ := by
  rfl

/-- `Ψ_β` is a global Lie algebra automorphism for every scalar `β : K` (realized as a rank-one
central shear `LieEquiv.rankOneShear`). -/
noncomputable def filiformPsiEquiv (hL : IsFiliform K L) {n : ℕ}
    {b : Module.Basis (Fin n) K L} (hb : IsVergneBasis b) (hn : 3 ≤ n) (β : K) :
    L ≃ₗ⁅K⁆ L :=
  LieEquiv.rankOneShear
    (β • b.coord ⟨1, by omega⟩)
    (b ⟨n - 1, by omega⟩)
    (fun x hx ↦ by
      have hx0 := (mem_lowerCentralSeries_iff_repr_eq_zero hL hb (k := 1) (by omega)
        (by omega) x).mp hx ⟨1, by omega⟩ (by simp)
      simp [hx0])
    (vergneBasis_last_mem_center hL hb hn)
    (by
      have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [hne])

@[simp, grind =]
theorem filiformPsiEquiv_apply (hL : IsFiliform K L) {n : ℕ} {b : Module.Basis (Fin n) K L}
    (hb : IsVergneBasis b) (hn : 3 ≤ n) (β : K) (u : L) :
    filiformPsiEquiv hL hb hn β u = filiformPsi b hn β u := by
  rw [filiformPsiEquiv, LieEquiv.rankOneShear_apply, filiformPsi_apply]
  simp

/-- At `α = 0`, `Δ := filiformOp b hn 0` (`Δ(x) = x + x₃ eₙ`) is a local Lie automorphism. -/
theorem filiformOp_zero_isLocalAutomorphism (hL : IsFiliform K L) {n : ℕ}
    {b : Module.Basis (Fin n) K L} (hb : IsVergneBasis b) (hn : 3 ≤ n) [NeZero (2 : K)] :
    LieEquiv.IsLocalAutomorphism (filiformOp b hn 0) := by
  rw [LieEquiv.isLocalAutomorphism_iff]
  intro x
  by_cases hx1 : b.repr x ⟨1, by omega⟩ = 0
  · refine ⟨filiformOpEquiv hL hb hn, ?_⟩
    simp [hx1]
  · refine ⟨filiformPsiEquiv hL hb hn (b.repr x ⟨2, by omega⟩ / b.repr x ⟨1, by omega⟩), ?_⟩
    simp [div_mul_cancel₀ _ hx1]

/-- **Lemma 4.3 (`locfili`)**: `Δ := filiformOp b hn 0` is a proper local Lie automorphism (it is
a local Lie automorphism that is not a global Lie automorphism). -/
theorem filiformOp_zero_isProperLocalAutomorphism (hL : IsFiliform K L) {n : ℕ}
    {b : Module.Basis (Fin n) K L} (hb : IsVergneBasis b) (hn : 3 ≤ n) [NeZero (2 : K)] :
    LieEquiv.IsProperLocalAutomorphism (filiformOp b hn 0) := by
  rw [LieEquiv.isProperLocalAutomorphism_iff]
  exact ⟨filiformOp_zero_isLocalAutomorphism hL hb hn, fun ⟨φ, hφ⟩ ↦
    zero_ne_one ((filiformOp_isLieAutomorphism_iff hL hb hn 0).mp ⟨φ, hφ⟩)⟩

/-- **Theorem 4.1 (`pure`)**: every finite-dimensional filiform Lie algebra `L` of dimension at
least `3` over a field `K` of characteristic zero admits a proper local Lie automorphism. -/
theorem exists_isProperLocalAutomorphism_of_isFiliform [CharZero K] (hL : IsFiliform K L)
    (hdim : 3 ≤ Module.finrank K L) :
    ∃ Δ : L →ₗ[K] L, LieEquiv.IsProperLocalAutomorphism Δ := by
  obtain ⟨b, hb⟩ := exists_vergneBasis_of_isFiliform hL hdim
  exact ⟨filiformOp b hdim 0, filiformOp_zero_isProperLocalAutomorphism hL hb hdim⟩

end FiliformOperators

/-! ### 5. Non-vacuity witness: the three-dimensional Heisenberg Lie algebra -/

section NonVacuity

/-- **Non-vacuity witness**: over any field `K`, the three-dimensional Heisenberg Lie algebra
`TauCeti.heisenberg K` is filiform. -/
theorem isFiliform_heisenberg (K : Type*) [Field K] :
    IsFiliform K (TauCeti.heisenberg K) := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro k hk1 hk2
  rw [TauCeti.finrank_heisenberg] at hk2 ⊢
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · change Module.finrank K
      (LieModule.lowerCentralSeries K (TauCeti.heisenberg K)
        (TauCeti.heisenberg K) 1).toSubmodule = 1
    rw [TauCeti.lowerCentralSeries_heisenberg_one_toSubmodule_eq_span_heisenbergZ,
      finrank_span_singleton TauCeti.heisenbergZ_ne_zero]
  · change Module.finrank K
      (LieModule.lowerCentralSeries K (TauCeti.heisenberg K)
        (TauCeti.heisenberg K) 2).toSubmodule = 0
    rw [TauCeti.lowerCentralSeries_heisenberg_two, LieSubmodule.bot_toSubmodule, finrank_bot]

/-- The three-dimensional Heisenberg Lie algebra `TauCeti.heisenberg K` has dimension `≥ 3`. -/
theorem three_le_finrank_heisenberg (K : Type*) [Field K] :
    3 ≤ Module.finrank K (TauCeti.heisenberg K) := by
  rw [TauCeti.finrank_heisenberg]

/-- Joint non-vacuity witness for `exists_isProperLocalAutomorphism_of_isFiliform`: over any field
`K` of characteristic zero, `TauCeti.heisenberg K` admits a proper local Lie automorphism. -/
theorem heisenberg_exists_isProperLocalAutomorphism (K : Type*) [Field K] [CharZero K] :
    ∃ Δ : TauCeti.heisenberg K →ₗ[K] TauCeti.heisenberg K,
      LieEquiv.IsProperLocalAutomorphism Δ :=
  exists_isProperLocalAutomorphism_of_isFiliform (isFiliform_heisenberg K)
    (three_le_finrank_heisenberg K)

end NonVacuity

end Papers.arxiv_1803_03142

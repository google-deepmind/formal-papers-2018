module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Kenny, "Dugundji systems and a
   retract characterization of effective zero-dimensionality", arXiv:1801.10280 (v5),
   https://arxiv.org/abs/1801.10280. Original paper copyright (c) 2018-2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1801_10280.Defs

/-!
# Local Finiteness and Dugundji System Definitions

This module formalizes the Section 3 definitions of locally finite collections and Dugundji
systems from Robert Kenny, *"Dugundji systems and a retract characterization of effective
zero-dimensionality"* (`arXiv:1801.10280v5`):

- Binary finite-set numbering `fsNat` (`FS(id_ℕ)`), local finiteness in union `IsLFInUnion`,
  collections `LF` and `LF'`, and representations `lfRep0` (`δ_0`), `lfRep1` (`δ_1`), and
  `lfRep2` (`δ_2 = δ_{Γ,α}`).
- Shifted basis numbering `BasisNumbering.shift` (`α'`).
- Set distance `setDist`, Dugundji systems `IsDugundjiSystem` with coefficient `1 + ε`
  (Definition 3), `DugundjiSys` (`D(X)`), projection `dugundjiProj` (`π`), and
  representations `dugundjiSysRep` (`δ_3`) and `boundaryRangeRep` (`δ_8`).

## Source correspondence

- `short5crev2.tex`, Section 3:
  - Definition 2 (L1001–1061): `fsNat`, `IsLFInUnion`, `LF`, `LF'`, `lfRep0`, `lfRep1`, `lfRep2`,
    `BasisNumbering.shift`.
  - Definition 3 (L1063–1126) & L1792–1796: `setDist`, `IsDugundjiSystem`, `DugundjiSys`,
    `dugundjiProj`, `dugundjiSysRep`, `boundaryRangeRep`.
-/

public section

open scoped Topology ENNReal
open Weihrauch Computability

namespace Papers.arxiv_1801_10280

/-! ### Local finiteness representations (`FS`, `LF`, `LF'`, `δ_0`, `δ_1`, `δ_2`) -/

section LocallyFinite

/-- Binary finite-set numbering `FS(id_ℕ)` on `Finset ℕ` (Section 3, L1001–1010), coinciding with
Mathlib's `Finset.equivBitIndices` (`ψ : F ↦ ∑_{i ∈ F} 2^i`). -/
def fsNat (k : ℕ) : Finset ℕ := Finset.equivBitIndices k

/-- Definitional equality for `fsNat`. -/
theorem fsNat_def (k : ℕ) : fsNat k = Finset.equivBitIndices k := by rfl

/-- Membership in `fsNat k`. -/
@[simp] theorem mem_fsNat_iff {k i : ℕ} : i ∈ fsNat k ↔ i ∈ Finset.equivBitIndices k := Iff.rfl

/-- Local finiteness in the union `⋃ i, A i` relative to basis numbering `α`
(Section 3, L1020–1025):
every `x ∈ A i` lies in some `α a` intersecting `A j` for only finitely many `j`. -/
def IsLFInUnion {X J : Type*} (α : ℕ → Set X) (A : J → Set X) : Prop :=
  ∀ x : X, ∀ i : J, x ∈ A i →
    ∃ a : ℕ, ∃ S : Finset J, x ∈ α a ∧ ∀ j : J, (A j ∩ α a).Nonempty → j ∈ S

/-- Definitional equality for `IsLFInUnion`. -/
theorem isLFInUnion_def {X J : Type*} (α : ℕ → Set X) (A : J → Set X) :
    IsLFInUnion α A =
      (∀ x : X, ∀ i : J, x ∈ A i →
        ∃ a : ℕ, ∃ S : Finset J, x ∈ α a ∧ ∀ j : J, (A j ∩ α a).Nonempty → j ∈ S) := by rfl

/-- Locally finite countable collections `LF_Γ` (Section 3, L1020), parameterized by a predicate
`Γ : Set X → Prop` so it aligns definitionally with `OpenSets X` and `ClosedSets X`. -/
abbrev LF {X : Type*} (Γ : Set X → Prop) (α : ℕ → Set X) :=
  {A : ℕ → {S : Set X // Γ S} // IsLFInUnion α (fun i ↦ (A i).1)}

/-- Locally finite countable collections `LF'_Γ` whose union is open (Section 3, L1029–1030). -/
abbrev LF' {X : Type*} [TopologicalSpace X] (Γ : Set X → Prop) (α : ℕ → Set X) :=
  {A : ℕ → {S : Set X // Γ S} // IsLFInUnion α (fun i ↦ (A i).1) ∧ IsOpen (⋃ i, (A i).1)}

/-- Representation `δ_0` of `LF Γ α`: sequence representation restricted to `LF Γ α`
(Section 3, L1034). -/
def lfRep0 {X : Type*} {Γ : Set X → Prop} (δΓ : Representation {S : Set X // Γ S})
    (α : ℕ → Set X) : Representation (LF Γ α) :=
  δΓ.seqRep.subtype fun A ↦ IsLFInUnion α (fun i ↦ (A i).1)

/-- Membership characterization for `lfRep0`. -/
@[simp] theorem mem_lfRep0_iff {X : Type*} {Γ : Set X → Prop}
    {δΓ : Representation {S : Set X // Γ S}} {α : ℕ → Set X} {p : ℕ → ℕ} {A : LF Γ α} :
    A ∈ lfRep0 δΓ α p ↔ ∀ i, A.1 i ∈ δΓ (unpairSeq p i) := by
  simp [lfRep0]

/-- Representation `δ_1` of `LF Γ α` (Section 3, L1039–1044): encodes `⟨p, q, r⟩` (as
`interleaveSeq p (interleaveSeq q r)`) where `p` is a `δ_0`-name, `⋃ j, A j ⊆ ⋃ i, α (q i)`,
and `{j | (A j ∩ α (q i)).Nonempty} ⊆ fsNat (r i)`. -/
noncomputable def lfRep1 {X : Type*} [TopologicalSpace X] {Γ : Set X → Prop}
    (δΓ : Representation {S : Set X // Γ S}) (α : BasisNumbering X)
    (hEmpty : ∃ a₀ : ℕ, α a₀ = ∅) : Representation (LF Γ α) where
  toPFun w :=
    let p := evenSubseq w
    let q := evenSubseq (oddSubseq w)
    let r := oddSubseq (oddSubseq w)
    ⟨∃ A : LF Γ α, A ∈ lfRep0 δΓ α p ∧
      (⋃ j, (A.1 j).1) ⊆ (⋃ i, α (q i)) ∧
      ∀ i j, ((A.1 j).1 ∩ α (q i)).Nonempty → j ∈ fsNat (r i),
      fun h ↦ Classical.choose h⟩
  surjective A := by
    classical
    obtain ⟨p, hp⟩ := (lfRep0 δΓ α).exists_mem A
    obtain ⟨a₀, ha₀⟩ := hEmpty
    let P : ℕ → Prop := fun a ↦ ∃ S : Finset ℕ, ∀ j, ((A.1 j).1 ∩ α a).Nonempty → j ∈ S
    have hex : ∀ a : ℕ, P a → ∃ r : ℕ, ∀ j, ((A.1 j).1 ∩ α a).Nonempty → j ∈ fsNat r := by
      rintro a ⟨S, hS⟩
      exact ⟨Finset.equivBitIndices.symm S, fun j hj ↦ by
        rw [mem_fsNat_iff, Finset.equivBitIndices.apply_symm_apply]; exact hS j hj⟩
    let q : ℕ → ℕ := fun a ↦ if P a then a else a₀
    let r : ℕ → ℕ := fun a ↦ if h : P a then (hex a h).choose else 0
    have hcov : (⋃ j, (A.1 j).1) ⊆ ⋃ i, α (q i) := by
      intro x hx
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
      obtain ⟨a, S, hxa, hS⟩ := A.2 x j hxj
      have hPa : P a := ⟨S, hS⟩
      refine Set.mem_iUnion.mpr ⟨a, ?_⟩
      simpa [q, hPa] using hxa
    have hfin : ∀ i j, ((A.1 j).1 ∩ α (q i)).Nonempty → j ∈ fsNat (r i) := by
      intro i j hij
      by_cases hPi : P i
      · have hqi : q i = i := ite_eq_left hPi
        have hri : r i = (hex i hPi).choose := dite_eq_left hPi
        rw [hqi] at hij; rw [hri]
        exact (hex i hPi).choose_spec j hij
      · have hqi : q i = a₀ := ite_eq_right hPi
        rw [hqi, ha₀, Set.inter_empty] at hij
        exact False.elim (Set.not_nonempty_empty hij)
    let w := interleaveSeq p (interleaveSeq q r)
    have hdom : ∃ B : LF Γ α, B ∈ lfRep0 δΓ α (evenSubseq w) ∧
        (⋃ j, (B.1 j).1) ⊆ (⋃ i, α (evenSubseq (oddSubseq w) i)) ∧
        ∀ i j, ((B.1 j).1 ∩ α (evenSubseq (oddSubseq w) i)).Nonempty →
          j ∈ fsNat (oddSubseq (oddSubseq w) i) := by
      refine ⟨A, ?_, ?_, ?_⟩
      · simpa [w] using hp
      · simpa [w] using hcov
      · simpa [w] using hfin
    refine ⟨w, hdom, ?_⟩
    exact Part.mem_unique (Classical.choose_spec hdom).1 (by simpa [w] using hp)

/-- Membership characterization for `lfRep1`. -/
@[simp] theorem mem_lfRep1_iff {X : Type*} [TopologicalSpace X] {Γ : Set X → Prop}
    {δΓ : Representation {S : Set X // Γ S}} {α : BasisNumbering X} {hEmpty : ∃ a₀, α a₀ = ∅}
    {w : ℕ → ℕ} {A : LF Γ α} :
    A ∈ lfRep1 δΓ α hEmpty w ↔
      A ∈ lfRep0 δΓ α (evenSubseq w) ∧
      (⋃ j, (A.1 j).1) ⊆ (⋃ i, α (evenSubseq (oddSubseq w) i)) ∧
      ∀ i j, ((A.1 j).1 ∩ α (evenSubseq (oddSubseq w) i)).Nonempty →
        j ∈ fsNat (oddSubseq (oddSubseq w) i) := by
  change (∃ h : ∃ B : LF Γ α, B ∈ lfRep0 δΓ α (evenSubseq w) ∧
      (⋃ j, (B.1 j).1) ⊆ (⋃ i, α (evenSubseq (oddSubseq w) i)) ∧
      ∀ i j, ((B.1 j).1 ∩ α (evenSubseq (oddSubseq w) i)).Nonempty →
        j ∈ fsNat (oddSubseq (oddSubseq w) i), Classical.choose h = A) ↔ _
  constructor
  · rintro ⟨h, rfl⟩; exact Classical.choose_spec h
  · intro hA
    have hdom : ∃ B : LF Γ α, B ∈ lfRep0 δΓ α (evenSubseq w) ∧
        (⋃ j, (B.1 j).1) ⊆ (⋃ i, α (evenSubseq (oddSubseq w) i)) ∧
        ∀ i j, ((B.1 j).1 ∩ α (evenSubseq (oddSubseq w) i)).Nonempty →
          j ∈ fsNat (oddSubseq (oddSubseq w) i) := ⟨A, hA⟩
    exact ⟨hdom, Part.mem_unique (Classical.choose_spec hdom).1 hA.1⟩

/-- Representation `δ_2 = δ_{Γ,α}` of `LF' Γ α` (Section 3, L1045–1047): strengthens `δ_1` by
requiring
`⋃ j, A j = ⋃ i, α (q i)`. -/
noncomputable def lfRep2 {X : Type*} [TopologicalSpace X] {Γ : Set X → Prop}
    (δΓ : Representation {S : Set X // Γ S}) (α : BasisNumbering X)
    (hEmpty : ∃ a₀ : ℕ, α a₀ = ∅) : Representation (LF' Γ α) where
  toPFun w :=
    let p := evenSubseq w
    let q := evenSubseq (oddSubseq w)
    let r := oddSubseq (oddSubseq w)
    ⟨∃ A : LF' Γ α, (∀ i, A.1 i ∈ δΓ (unpairSeq p i)) ∧
      (⋃ j, (A.1 j).1) = (⋃ i, α (q i)) ∧
      ∀ i j, ((A.1 j).1 ∩ α (q i)).Nonempty → j ∈ fsNat (r i),
      fun h ↦ Classical.choose h⟩
  surjective A := by
    classical
    obtain ⟨p, hp⟩ := δΓ.seqRep.exists_mem A.1
    rw [Representation.mem_seqRep_iff] at hp
    obtain ⟨a₀, ha₀⟩ := hEmpty
    let U := ⋃ j, (A.1 j).1
    let P : ℕ → Prop := fun a ↦ α a ⊆ U ∧
      ∃ S : Finset ℕ, ∀ j, ((A.1 j).1 ∩ α a).Nonempty → j ∈ S
    have hex : ∀ a : ℕ, P a → ∃ r : ℕ, ∀ j, ((A.1 j).1 ∩ α a).Nonempty → j ∈ fsNat r := by
      rintro a ⟨_, S, hS⟩
      exact ⟨Finset.equivBitIndices.symm S, fun j hj ↦ by
        rw [mem_fsNat_iff, Finset.equivBitIndices.apply_symm_apply]; exact hS j hj⟩
    let q : ℕ → ℕ := fun a ↦ if P a then a else a₀
    let r : ℕ → ℕ := fun a ↦ if h : P a then (hex a h).choose else 0
    have heq : U = ⋃ i, α (q i) := by
      ext x
      constructor
      · intro hxU
        obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxU
        obtain ⟨a, S, hxa, hS⟩ := A.2.1 x j hxj
        have hopen : IsOpen (α a ∩ U) := (α.isOpen_apply a).inter A.2.2
        have hxmem : x ∈ α a ∩ U := ⟨hxa, hxU⟩
        obtain ⟨V, ⟨b, rfl⟩, hxb, hbsub⟩ :=
          α.isTopologicalBasis_range.exists_subset_of_mem_open hxmem hopen
        have hPb : P b := ⟨hbsub.trans Set.inter_subset_right, S, fun k ⟨z, hzk, hzb⟩ ↦
          hS k ⟨z, hzk, (hbsub hzb).1⟩⟩
        refine Set.mem_iUnion.mpr ⟨b, ?_⟩
        simpa [q, hPb] using hxb
      · intro hx
        obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
        by_cases hPi : P i
        · have hqi : q i = i := ite_eq_left hPi
          rw [hqi] at hxi
          exact hPi.1 hxi
        · have hqi : q i = a₀ := ite_eq_right hPi
          rw [hqi, ha₀] at hxi
          exact False.elim hxi
    have hfin : ∀ i j, ((A.1 j).1 ∩ α (q i)).Nonempty → j ∈ fsNat (r i) := by
      intro i j hij
      by_cases hPi : P i
      · have hqi : q i = i := ite_eq_left hPi
        have hri : r i = (hex i hPi).choose := dite_eq_left hPi
        rw [hqi] at hij; rw [hri]
        exact (hex i hPi).choose_spec j hij
      · have hqi : q i = a₀ := ite_eq_right hPi
        rw [hqi, ha₀, Set.inter_empty] at hij
        exact False.elim (Set.not_nonempty_empty hij)
    let w := interleaveSeq p (interleaveSeq q r)
    have hdom : ∃ B : LF' Γ α, (∀ i, B.1 i ∈ δΓ (unpairSeq (evenSubseq w) i)) ∧
        (⋃ j, (B.1 j).1) = (⋃ i, α (evenSubseq (oddSubseq w) i)) ∧
        ∀ i j, ((B.1 j).1 ∩ α (evenSubseq (oddSubseq w) i)).Nonempty →
          j ∈ fsNat (oddSubseq (oddSubseq w) i) := by
      refine ⟨A, ?_, ?_, ?_⟩
      · simpa [w] using hp
      · simpa [w, U] using heq
      · simpa [w] using hfin
    refine ⟨w, hdom, Subtype.ext (funext fun i ↦ ?_)⟩
    exact Part.mem_unique ((Classical.choose_spec hdom).1 i) (by simpa [w] using hp i)

/-- Membership characterization for `lfRep2`. -/
@[simp] theorem mem_lfRep2_iff {X : Type*} [TopologicalSpace X] {Γ : Set X → Prop}
    {δΓ : Representation {S : Set X // Γ S}} {α : BasisNumbering X} {hEmpty : ∃ a₀, α a₀ = ∅}
    {w : ℕ → ℕ} {A : LF' Γ α} :
    A ∈ lfRep2 δΓ α hEmpty w ↔
      (∀ i, A.1 i ∈ δΓ (unpairSeq (evenSubseq w) i)) ∧
      (⋃ j, (A.1 j).1) = (⋃ i, α (evenSubseq (oddSubseq w) i)) ∧
      ∀ i j, ((A.1 j).1 ∩ α (evenSubseq (oddSubseq w) i)).Nonempty →
        j ∈ fsNat (oddSubseq (oddSubseq w) i) := by
  change (∃ h : ∃ B : LF' Γ α, (∀ i, B.1 i ∈ δΓ (unpairSeq (evenSubseq w) i)) ∧
      (⋃ j, (B.1 j).1) = (⋃ i, α (evenSubseq (oddSubseq w) i)) ∧
      ∀ i j, ((B.1 j).1 ∩ α (evenSubseq (oddSubseq w) i)).Nonempty →
        j ∈ fsNat (oddSubseq (oddSubseq w) i), Classical.choose h = A) ↔ _
  constructor
  · rintro ⟨h, rfl⟩; exact Classical.choose_spec h
  · intro hA
    have hdom : ∃ B : LF' Γ α, (∀ i, B.1 i ∈ δΓ (unpairSeq (evenSubseq w) i)) ∧
        (⋃ j, (B.1 j).1) = (⋃ i, α (evenSubseq (oddSubseq w) i)) ∧
        ∀ i j, ((B.1 j).1 ∩ α (evenSubseq (oddSubseq w) i)).Nonempty →
          j ∈ fsNat (oddSubseq (oddSubseq w) i) := ⟨A, hA⟩
    exact ⟨hdom, Subtype.ext (funext fun i ↦ Part.mem_unique ((Classical.choose_spec hdom).1 i)
      (hA.1 i))⟩

/-- Shifted basis numbering `α'` of a `BasisNumbering X`, adding `∅` at index `0`. -/
def BasisNumbering.shift {X : Type*} [TopologicalSpace X] (α : BasisNumbering X) :
    BasisNumbering X where
  toFun := shiftNum α
  isOpen_apply
    | 0 => by rw [shiftNum_zero]; exact isOpen_empty
    | n + 1 => by rw [shiftNum_succ]; exact α.isOpen_apply n
  isTopologicalBasis_range := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨_ | n, rfl⟩
      · rw [shiftNum_zero]; exact isOpen_empty
      · rw [shiftNum_succ]; exact α.isOpen_apply n
    · intro x U hxU hU
      obtain ⟨V, ⟨a, rfl⟩, hxa, haU⟩ :=
        α.isTopologicalBasis_range.exists_subset_of_mem_open hxU hU
      exact ⟨α a, ⟨a + 1, shiftNum_succ α a⟩, hxa, haU⟩

/-- `α.shift` evaluates to `∅` at `0`. -/
@[simp] theorem BasisNumbering.shift_zero {X : Type*} [TopologicalSpace X]
    (α : BasisNumbering X) : α.shift 0 = ∅ := shiftNum_zero α

/-- `α.shift` evaluates to `α n` at `n + 1`. -/
@[simp] theorem BasisNumbering.shift_succ {X : Type*} [TopologicalSpace X]
    (α : BasisNumbering X) (n : ℕ) : α.shift (n + 1) = α n := shiftNum_succ α n

/-- `α.shift` contains `∅` at index `0`. -/
theorem BasisNumbering.shift_exists_empty {X : Type*} [TopologicalSpace X]
    (α : BasisNumbering X) : ∃ a₀ : ℕ, α.shift a₀ = ∅ := ⟨0, α.shift_zero⟩

end LocallyFinite

/-! ### Dugundji systems (Definition 3, `D(X)`, `π`, `δ_3`, `δ_4`, `δ_8`) -/

section DugundjiSystems

/-- Extended distance between subsets `⨅ x ∈ U, Metric.infEDist x A` in `ℝ≥0∞`, avoiding the
empty-set `0` totalization of `Real.sInf`. -/
noncomputable def setEDist {X : Type*} [MetricSpace X] (U A : Set X) : ℝ≥0∞ :=
  ⨅ x ∈ U, Metric.infEDist x A

/-- Definitional equality for `setEDist`. -/
theorem setEDist_def {X : Type*} [MetricSpace X] (U A : Set X) :
    setEDist U A = ⨅ x ∈ U, Metric.infEDist x A := by rfl

/-- `setEDist ∅ A = ⊤`. -/
@[simp] theorem setEDist_empty {X : Type*} [MetricSpace X] (A : Set X) :
    setEDist (∅ : Set X) A = ⊤ := by
  simp [setEDist]

/-- `setEDist U A ≤ Metric.infEDist x A` for every `x ∈ U`. -/
theorem setEDist_le_infEDist {X : Type*} [MetricSpace X] {U A : Set X} {x : X} (hx : x ∈ U) :
    setEDist U A ≤ Metric.infEDist x A :=
  iInf₂_le x hx

/-- Monotonicity (antitonicity in the first set) of `setEDist`: if `U ⊆ V`, then
`setEDist V A ≤ setEDist U A`. -/
theorem setEDist_anti_left {X : Type*} [MetricSpace X] {U V A : Set X} (h : U ⊆ V) :
    setEDist V A ≤ setEDist U A :=
  le_iInf₂ fun _ hx ↦ setEDist_le_infEDist (h hx)

/-- If every `x ∈ U` has `c ≤ Metric.infEDist x A`, then `c ≤ setEDist U A`. -/
theorem le_setEDist {X : Type*} [MetricSpace X] {U A : Set X} {c : ℝ≥0∞}
    (hc : ∀ x ∈ U, c ≤ Metric.infEDist x A) : c ≤ setEDist U A :=
  le_iInf₂ hc

/-- Distance between two subsets `d(U, A) = ⨅ x ∈ U, Metric.infDist x A`. -/
noncomputable def setDist {X : Type*} [MetricSpace X] (U A : Set X) : ℝ :=
  sInf ((fun x ↦ Metric.infDist x A) '' U)

/-- Definitional equality for `setDist`. -/
theorem setDist_def {X : Type*} [MetricSpace X] (U A : Set X) :
    setDist U A = sInf ((fun x ↦ Metric.infDist x A) '' U) := by rfl

/-- `setDist U A` is nonnegative for any `U, A`. -/
theorem setDist_nonneg {X : Type*} [MetricSpace X] (U A : Set X) : 0 ≤ setDist U A :=
  Real.sInf_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ Metric.infDist_nonneg

/-- `setDist U A ≤ Metric.infDist x A` for every `x ∈ U`. -/
theorem setDist_le_infDist {X : Type*} [MetricSpace X] {U A : Set X} {x : X} (hx : x ∈ U) :
    setDist U A ≤ Metric.infDist x A :=
  csInf_le ⟨0, fun _ ⟨_, _, hy⟩ ↦ hy ▸ Metric.infDist_nonneg⟩ ⟨x, hx, rfl⟩

/-- If `U` is nonempty and every `x ∈ U` has `c ≤ infDist x A`, then `c ≤ setDist U A`. -/
theorem le_setDist {X : Type*} [MetricSpace X] {U A : Set X} (hU : U.Nonempty) {c : ℝ}
    (hc : ∀ x ∈ U, c ≤ Metric.infDist x A) : c ≤ setDist U A :=
  le_csInf (hU.image _) fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hc x hx

/-- On nonempty `U` and `A`, `setEDist U A = ENNReal.ofReal (setDist U A)`. -/
theorem setEDist_eq_ofReal_setDist {X : Type*} [MetricSpace X] {U A : Set X}
    (hU : U.Nonempty) (hA : A.Nonempty) : setEDist U A = ENNReal.ofReal (setDist U A) := by
  have hle : ∀ x ∈ U, ENNReal.ofReal (setDist U A) ≤ Metric.infEDist x A := fun x hx ↦ by
    rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hA)]
    exact ENNReal.ofReal_le_ofReal (show setDist U A ≤ (Metric.infEDist x A).toReal from
      setDist_le_infDist hx)
  refine le_antisymm ?_ (le_setEDist hle)
  have hne : setEDist U A ≠ ⊤ := by
    obtain ⟨x₀, hx₀⟩ := hU
    exact ne_top_of_le_ne_top (Metric.infEDist_ne_top hA) (setEDist_le_infEDist hx₀)
  rw [← ENNReal.ofReal_toReal hne]
  refine ENNReal.ofReal_le_ofReal (le_setDist hU fun x hx ↦ ?_)
  exact ENNReal.toReal_mono (Metric.infEDist_ne_top hA) (setEDist_le_infEDist hx)

/-- A *Dugundji system* for a nonempty closed set `A ⊆ X` with coefficient `1 + ε` (`ε > 0`)
(Definition 3, L1063–1078). Uses `setEDist` and `Metric.ediam` to avoid totalization
degeneracies on empty or unbounded sets. -/
structure IsDugundjiSystem {X : Type*} [MetricSpace X] (ε : ℝ) (A : Set X)
    (V : ℕ → OpenSets X) (y : ℕ → X) : Prop where
  /-- `A` is closed in `X`. -/
  isClosed_A : IsClosed A
  /-- `A` is nonempty. -/
  nonempty_A : A.Nonempty
  /-- The coefficient offset `ε` is strictly positive. -/
  pos_eps : 0 < ε
  /-- `(V_i)_i` is locally finite in `⋃ i, V_i`. -/
  locallyFinite_union : ∀ x ∈ ⋃ i, (V i).1, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    {j : ℕ | ((V j).1 ∩ U).Nonempty}.Finite
  /-- `⋃ i, V_i = X \ A`. -/
  iUnion_eq_compl : (⋃ i, (V i).1) = Aᶜ
  /-- Every point `y_i` belongs to `A`. -/
  mem_A : ∀ i, y i ∈ A
  /-- Relative approximation bound `d(x, y_i) ≤ (1 + ε) d_A(x)` for `x ∈ V_i`. -/
  dist_le : ∀ i, ∀ x ∈ (V i).1, dist x (y i) ≤ (1 + ε) * Metric.infDist x A
  /-- Vanishing-diameter condition near `A` (in `ℝ≥0∞` so empty/unbounded sets cannot
  spuriously collapse). -/
  tendsto_diam_zero : ∀ n : ℕ → ℕ,
    Filter.Tendsto (fun i ↦ setEDist (V (n i)).1 A) Filter.atTop (𝓝 0) →
    Filter.Tendsto (fun i ↦ Metric.ediam (V (n i)).1) Filter.atTop (𝓝 0)

/-- Corollary recovering the real `Metric.diam` vanishing condition on nonempty sequences. -/
theorem IsDugundjiSystem.tendsto_metricDiam_zero {X : Type*} [MetricSpace X] {ε : ℝ}
    {A : Set X} {V : ℕ → OpenSets X} {y : ℕ → X} (h : IsDugundjiSystem ε A V y)
    {n : ℕ → ℕ} (hne : ∀ i, (V (n i)).1.Nonempty)
    (htend : Filter.Tendsto (fun i ↦ setDist (V (n i)).1 A) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun i ↦ Metric.diam (V (n i)).1) Filter.atTop (𝓝 0) := by
  have he : Filter.Tendsto (fun i ↦ setEDist (V (n i)).1 A) Filter.atTop (𝓝 0) := by
    have hfun : (fun i ↦ setEDist (V (n i)).1 A) =
        fun i ↦ ENNReal.ofReal (setDist (V (n i)).1 A) :=
      funext fun i ↦ setEDist_eq_ofReal_setDist (hne i) h.nonempty_A
    rw [hfun, ← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal htend
  have hed := h.tendsto_diam_zero n he
  have hreal : Filter.Tendsto (fun i ↦ (Metric.ediam (V (n i)).1).toReal) Filter.atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hed
  simpa [Metric.diam] using hreal

/-- Monotonicity of `IsDugundjiSystem` in `ε`. -/
theorem IsDugundjiSystem.mono_eps {X : Type*} [MetricSpace X] {ε₁ ε₂ : ℝ} {A : Set X}
    {V : ℕ → OpenSets X} {y : ℕ → X} (h : IsDugundjiSystem ε₁ A V y) (hle : ε₁ ≤ ε₂) :
    IsDugundjiSystem ε₂ A V y where
  isClosed_A := h.isClosed_A
  nonempty_A := h.nonempty_A
  pos_eps := h.pos_eps.trans_le hle
  locallyFinite_union := h.locallyFinite_union
  iUnion_eq_compl := h.iUnion_eq_compl
  mem_A := h.mem_A
  dist_le i x hx := (h.dist_le i x hx).trans
    (mul_le_mul_of_nonneg_right (by linarith) Metric.infDist_nonneg)
  tendsto_diam_zero := h.tendsto_diam_zero

/-- `D(X)`: the set of all Dugundji systems (with default coefficient `1 + 1 = 2`, L1086–1092). -/
abbrev DugundjiSys (X : Type*) [MetricSpace X] :=
  {D : (ℕ → OpenSets X) × (ℕ → X) // IsDugundjiSystem 1 (⋃ i, (D.1 i).1)ᶜ D.1 D.2}

/-- The projection `π : D(X) → {A : ClosedSets X // A.1.Nonempty}` mapping `((V_i)_i, (y_i)_i)`
to `X \ ⋃_i V_i` (Section 3, L1095–1096). -/
def dugundjiProj {X : Type*} [MetricSpace X] (D : DugundjiSys X) :
    {A : ClosedSets X // A.1.Nonempty} :=
  ⟨⟨(⋃ i, (D.1.1 i).1)ᶜ, D.2.isClosed_A⟩, D.2.nonempty_A⟩

/-- Definitional equality for `dugundjiProj`. -/
theorem dugundjiProj_def {X : Type*} [MetricSpace X] (D : DugundjiSys X) :
    dugundjiProj D = ⟨⟨(⋃ i, (D.1.1 i).1)ᶜ, D.2.isClosed_A⟩, D.2.nonempty_A⟩ := by rfl

/-- Underlying set of `dugundjiProj D`. -/
@[simp] theorem dugundjiProj_val_val {X : Type*} [MetricSpace X] (D : DugundjiSys X) :
    (dugundjiProj D).1.1 = (⋃ i, (D.1.1 i).1)ᶜ := by rfl

/-- Every `D : DugundjiSys X` has `D.1.1` in `LF' IsOpen M.stdBallNum.shift`. -/
theorem DugundjiSys.isLFInUnion {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (D : DugundjiSys X) :
    IsLFInUnion M.stdBallNum.shift (fun i ↦ (D.1.1 i).1) := by
  intro x i hxi
  obtain ⟨U, hU, hxU, hfin⟩ := D.2.locallyFinite_union x (Set.mem_iUnion.mpr ⟨i, hxi⟩)
  obtain ⟨W, ⟨a, rfl⟩, hxa, haU⟩ :=
    M.stdBallNum.shift.isTopologicalBasis_range.exists_subset_of_mem_open hxU hU
  refine ⟨a, hfin.toFinset, hxa, fun j ⟨z, hzj, hza⟩ ↦ ?_⟩
  exact hfin.mem_toFinset.mpr ⟨z, hzj, haU hza⟩

/-- Representation `δ_3` of `DugundjiSys X` (Section 3, L1102–1106): interleaves a `δ_2`-name of
`(V_i)_i` (for `α'`) with a `δ_X^ω`-name of `(y_i)_i`. -/
noncomputable def ComputableMetricSpace.dugundjiSysRep {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : Representation (DugundjiSys X) where
  toPFun w :=
    let δ2 := lfRep2 (openSetRep M.stdBallNum) M.stdBallNum.shift M.stdBallNum.shift_exists_empty
    ⟨∃ D : DugundjiSys X,
      (⟨D.1.1, D.isLFInUnion M, isOpen_iUnion fun i ↦ (D.1.1 i).2⟩ :
        LF' IsOpen M.stdBallNum.shift) ∈ δ2 (evenSubseq w) ∧
      D.1.2 ∈ M.cauchyRep.seqRep (oddSubseq w),
      fun h ↦ Classical.choose h⟩
  surjective D := by
    let δ2 := lfRep2 (openSetRep M.stdBallNum) M.stdBallNum.shift M.stdBallNum.shift_exists_empty
    let Vlf : LF' IsOpen M.stdBallNum.shift :=
      ⟨D.1.1, D.isLFInUnion M, isOpen_iUnion fun i ↦ (D.1.1 i).2⟩
    obtain ⟨p, hp⟩ := δ2.exists_mem Vlf
    obtain ⟨q, hq⟩ := M.cauchyRep.seqRep.exists_mem D.1.2
    have hdom : ∃ D' : DugundjiSys X,
        (⟨D'.1.1, D'.isLFInUnion M, isOpen_iUnion fun i ↦ (D'.1.1 i).2⟩ :
          LF' IsOpen M.stdBallNum.shift) ∈ δ2 (evenSubseq (interleaveSeq p q)) ∧
        D'.1.2 ∈ M.cauchyRep.seqRep (oddSubseq (interleaveSeq p q)) :=
      ⟨D, by simpa using hp, by simpa using hq⟩
    refine ⟨interleaveSeq p q, hdom, Subtype.ext (Prod.ext ?_ ?_)⟩
    · have hV := Part.mem_unique (Classical.choose_spec hdom).1 (by simpa using hp)
      exact congrArg Subtype.val hV
    · exact Part.mem_unique (Classical.choose_spec hdom).2 (by simpa using hq)

/-- Membership characterization for `M.dugundjiSysRep` (`δ_3`). -/
@[simp] theorem ComputableMetricSpace.mem_dugundjiSysRep_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {w : ℕ → ℕ} {D : DugundjiSys X} :
    D ∈ M.dugundjiSysRep w ↔
      (⟨D.1.1, D.isLFInUnion M, isOpen_iUnion fun i ↦ (D.1.1 i).2⟩ :
        LF' IsOpen M.stdBallNum.shift) ∈
          lfRep2 (openSetRep M.stdBallNum) M.stdBallNum.shift
            M.stdBallNum.shift_exists_empty (evenSubseq w) ∧
      D.1.2 ∈ M.cauchyRep.seqRep (oddSubseq w) := by
  let δ2 := lfRep2 (openSetRep M.stdBallNum) M.stdBallNum.shift M.stdBallNum.shift_exists_empty
  change (∃ h : ∃ D' : DugundjiSys X,
      (⟨D'.1.1, D'.isLFInUnion M, isOpen_iUnion fun i ↦ (D'.1.1 i).2⟩ :
        LF' IsOpen M.stdBallNum.shift) ∈ δ2 (evenSubseq w) ∧
      D'.1.2 ∈ M.cauchyRep.seqRep (oddSubseq w), Classical.choose h = D) ↔ _
  constructor
  · rintro ⟨h, rfl⟩; exact Classical.choose_spec h
  · intro hD
    have hdom : ∃ D' : DugundjiSys X,
        (⟨D'.1.1, D'.isLFInUnion M, isOpen_iUnion fun i ↦ (D'.1.1 i).2⟩ :
          LF' IsOpen M.stdBallNum.shift) ∈ δ2 (evenSubseq w) ∧
        D'.1.2 ∈ M.cauchyRep.seqRep (oddSubseq w) := ⟨D, hD⟩
    refine ⟨hdom, Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact congrArg Subtype.val (Part.mem_unique (Classical.choose_spec hdom).1 hD.1)
    · exact Part.mem_unique (Classical.choose_spec hdom).2 hD.2

/-- Representation `δ_8` of nonempty closed sets `{A : ClosedSets X // A.1.Nonempty}`
(Section 3, L1792–1796): `⟨p, q⟩` names `A` iff `∃ B` closed with `frontier A ⊆ B ⊆ A`, `p` is a
`δ_range`-name of `B`, and `q` is a `δ_{Π⁰₁}`-name of `A`. -/
noncomputable def ComputableMetricSpace.boundaryRangeRep {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) : Representation {A : ClosedSets X // A.1.Nonempty} where
  toPFun w :=
    ⟨∃ A : {A : ClosedSets X // A.1.Nonempty},
      (∃ B : ClosedSets X, frontier A.1.1 ⊆ B.1 ∧ B.1 ⊆ A.1.1 ∧ B ∈ M.rangeRep (evenSubseq w)) ∧
      A.1 ∈ closedSetRep M.stdBallNum (oddSubseq w),
      fun h ↦ Classical.choose h⟩
  surjective A := by
    obtain ⟨p, hp⟩ := M.rangeRep.exists_mem A.1
    obtain ⟨q, hq⟩ := (closedSetRep M.stdBallNum).exists_mem A.1
    have hfr : frontier A.1.1 ⊆ A.1.1 := by
      rw [frontier, A.1.2.closure_eq]
      exact Set.sdiff_subset
    have hdom : ∃ A' : {A : ClosedSets X // A.1.Nonempty},
        (∃ B : ClosedSets X, frontier A'.1.1 ⊆ B.1 ∧ B.1 ⊆ A'.1.1 ∧
          B ∈ M.rangeRep (evenSubseq (interleaveSeq p q))) ∧
        A'.1 ∈ closedSetRep M.stdBallNum (oddSubseq (interleaveSeq p q)) :=
      ⟨A, ⟨A.1, hfr, Set.Subset.rfl, by simpa using hp⟩, by simpa using hq⟩
    refine ⟨interleaveSeq p q, hdom, Subtype.ext ?_⟩
    exact Part.mem_unique (Classical.choose_spec hdom).2 (by simpa using hq)

/-- Membership characterization for `M.boundaryRangeRep` (`δ_8`). -/
@[simp] theorem ComputableMetricSpace.mem_boundaryRangeRep_iff {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} {w : ℕ → ℕ} {A : {A : ClosedSets X // A.1.Nonempty}} :
    A ∈ M.boundaryRangeRep w ↔
      (∃ B : ClosedSets X, frontier A.1.1 ⊆ B.1 ∧ B.1 ⊆ A.1.1 ∧ B ∈ M.rangeRep (evenSubseq w)) ∧
      A.1 ∈ closedSetRep M.stdBallNum (oddSubseq w) := by
  change (∃ h : ∃ A' : {A : ClosedSets X // A.1.Nonempty},
      (∃ B : ClosedSets X, frontier A'.1.1 ⊆ B.1 ∧ B.1 ⊆ A'.1.1 ∧ B ∈ M.rangeRep (evenSubseq w)) ∧
      A'.1 ∈ closedSetRep M.stdBallNum (oddSubseq w), Classical.choose h = A) ↔ _
  constructor
  · rintro ⟨h, rfl⟩; exact Classical.choose_spec h
  · intro hA
    have hdom : ∃ A' : {A : ClosedSets X // A.1.Nonempty},
        (∃ B : ClosedSets X, frontier A'.1.1 ⊆ B.1 ∧ B.1 ⊆ A'.1.1 ∧
          B ∈ M.rangeRep (evenSubseq w)) ∧
        A'.1 ∈ closedSetRep M.stdBallNum (oddSubseq w) := ⟨A, hA⟩
    exact ⟨hdom, Subtype.ext (Part.mem_unique (Classical.choose_spec hdom).2 hA.2)⟩

end DugundjiSystems

end Papers.arxiv_1801_10280

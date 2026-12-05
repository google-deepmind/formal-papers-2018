module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ofir Gorodetsky, "Mean values of arithmetic
   functions in short intervals and in arithmetic progressions in the large-degree limit",
   arXiv:1810.00483 (v2), https://arxiv.org/abs/1810.00483, DOI: https://doi.org/10.1112/mtk.12032.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.IrreducibleCount
public import PaperLib.NumberTheory.FunctionField.HayesCharacter
public import PaperLib.NumberTheory.FunctionField.PolyArith
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import TauCeti.RingTheory.Polynomial.Factors

/-!
# Function-Field Monic Polynomials and Extended Factorization Types

Core definitions for monic polynomials over a field `Fq` (reusing the canonical submonoid
`Polynomial.monics Fq` and specializing to finite fields), extended factorization types
`ExtFactType`, polynomial factorization types `polyFactType`, degree parts `polyDegreePart`, and
the exponent-map bijection `monicPolyFactTypePartitionEquiv`, formalized under standard Lean
axioms.

## Main declarations

* `MonicPoly`, `monicOfDeg`: paper alias for `Polynomial.monics` and degree-`n` finset of size
  `|Fq| ^ n`.
* `ExtFactType`, `ExtFactType.size`, `ExtFactType.length`, `ExtFactType.slice`,
  `factTypeOfPartition`, `extFactTypesOfSize`.
* `polyFactType`, `polyDegreePart`, `monicPolyFactTypePartitionEquiv`,
  `exists_polyFactType_eq_factTypeOfPartition_iff`.

## Source correspondence

* `MeanValue.tex` (`arXiv:1810.00483v2`):
  * Section 1.1: `MonicPoly`, `monicOfDeg`, `polyFactType`.
  * Section 2: `ExtFactType.size`, `ExtFactType.length`.
  * Sections 5.1 and 6: `ExtFactType.slice`, `polyDegreePart`, `factTypeOfPartition`,
    `extFactTypesOfSize`, `monicPolyFactTypePartitionEquiv`.
-/

public section

namespace Papers.arxiv_1810_00483

open Polynomial

/-! ### 1. Monic Polynomials and Degree Slices -/

section MonicPoly

/-- Paper notation for the canonical submonoid carrier `Polynomial.monics Fq` of monic polynomials
over a semiring `Fq`. -/
abbrev MonicPoly (Fq : Type*) [Semiring Fq] : Type _ := Polynomial.monics Fq

/-- Extensionality for monic polynomials via their underlying polynomials. -/
theorem MonicPoly.ext {Fq : Type*} [Semiring Fq] {f g : MonicPoly Fq} (h : f.1 = g.1) :
    f = g := Subtype.ext h

/-- The underlying polynomial of a monic polynomial is monic. -/
theorem MonicPoly.monic {Fq : Type*} [Semiring Fq] (f : MonicPoly Fq) : f.1.Monic := f.2

/-- The underlying polynomial of `1 : MonicPoly Fq` is `1`. -/
theorem MonicPoly.coe_one {Fq : Type*} [Semiring Fq] :
    ((1 : MonicPoly Fq) : Fq[X]) = 1 := rfl

/-- Multiplication of monic polynomials coerces to polynomial multiplication. -/
theorem MonicPoly.coe_mul {Fq : Type*} [Semiring Fq] (f g : MonicPoly Fq) :
    ((f * g : MonicPoly Fq) : Fq[X]) = f.1 * g.1 := rfl

/-- Exponentiation of a monic polynomial coerces to polynomial exponentiation. -/
theorem MonicPoly.coe_pow {Fq : Type*} [Semiring Fq] (f : MonicPoly Fq) (n : ℕ) :
    ((f ^ n : MonicPoly Fq) : Fq[X]) = f.1 ^ n := rfl

/-- Finite products of monic polynomials coerce to finite products in `Fq[X]`. -/
theorem MonicPoly.coe_prod {Fq : Type*} [CommSemiring Fq] {ι : Type*}
    (s : Finset ι) (f : ι → MonicPoly Fq) :
    ((∏ i ∈ s, f i : MonicPoly Fq) : Fq[X]) = ∏ i ∈ s, (f i).1 := by
  classical induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, MonicPoly.coe_mul, ih]

/-- Degree additivity for products of monic polynomials. -/
theorem MonicPoly.natDegree_mul {Fq : Type*} [Semiring Fq] (f g : MonicPoly Fq) :
    (f * g).1.natDegree = f.1.natDegree + g.1.natDegree := f.2.natDegree_mul g.2

/-- Degree scaling for powers of monic polynomials. -/
theorem MonicPoly.natDegree_pow {Fq : Type*} [Semiring Fq] (f : MonicPoly Fq)
    (n : ℕ) : (f ^ n).1.natDegree = n * f.1.natDegree := f.2.natDegree_pow n

/-- Degree additivity for finite products of monic polynomials. -/
theorem MonicPoly.natDegree_prod {Fq : Type*} [CommSemiring Fq] {ι : Type*} (s : Finset ι)
    (f : ι → MonicPoly Fq) : (∏ i ∈ s, f i).1.natDegree = ∑ i ∈ s, (f i).1.natDegree := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, MonicPoly.natDegree_mul, ih]

/-- Over a nontrivial semiring, every monic polynomial is nonzero. -/
@[scoped simp] theorem MonicPoly.ne_zero {Fq : Type*} [Semiring Fq] [Nontrivial Fq]
    (f : MonicPoly Fq) : f.1 ≠ 0 := f.2.ne_zero

/-- A monic polynomial equals `1` iff its natural degree is `0`. -/
theorem MonicPoly.eq_one_iff_natDegree_eq_zero {Fq : Type*} [Semiring Fq] (f : MonicPoly Fq) :
    f = 1 ↔ f.1.natDegree = 0 := by
  refine ⟨fun h ↦ by simp [h], fun h ↦ MonicPoly.ext ?_⟩
  rw [MonicPoly.coe_one, Polynomial.eq_C_of_natDegree_eq_zero h, ← h, ← Polynomial.leadingCoeff,
    f.2.leadingCoeff, map_one]

/-- Divisibility in `MonicPoly Fq` coincides with divisibility of underlying polynomials. -/
theorem MonicPoly.dvd_iff {Fq : Type*} [CommSemiring Fq] {g f : MonicPoly Fq} :
    g ∣ f ↔ g.1 ∣ f.1 :=
  ⟨fun ⟨h, hh⟩ ↦ ⟨h.1, congrArg Subtype.val hh⟩,
   fun ⟨h, hh⟩ ↦ ⟨⟨h, g.2.of_mul_monic_left (hh ▸ f.2)⟩, MonicPoly.ext hh⟩⟩

/-- The finite set of monic polynomials of exact natural degree `n` over a finite field `Fq`. -/
noncomputable def monicOfDeg (Fq : Type*) [Field Fq] [Finite Fq] (n : ℕ) :
    Finset (MonicPoly Fq) := by
  classical exact (Polynomial.monicPolysOfNatDegree Fq n).subtype (· ∈ Polynomial.monics Fq)

/-- Definitional unfolding of `monicOfDeg`. -/
theorem monicOfDeg_def (Fq : Type*) [Field Fq] [Finite Fq] (n : ℕ)
    [DecidablePred (· ∈ Polynomial.monics Fq)] :
    monicOfDeg Fq n =
      (Polynomial.monicPolysOfNatDegree Fq n).subtype (· ∈ Polynomial.monics Fq) := by
  unfold monicOfDeg; convert rfl

/-- Membership in `monicOfDeg Fq n` characterizes monic polynomials of degree `n`. -/
@[simp, grind =] theorem mem_monicOfDeg {Fq : Type*} [Field Fq] [Finite Fq] {n : ℕ}
    {f : MonicPoly Fq} : f ∈ monicOfDeg Fq n ↔ f.1.natDegree = n := by
  classical
  rw [monicOfDeg, Finset.mem_subtype, Polynomial.mem_monicPolysOfNatDegree,
    and_iff_right (Polynomial.mem_monics.mp f.2)]

/-- Mapping `Subtype.val` over `monicOfDeg Fq n` recovers `monicPolysOfNatDegree Fq n`. -/
theorem image_val_monicOfDeg (Fq : Type*) [Field Fq] [Finite Fq] [DecidableEq Fq] (n : ℕ) :
    (monicOfDeg Fq n).image Subtype.val = Polynomial.monicPolysOfNatDegree Fq n := by
  ext g
  simp only [Finset.mem_image, mem_monicOfDeg, Subtype.exists, Polynomial.mem_monicPolysOfNatDegree]
  exact ⟨fun ⟨_, hg, hdeg, rfl⟩ ↦ ⟨hg, hdeg⟩, fun ⟨hgm, hdeg⟩ ↦ ⟨g, hgm, hdeg, rfl⟩⟩

/-- There are `Nat.card Fq ^ n` monic polynomials of natural degree `n` over `Fq`. -/
@[simp, grind =] theorem card_monicOfDeg (Fq : Type*) [Field Fq] [Finite Fq] (n : ℕ) :
    (monicOfDeg Fq n).card = Nat.card Fq ^ n := by
  classical
  rw [← Polynomial.card_monicPolysOfNatDegree (F := Fq) n, ← image_val_monicOfDeg Fq n,
    Finset.card_image_of_injective _ Subtype.val_injective]

/-- For every degree `n`, `monicOfDeg Fq n` is nonempty. -/
theorem monicOfDeg_nonempty (Fq : Type*) [Field Fq] [Finite Fq] (n : ℕ) :
    (monicOfDeg Fq n).Nonempty :=
  Finset.card_pos.mp (by rw [card_monicOfDeg]; exact pow_pos Nat.card_pos n)

/-- The only monic polynomial of degree `0` is `1`. -/
@[simp, grind =] theorem monicOfDeg_zero (Fq : Type*) [Field Fq] [Finite Fq] :
    monicOfDeg Fq 0 = {1} := by
  ext f; rw [mem_monicOfDeg, Finset.mem_singleton, MonicPoly.eq_one_iff_natDegree_eq_zero]

end MonicPoly

/-! ### 2. Extended Factorization Types -/

section ExtFactType

/-- An extended factorization type: a finite multiset of pairs `(d_i, e_i)` with `1 ≤ d_i, e_i`. -/
@[ext] structure ExtFactType where
  /-- The multiset of degree-multiplicity pairs `(d_i, e_i)`. -/
  entries : Multiset (ℕ × ℕ)
  /-- Every degree and multiplicity is at least `1`. -/
  pos : ∀ p ∈ entries, 1 ≤ p.1 ∧ 1 ≤ p.2
  deriving DecidableEq

namespace ExtFactType

/-- The empty extended factorization type. -/
@[expose] def empty : ExtFactType where
  entries := 0
  pos _ hp := False.elim (Multiset.notMem_zero _ hp)

instance : Zero ExtFactType := ⟨empty⟩

instance : Add ExtFactType where
  add ω₁ ω₂ :=
    { entries := ω₁.entries + ω₂.entries
      pos := fun p hp ↦ (Multiset.mem_add.mp hp).elim (ω₁.pos p) (ω₂.pos p) }

instance : AddCommMonoid ExtFactType where
  nsmul n ω := Nat.rec empty (fun _ acc ↦ ω + acc) n
  add_assoc ω₁ ω₂ ω₃ := ExtFactType.ext (add_assoc ω₁.entries ω₂.entries ω₃.entries)
  zero_add ω := ExtFactType.ext (Multiset.zero_add ω.entries)
  add_zero ω := ExtFactType.ext (Multiset.add_zero ω.entries)
  add_comm ω₁ ω₂ := ExtFactType.ext (add_comm ω₁.entries ω₂.entries)
  nsmul_zero _ := rfl
  nsmul_succ _ _ := ExtFactType.ext (add_comm _ _)

instance : Inhabited ExtFactType := ⟨empty⟩

/-- The zero extended factorization type has empty entries. -/
@[simp, grind =] theorem entries_zero : (0 : ExtFactType).entries = 0 := rfl

/-- Addition of extended factorization types adds their entry multisets. -/
@[simp, grind =] theorem entries_add (ω₁ ω₂ : ExtFactType) :
    (ω₁ + ω₂).entries = ω₁.entries + ω₂.entries := rfl

/-- Every entry in an extended factorization type has positive first coordinate. -/
theorem fst_pos {ω : ExtFactType} {p : ℕ × ℕ} (hp : p ∈ ω.entries) : 1 ≤ p.1 := (ω.pos p hp).1

/-- Every entry in an extended factorization type has positive second coordinate. -/
theorem snd_pos {ω : ExtFactType} {p : ℕ × ℕ} (hp : p ∈ ω.entries) : 1 ≤ p.2 := (ω.pos p hp).2

/-- The total size `∑ d_i * e_i` of an extended factorization type. -/
def size (ω : ExtFactType) : ℕ := (ω.entries.map fun p ↦ p.1 * p.2).sum

/-- Definitional unfolding of `ExtFactType.size`. -/
theorem size_def (ω : ExtFactType) : ω.size = (ω.entries.map fun p ↦ p.1 * p.2).sum := by
  unfold size; rfl

/-- The empty extended factorization type has size `0`. -/
@[simp, grind =] theorem size_zero : (0 : ExtFactType).size = 0 := by simp [size_def]

/-- Size is additive under multiset sum of extended factorization types. -/
@[simp, grind =] theorem size_add (ω₁ ω₂ : ExtFactType) :
    (ω₁ + ω₂).size = ω₁.size + ω₂.size := by simp [size_def, Multiset.map_add, Multiset.sum_add]

/-- Size commutes with finite sums of extended factorization types. -/
theorem size_sum {ι : Type*} (s : Finset ι) (f : ι → ExtFactType) :
    (∑ i ∈ s, f i).size = ∑ i ∈ s, (f i).size := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, size_add, ih]

/-- The length (number of prime-power entries) of an extended factorization type. -/
def length (ω : ExtFactType) : ℕ := ω.entries.card

/-- Definitional unfolding of `ExtFactType.length`. -/
theorem length_def (ω : ExtFactType) : ω.length = ω.entries.card := by unfold length; rfl

/-- The empty extended factorization type has length `0`. -/
@[simp, grind =] theorem length_zero : (0 : ExtFactType).length = 0 := by simp [length_def]

/-- Length is additive under multiset sum of extended factorization types. -/
@[simp, grind =] theorem length_add (ω₁ ω₂ : ExtFactType) :
    (ω₁ + ω₂).length = ω₁.length + ω₂.length := by simp [length_def]

private theorem card_le_sum_mul_of_pos : ∀ (s : Multiset (ℕ × ℕ)),
    (∀ p ∈ s, 1 ≤ p.1 ∧ 1 ≤ p.2) → s.card ≤ (s.map fun p ↦ p.1 * p.2).sum := by
  intro s hs; induction s using Multiset.induction_on with
  | empty => simp
  | @cons p s ih =>
    have hp := hs p (Multiset.mem_cons_self p s)
    have h12 : 1 ≤ p.1 * p.2 := Nat.mul_pos hp.1 hp.2
    have ih' := ih fun q hq ↦ hs q (Multiset.mem_cons_of_mem hq)
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]; omega

/-- Every entry contributes at least `1` to `size`, so `length ≤ size`. -/
theorem length_le_size (ω : ExtFactType) : ω.length ≤ ω.size := by
  rw [length_def, size_def]; exact card_le_sum_mul_of_pos ω.entries ω.pos

/-- Every entry's first coordinate is bounded by `ω.size`. -/
theorem fst_le_size {ω : ExtFactType} {p : ℕ × ℕ} (hp : p ∈ ω.entries) : p.1 ≤ ω.size :=
  (Nat.le_mul_of_pos_right p.1 (snd_pos hp)).trans
    (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun q : ℕ × ℕ ↦ q.1 * q.2) hp))

/-- Every entry's second coordinate is bounded by `ω.size`. -/
theorem snd_le_size {ω : ExtFactType} {p : ℕ × ℕ} (hp : p ∈ ω.entries) : p.2 ≤ ω.size :=
  (Nat.le_mul_of_pos_left p.2 (fst_pos hp)).trans
    (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun q : ℕ × ℕ ↦ q.1 * q.2) hp))

/-- The degree-`d` slice of `ω`, retaining pairs `(d_i, e_i)` with `d_i = d`. -/
def slice (ω : ExtFactType) (d : ℕ) : ExtFactType where
  entries := ω.entries.filter fun p ↦ p.1 = d
  pos p hp := ω.pos p (Multiset.mem_of_mem_filter hp)

/-- Definitional unfolding of `ExtFactType.slice`. -/
theorem slice_def (ω : ExtFactType) (d : ℕ) :
    (ω.slice d).entries = ω.entries.filter fun p ↦ p.1 = d := by unfold slice; rfl

/-- Membership in `entries` of a slice. -/
@[simp, grind =] theorem entries_slice (ω : ExtFactType) (d : ℕ) :
    (ω.slice d).entries = ω.entries.filter fun p ↦ p.1 = d := slice_def ω d

/-- Slicing `0` gives `0`. -/
@[simp, grind =] theorem slice_zero (d : ℕ) : (0 : ExtFactType).slice d = 0 := by ext; simp

/-- Slicing commutes with addition. -/
theorem slice_add (ω₁ ω₂ : ExtFactType) (d : ℕ) :
    (ω₁ + ω₂).slice d = ω₁.slice d + ω₂.slice d := by ext; simp [Multiset.filter_add]

/-- Every entry of `ω.slice d` has first coordinate `d`. -/
theorem fst_eq_of_mem_slice {ω : ExtFactType} {d : ℕ} {p : ℕ × ℕ} (hp : p ∈ (ω.slice d).entries) :
    p.1 = d := by have hp' := hp; rw [entries_slice] at hp'; exact (Multiset.mem_filter.mp hp').2

/-- The degree-`0` slice is always empty. -/
@[simp, grind =] theorem slice_apply_zero (ω : ExtFactType) : ω.slice 0 = 0 := by
  apply ExtFactType.ext; rw [entries_slice, entries_zero, Multiset.filter_eq_nil]
  intro p hp h0; have := fst_pos hp; omega

/-- Slices at degrees larger than `ω.size` are empty. -/
theorem slice_eq_zero_of_size_lt {ω : ExtFactType} {d : ℕ} (hd : ω.size < d) : ω.slice d = 0 := by
  apply ExtFactType.ext; rw [entries_slice, entries_zero, Multiset.filter_eq_nil]
  intro p hp h1; have := fst_le_size hp; omega

private theorem sum_filter_Icc_entries (s : Multiset (ℕ × ℕ)) (I : Finset ℕ)
    (hs : ∀ p ∈ s, p.1 ∈ I) : ∑ d ∈ I, s.filter (fun p ↦ p.1 = d) = s := by
  classical induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have haI : a.1 ∈ I := hs a (Multiset.mem_cons_self a s)
    have hsplit : ∀ d ∈ I, (a ::ₘ s).filter (fun p ↦ p.1 = d) =
        (if a.1 = d then {a} else 0) + s.filter (fun p ↦ p.1 = d) := fun d _ ↦ by
      by_cases h : a.1 = d <;> simp [h, Multiset.singleton_add]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
      ih fun p hp ↦ hs p (Multiset.mem_cons_of_mem hp)]
    have hdelta : ∑ d ∈ I, (if a.1 = d then ({a} : Multiset (ℕ × ℕ)) else 0) = {a} := by
      rw [Finset.sum_eq_single a.1 (fun d _ hne ↦ by simp [hne.symm]) (fun h ↦ (h haI).elim)]; simp
    rw [hdelta, Multiset.singleton_add]

/-- Every extended factorization type of size `≤ n` decomposes as the sum of its slices over
`1 ≤ d ≤ n`. -/
theorem sum_slice_of_size_le {ω : ExtFactType} {n : ℕ} (hn : ω.size ≤ n) :
    ∑ d ∈ Finset.Icc 1 n, ω.slice d = ω := by
  apply ExtFactType.ext
  have hentries : ∀ I : Finset ℕ,
      (∑ d ∈ I, ω.slice d).entries = ∑ d ∈ I, (ω.slice d).entries := fun I ↦ by
    classical induction I using Finset.induction_on with
    | empty => simp
    | @insert a I ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, entries_add, ih]
  rw [hentries]
  exact sum_filter_Icc_entries ω.entries (Finset.Icc 1 n) fun p hp ↦
    Finset.mem_Icc.mpr ⟨fst_pos hp, (fst_le_size hp).trans hn⟩

/-- The size of `ω` equals the sum of sizes of its degree slices over `1 ≤ d ≤ n`. -/
theorem size_eq_sum_slice {ω : ExtFactType} {n : ℕ} (hn : ω.size ≤ n) :
    ω.size = ∑ d ∈ Finset.Icc 1 n, (ω.slice d).size := by
  conv_lhs => rw [← sum_slice_of_size_le hn, size_sum]

end ExtFactType

/-- The extended factorization type supported in degree `d` associated to a partition `lam` of
`m`: `{(d, λ_1), ..., (d, λ_k)}`. -/
def factTypeOfPartition {m : ℕ} (lam : Nat.Partition m) (d : ℕ) (hd : 1 ≤ d) : ExtFactType where
  entries := lam.parts.map fun e ↦ (d, e)
  pos p hp := by obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hp; exact ⟨hd, lam.parts_pos he⟩

/-- Definitional unfolding of `factTypeOfPartition`. -/
theorem factTypeOfPartition_def {m : ℕ} (lam : Nat.Partition m) (d : ℕ) (hd : 1 ≤ d) :
    (factTypeOfPartition lam d hd).entries = lam.parts.map fun e ↦ (d, e) := by
  unfold factTypeOfPartition; rfl

/-- The entry multiset of `factTypeOfPartition`. -/
@[simp, grind =] theorem entries_factTypeOfPartition {m : ℕ} (lam : Nat.Partition m) (d : ℕ)
    (hd : 1 ≤ d) : (factTypeOfPartition lam d hd).entries = lam.parts.map fun e ↦ (d, e) :=
  factTypeOfPartition_def lam d hd

/-- The size of `factTypeOfPartition lam d hd` equals `d * m`. -/
@[simp, grind =] theorem size_factTypeOfPartition {m : ℕ} (lam : Nat.Partition m) (d : ℕ)
    (hd : 1 ≤ d) : (factTypeOfPartition lam d hd).size = d * m := by
  rw [ExtFactType.size_def, entries_factTypeOfPartition, Multiset.map_map]
  change (lam.parts.map fun e ↦ d * e).sum = d * m
  rw [Multiset.sum_map_mul_left, Multiset.map_id', lam.parts_sum]

/-- The length of `factTypeOfPartition lam d hd` equals the number of parts of `lam`. -/
@[simp, grind =] theorem length_factTypeOfPartition {m : ℕ} (lam : Nat.Partition m) (d : ℕ)
    (hd : 1 ≤ d) : (factTypeOfPartition lam d hd).length = lam.parts.card := by
  simp [ExtFactType.length_def]

/-- `factTypeOfPartition` is injective in `lam` for fixed `m` and `d`. -/
theorem factTypeOfPartition_injective {m : ℕ} (d : ℕ) (hd : 1 ≤ d) :
    Function.Injective (fun lam : Nat.Partition m ↦ factTypeOfPartition lam d hd) := by
  intro lam₁ lam₂ h
  have hent := congrArg (Multiset.map Prod.snd ∘ ExtFactType.entries) h
  simp only [Function.comp_apply, entries_factTypeOfPartition, Multiset.map_map,
    Multiset.map_id'] at hent
  exact Nat.Partition.ext hent

/-- Equality of `factTypeOfPartition` across sizes forces identical sizes and partitions. -/
theorem factTypeOfPartition_eq_iff {m₁ m₂ : ℕ} {lam₁ : Nat.Partition m₁}
    {lam₂ : Nat.Partition m₂} {d : ℕ} (hd : 1 ≤ d) :
    factTypeOfPartition lam₁ d hd = factTypeOfPartition lam₂ d hd ↔
      (⟨m₁, lam₁⟩ : Σ m, Nat.Partition m) = ⟨m₂, lam₂⟩ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by cases h; rfl⟩
  have hs := congrArg ExtFactType.size h; simp only [size_factTypeOfPartition] at hs
  obtain rfl : m₁ = m₂ := Nat.eq_of_mul_eq_mul_left hd hs
  exact congrArg (Sigma.mk m₁) (factTypeOfPartition_injective d hd h)

/-- Every extended factorization type supported in degree `d` arises from a unique partition. -/
theorem existsUnique_partition_of_fst_eq {d : ℕ} (hd : 1 ≤ d) {ω : ExtFactType}
    (hω : ∀ p ∈ ω.entries, p.1 = d) :
    ∃! p : Σ m : ℕ, Nat.Partition m, factTypeOfPartition p.2 d hd = ω := by
  let parts : Multiset ℕ := ω.entries.map Prod.snd
  let lam : Nat.Partition parts.sum :=
    { parts := parts
      parts_pos := fun {i} hi ↦ by obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hi; exact ω.snd_pos hq
      parts_sum := rfl }
  have heq : factTypeOfPartition lam d hd = ω := by
    apply ExtFactType.ext; rw [entries_factTypeOfPartition]
    change (ω.entries.map Prod.snd).map (fun e ↦ (d, e)) = ω.entries; rw [Multiset.map_map]
    exact (Multiset.map_congr rfl (fun p hp ↦ Prod.ext (hω p hp).symm rfl) :
      ω.entries.map ((fun e ↦ (d, e)) ∘ Prod.snd) = ω.entries.map id).trans
      (Multiset.map_id' ω.entries)
  exact ⟨⟨parts.sum, lam⟩, heq, fun ⟨m', lam'⟩ h' ↦
    (factTypeOfPartition_eq_iff hd).mp (h'.trans heq.symm)⟩

/-- Finiteness of the set of extended factorization types of exact size `n`. -/
theorem finite_extFactTypesOfSize (n : ℕ) : {ω : ExtFactType | ω.size = n}.Finite := by
  let S : Finset (ℕ × ℕ) := Finset.Icc 1 n ×ˢ Finset.Icc 1 n
  let F : (Σ k : Finset.Iic n, Fin k.1 → ↥S) → Multiset (ℕ × ℕ) :=
    fun ⟨_, f⟩ ↦ ↑(List.ofFn fun i ↦ (f i).1)
  refine ((Set.finite_range F).preimage (fun a _ b _ h ↦ ExtFactType.ext h)).subset ?_
  intro ω (hω : ω.size = n)
  have hmem : ∀ p ∈ ω.entries, p ∈ S := fun p hp ↦ Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨ω.fst_pos hp, (ω.fst_le_size hp).trans_eq hω⟩,
     Finset.mem_Icc.mpr ⟨ω.snd_pos hp, (ω.snd_le_size hp).trans_eq hω⟩⟩
  obtain ⟨l, hl⟩ := Quotient.exists_rep ω.entries
  have hl' : (↑l : Multiset (ℕ × ℕ)) = ω.entries := hl
  have hlen : l.length = ω.entries.card := by rw [← hl', Multiset.coe_card]
  have hmem_l : ∀ j : Fin l.length, l[j.1] ∈ S := fun j ↦
    hmem _ (by rw [← hl', Multiset.mem_coe]; exact List.getElem_mem _)
  let g : Fin ω.entries.card → ↥S := fun i ↦
    ⟨l[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm), hmem_l ⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen.symm⟩⟩
  refine ⟨⟨⟨ω.entries.card, Finset.mem_Iic.mpr (ω.length_le_size.trans_eq hω)⟩, g⟩, ?_⟩
  change (↑(List.ofFn fun i ↦ (g i).1) : Multiset (ℕ × ℕ)) = ω.entries
  rw [show List.ofFn (fun i ↦ (g i).1) = l from
    List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp [g]]
  exact hl'

/-- The finite set of all extended factorization types of exact size `n`. -/
noncomputable def extFactTypesOfSize (n : ℕ) : Finset ExtFactType := by
  classical exact (finite_extFactTypesOfSize n).toFinset

/-- Definitional unfolding of `extFactTypesOfSize`. -/
theorem extFactTypesOfSize_def (n : ℕ) :
    extFactTypesOfSize n = (finite_extFactTypesOfSize n).toFinset := by
  classical unfold extFactTypesOfSize; convert rfl

/-- An extended factorization type belongs to `extFactTypesOfSize n` iff its size is `n`. -/
@[simp, grind =] theorem mem_extFactTypesOfSize {n : ℕ} {ω : ExtFactType} :
    ω ∈ extFactTypesOfSize n ↔ ω.size = n := by
  classical rw [extFactTypesOfSize, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- The only extended factorization type of size `0` is `0`. -/
@[simp, grind =] theorem extFactTypesOfSize_zero : extFactTypesOfSize 0 = {0} := by
  ext ω; rw [mem_extFactTypesOfSize, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  exact ExtFactType.ext ((Multiset.card_eq_zero.mp (Nat.le_zero.mp (h ▸ ω.length_le_size))).trans
    ExtFactType.entries_zero.symm)

end ExtFactType

/-! ### 3. Polynomial Factorization Types and Degree-Wise Decomposition -/

section PolyFactType

open UniqueFactorizationMonoid

/-- The extended factorization type of a monic polynomial `f` over a field `Fq`. -/
noncomputable def polyFactType {Fq : Type*} [Field Fq] (f : MonicPoly Fq) : ExtFactType := by
  classical
  let s := normalizedFactors f.1
  exact
    { entries := s.toFinset.val.map fun P ↦ (P.natDegree, s.count P)
      pos := fun p hp ↦ by
        obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hp
        have hPm : P ∈ s := Multiset.mem_toFinset.mp hP
        have ⟨hPi, _, _⟩ := (Polynomial.mem_normalizedFactors_iff f.2.ne_zero).mp hPm
        exact ⟨hPi.natDegree_pos, Multiset.count_pos.mpr hPm⟩ }

/-- Definitional unfolding of `polyFactType`. -/
theorem polyFactType_def {Fq : Type*} [Field Fq] [DecidableEq Fq] (f : MonicPoly Fq) :
    (polyFactType f).entries =
      (normalizedFactors f.1).toFinset.val.map fun P ↦
        (P.natDegree, (normalizedFactors f.1).count P) := by
  unfold polyFactType; dsimp only; convert rfl

theorem prod_normalizedFactors_monic {Fq : Type*} [Field Fq] [DecidableEq Fq]
    (f : MonicPoly Fq) : (normalizedFactors f.1).prod = f.1 := by
  have h := Polynomial.leadingCoeff_mul_prod_normalizedFactors f.1
  rwa [f.2.leadingCoeff, map_one, one_mul] at h

private theorem normalizedFactors_finset_prod_pow {Fq : Type*} [Field Fq] [DecidableEq Fq]
    {ι : Type*} (S : Finset ι) (p : ι → Fq[X]) (hp_m : ∀ i ∈ S, (p i).Monic)
    (hp_i : ∀ i ∈ S, Irreducible (p i)) (e : ι → ℕ) :
    normalizedFactors (∏ i ∈ S, p i ^ e i) = ∑ i ∈ S, Multiset.replicate (e i) (p i) := by
  classical induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hiS ih =>
    have hpi := hp_i i (Finset.mem_insert_self i S)
    have hpm := hp_m i (Finset.mem_insert_self i S)
    have hne2 : ∏ j ∈ S, p j ^ e j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦
      pow_ne_zero _ (hp_i j (Finset.mem_insert_of_mem hj)).ne_zero
    rw [Finset.prod_insert hiS, Finset.sum_insert hiS,
      normalizedFactors_mul (pow_ne_zero _ hpi.ne_zero) hne2,
      ih (fun j hj ↦ hp_m j (Finset.mem_insert_of_mem hj))
         (fun j hj ↦ hp_i j (Finset.mem_insert_of_mem hj)),
      normalizedFactors_pow, normalizedFactors_irreducible hpi, hpm.normalize_eq_self,
      Multiset.nsmul_singleton]

private theorem count_normalizedFactors_subtype_prod_pow {Fq : Type*} [Field Fq] [DecidableEq Fq]
    (S : Finset Fq[X]) (hSm : ∀ P ∈ S, P.Monic) (hSi : ∀ P ∈ S, Irreducible P)
    (e : ↥S → ℕ) (P : ↥S) :
    (normalizedFactors (∏ Q : ↥S, (Q : Fq[X]) ^ e Q)).count (P : Fq[X]) = e P := by
  rw [normalizedFactors_finset_prod_pow Finset.univ (fun Q : ↥S ↦ (Q : Fq[X]))
    (fun Q _ ↦ hSm Q.1 Q.2) (fun Q _ ↦ hSi Q.1 Q.2) e, Multiset.count_sum']
  have hterm : ∀ Q : ↥S,
      (Multiset.replicate (e Q) (Q : Fq[X])).count (P : Fq[X]) = if Q = P then e P else 0 :=
    fun Q ↦ by
      split_ifs with hQP
      · subst hQP; simp
      · rw [Multiset.count_replicate]; split_ifs with h
        · exact (hQP (Subtype.ext h)).elim
        · rfl
  simp [hterm]

/-- The size of `polyFactType f` equals the natural degree of `f`. -/
@[simp, grind =] theorem size_polyFactType {Fq : Type*} [Field Fq] (f : MonicPoly Fq) :
    (polyFactType f).size = f.1.natDegree := by
  classical
  rw [ExtFactType.size_def, polyFactType_def, Multiset.map_map]
  change ((normalizedFactors f.1).toFinset.val.map
    fun P ↦ P.natDegree * (normalizedFactors f.1).count P).sum = f.1.natDegree
  have hsum : ((normalizedFactors f.1).toFinset.val.map
      fun P ↦ P.natDegree * (normalizedFactors f.1).count P).sum =
      ((normalizedFactors f.1).map Polynomial.natDegree).sum := by
    rw [← Finset.sum_eq_multiset_sum,
      Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm, ← smul_eq_mul],
      ← Finset.sum_multiset_map_count]
  rw [hsum, Polynomial.sum_natDegree_normalizedFactors]

/-- The extended factorization type of `1 : MonicPoly Fq` is `0`. -/
@[simp, grind =] theorem polyFactType_one {Fq : Type*} [Field Fq] :
    polyFactType (1 : MonicPoly Fq) = 0 := by classical ext; simp [polyFactType_def]

/-- A monic irreducible prime power `P ^ e` (`e ≥ 1`) has extended factorization type
`{(deg P, e)}`. -/
theorem polyFactType_pow_irreducible {Fq : Type*} [Field Fq] {P : Fq[X]} (hPm : P.Monic)
    (hPi : Irreducible P) {e : ℕ} (he : 1 ≤ e) :
    (polyFactType ⟨P ^ e, hPm.pow e⟩).entries = {(P.natDegree, e)} := by
  classical
  have he0 : e ≠ 0 := by omega
  have hnf : normalizedFactors (P ^ e) = Multiset.replicate e P := by
    rw [normalizedFactors_pow, normalizedFactors_irreducible hPi, hPm.normalize_eq_self,
      Multiset.nsmul_singleton]
  have htoFinset : (normalizedFactors (P ^ e)).toFinset = {P} := by ext Q; simp [hnf, he0]
  rw [polyFactType_def, htoFinset, Finset.singleton_val, Multiset.map_singleton, hnf,
    Multiset.count_replicate_self]

/-- Coprime multiplicativity: `polyFactType (f * g) = polyFactType f + polyFactType g`. -/
theorem polyFactType_mul_of_isCoprime {Fq : Type*} [Field Fq] {f g : MonicPoly Fq}
    (hfg : IsCoprime f.1 g.1) : polyFactType (f * g) = polyFactType f + polyFactType g := by
  classical
  ext1; rw [ExtFactType.entries_add, polyFactType_def, polyFactType_def, polyFactType_def]
  set sf := normalizedFactors f.1; set sg := normalizedFactors g.1
  have hmul : normalizedFactors (f * g).1 = sf + sg :=
    MonicPoly.coe_mul f g ▸ normalizedFactors_mul f.2.ne_zero g.2.ne_zero
  have hdisj : Disjoint sf.toFinset sg.toFinset := Finset.disjoint_left.mpr fun P hPf hPg ↦ by
    have hPf' := (Polynomial.mem_normalizedFactors_iff f.2.ne_zero).mp
      (Multiset.mem_toFinset.mp hPf)
    have hPg' := (Polynomial.mem_normalizedFactors_iff g.2.ne_zero).mp
      (Multiset.mem_toFinset.mp hPg)
    exact hPf'.1.not_isUnit (hfg.isUnit_of_dvd' hPf'.2.2 hPg'.2.2)
  have hval : (sf + sg).toFinset.val = sf.toFinset.val + sg.toFinset.val := by
    rw [Multiset.toFinset_add]
    exact (Multiset.Nodup.ext (Finset.nodup _) (Multiset.nodup_add.mpr
      ⟨Finset.nodup _, Finset.nodup _, Finset.disjoint_val.mpr hdisj⟩)).mpr fun P ↦ by simp
  rw [hmul, hval, Multiset.map_add]; congr 1
  · refine Multiset.map_congr rfl fun P hP ↦ ?_
    have hnot : P ∉ sg := fun h ↦
      Finset.disjoint_left.mp hdisj (Finset.mem_val.mp hP) (Multiset.mem_toFinset.mpr h)
    simp [Multiset.count_add, Multiset.count_eq_zero.mpr hnot]
  · refine Multiset.map_congr rfl fun P hP ↦ ?_
    have hnot : P ∉ sf := fun h ↦
      Finset.disjoint_right.mp hdisj (Finset.mem_val.mp hP) (Multiset.mem_toFinset.mpr h)
    simp [Multiset.count_add, Multiset.count_eq_zero.mpr hnot]

/-- Coprime multiplicativity for finite products of pairwise coprime monic polynomials. -/
theorem polyFactType_prod_of_pairwise_coprime {Fq : Type*} [Field Fq] {ι : Type*} (s : Finset ι)
    (g : ι → MonicPoly Fq) (hcop : (s : Set ι).Pairwise fun i j ↦ IsCoprime (g i).1 (g j).1) :
    polyFactType (∏ i ∈ s, g i) = ∑ i ∈ s, polyFactType (g i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcop_a : IsCoprime (g a).1 (∏ i ∈ s, g i).1 := by
      rw [MonicPoly.coe_prod]
      exact IsCoprime.prod_right fun i hi ↦ hcop (Finset.mem_insert_self a s)
        (Finset.mem_insert_of_mem hi) (ne_of_mem_of_not_mem hi ha).symm
    rw [Finset.prod_insert ha, Finset.sum_insert ha, polyFactType_mul_of_isCoprime hcop_a,
      ih (hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))]

/-- The degree-`d` part of `f`: product of its normalized irreducible factors of degree `d`. -/
noncomputable def polyDegreePart {Fq : Type*} [Field Fq] (f : MonicPoly Fq) (d : ℕ) :
    MonicPoly Fq := by
  classical
  refine ⟨((normalizedFactors f.1).filter fun P ↦ P.natDegree = d).prod, ?_⟩
  simpa using Polynomial.monic_multiset_prod_of_monic _ id fun P hP ↦
    ((Polynomial.mem_normalizedFactors_iff f.2.ne_zero).mp (Multiset.mem_of_mem_filter hP)).2.1

/-- Definitional unfolding of `polyDegreePart`. -/
theorem polyDegreePart_def {Fq : Type*} [Field Fq] [DecidableEq Fq] (f : MonicPoly Fq) (d : ℕ) :
    (polyDegreePart f d).1 = ((normalizedFactors f.1).filter fun P ↦ P.natDegree = d).prod := by
  unfold polyDegreePart; dsimp only; convert rfl

private theorem prod_filter_Icc_factors {Fq : Type*} [Field Fq] (s : Multiset Fq[X])
    (I : Finset ℕ) (hs : ∀ P ∈ s, P.natDegree ∈ I) :
    ∏ d ∈ I, (s.filter fun P ↦ P.natDegree = d).prod = s.prod := by
  classical induction s using Multiset.induction_on with
  | empty => simp
  | @cons P s ih =>
    have hPI : P.natDegree ∈ I := hs P (Multiset.mem_cons_self P s)
    have hsplit : ∀ d ∈ I, ((P ::ₘ s).filter fun Q ↦ Q.natDegree = d).prod =
        (if P.natDegree = d then P else 1) * (s.filter fun Q ↦ Q.natDegree = d).prod := by
      intro d _; by_cases h : P.natDegree = d <;> simp [h]
    rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib,
      ih fun Q hQ ↦ hs Q (Multiset.mem_cons_of_mem hQ),
      Finset.prod_eq_single P.natDegree (fun d _ hne ↦ by simp [hne.symm])
        (fun h ↦ (h hPI).elim)]
    simp [Multiset.prod_cons]

/-- Every monic polynomial of degree `≤ n` decomposes as `∏ d ∈ Icc 1 n, polyDegreePart f d`. -/
theorem prod_polyDegreePart_eq_of_natDegree_le {Fq : Type*} [Field Fq] (f : MonicPoly Fq) {n : ℕ}
    (hn : f.1.natDegree ≤ n) : ∏ d ∈ Finset.Icc 1 n, polyDegreePart f d = f := by
  classical
  apply MonicPoly.ext; rw [MonicPoly.coe_prod]; simp_rw [polyDegreePart_def]
  rw [prod_filter_Icc_factors, prod_normalizedFactors_monic]
  intro P hP; obtain ⟨hPi, _, hPdvd⟩ := (Polynomial.mem_normalizedFactors_iff f.2.ne_zero).mp hP
  exact Finset.mem_Icc.mpr ⟨hPi.natDegree_pos,
    (Polynomial.natDegree_le_of_dvd hPdvd f.2.ne_zero).trans hn⟩

/-- Every monic polynomial equals the product of its degree-`d` parts for `1 ≤ d ≤ deg f`. -/
theorem prod_polyDegreePart_eq {Fq : Type*} [Field Fq] (f : MonicPoly Fq) :
    ∏ d ∈ Finset.Icc 1 f.1.natDegree, polyDegreePart f d = f :=
  prod_polyDegreePart_eq_of_natDegree_le f le_rfl

/-- Every irreducible factor dividing `polyDegreePart f d` has degree `d` and divides `f`. -/
theorem irreducible_dvd_polyDegreePart {Fq : Type*} [Field Fq] {f : MonicPoly Fq} {d : ℕ}
    {P : Fq[X]} (hPi : Irreducible P) (hPdvd : P ∣ (polyDegreePart f d).1) :
    P.natDegree = d ∧ P ∣ f.1 := by
  classical
  rw [polyDegreePart_def] at hPdvd
  obtain ⟨Q, hQ, hPQ⟩ := hPi.prime.exists_mem_multiset_dvd hPdvd
  obtain ⟨hQi, _, hQdvd⟩ := (Polynomial.mem_normalizedFactors_iff f.2.ne_zero).mp
    (Multiset.mem_of_mem_filter hQ)
  exact ⟨(Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_eq_degree_of_associated
    (hPi.associated_of_dvd hQi hPQ))).trans (Multiset.mem_filter.mp hQ).2, hPQ.trans hQdvd⟩

/-- Distinct degree parts `polyDegreePart f d₁` and `polyDegreePart f d₂` are coprime. -/
theorem isCoprime_polyDegreePart {Fq : Type*} [Field Fq] (f : MonicPoly Fq) {d₁ d₂ : ℕ}
    (hne : d₁ ≠ d₂) : IsCoprime (polyDegreePart f d₁).1 (polyDegreePart f d₂).1 := by
  classical
  rw [← isRelPrime_iff_isCoprime]; intro P hP1 hP2; by_contra hnu
  obtain ⟨Q, hQi, hQP⟩ := WfDvdMonoid.exists_irreducible_factor hnu
    (fun h0 ↦ (polyDegreePart f d₁).ne_zero (zero_dvd_iff.mp (h0 ▸ hP1)))
  exact hne ((irreducible_dvd_polyDegreePart hQi (hQP.trans hP1)).1.symm.trans
    (irreducible_dvd_polyDegreePart hQi (hQP.trans hP2)).1)

/-- The factorization type of `polyDegreePart f d` is the degree-`d` slice of `polyFactType f`. -/
theorem polyFactType_polyDegreePart {Fq : Type*} [Field Fq] (f : MonicPoly Fq) (d : ℕ) :
    polyFactType (polyDegreePart f d) = (polyFactType f).slice d := by
  classical
  ext1; rw [ExtFactType.entries_slice, polyFactType_def, polyFactType_def]
  set s := normalizedFactors f.1; set sd := s.filter fun P ↦ P.natDegree = d
  have hnf_sd : normalizedFactors (polyDegreePart f d).1 = sd := by
    rw [polyDegreePart_def, normalizedFactors_prod_eq sd fun P hP ↦
      ((Polynomial.mem_normalizedFactors_iff f.2.ne_zero).mp (Multiset.mem_of_mem_filter hP)).1]
    exact (Multiset.map_congr rfl fun P hP ↦ ((Polynomial.mem_normalizedFactors_iff
      f.2.ne_zero).mp (Multiset.mem_of_mem_filter hP)).2.1.normalize_eq_self).trans sd.map_id'
  have htoFinset : sd.toFinset = s.toFinset.filter fun P ↦ P.natDegree = d := by ext P; simp [sd]
  rw [hnf_sd, htoFinset, Finset.filter_val, Multiset.filter_map]
  refine Multiset.map_congr rfl fun P hP ↦ ?_
  have hPd : P.natDegree = d := (Multiset.mem_filter.mp hP).2; simp [sd, hPd]

/-- The degree of `polyDegreePart f d` equals the size of `(polyFactType f).slice d`. -/
theorem natDegree_polyDegreePart {Fq : Type*} [Field Fq] (f : MonicPoly Fq) (d : ℕ) :
    (polyDegreePart f d).1.natDegree = ((polyFactType f).slice d).size := by
  rw [← size_polyFactType, polyFactType_polyDegreePart]

/-- `polyDegreePart f 0` is `1`. -/
@[simp, grind =] theorem polyDegreePart_zero {Fq : Type*} [Field Fq] (f : MonicPoly Fq) :
    polyDegreePart f 0 = 1 := by
  rw [MonicPoly.eq_one_iff_natDegree_eq_zero, natDegree_polyDegreePart,
    ExtFactType.slice_apply_zero, ExtFactType.size_zero]

/-- `polyDegreePart f d` is `1` when `f.1.natDegree < d`. -/
theorem polyDegreePart_eq_one_of_natDegree_lt {Fq : Type*} [Field Fq] {f : MonicPoly Fq} {d : ℕ}
    (hd : f.1.natDegree < d) : polyDegreePart f d = 1 := by
  rw [MonicPoly.eq_one_iff_natDegree_eq_zero, natDegree_polyDegreePart,
    ExtFactType.slice_eq_zero_of_size_lt (by simpa [size_polyFactType] using hd),
    ExtFactType.size_zero]

private theorem multiset_filter_sum {α ι : Type*} (p : α → Prop) [DecidablePred p]
    (I : Finset ι) (s : ι → Multiset α) : (∑ i ∈ I, s i).filter p = ∑ i ∈ I, (s i).filter p := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.filter_add, ih]

/-- Uniqueness of the degree-wise factorization of `f` into factors of pure prime degree `d`. -/
theorem eq_polyDegreePart_of_prod_eq {Fq : Type*} [Field Fq] {f : MonicPoly Fq} {n : ℕ}
    {g : ℕ → MonicPoly Fq} (hprod : f = ∏ d ∈ Finset.Icc 1 n, g d)
    (hdeg : ∀ d ∈ Finset.Icc 1 n, ∀ P : Fq[X], Irreducible P → P ∣ (g d).1 → P.natDegree = d)
    {d : ℕ} (hd : d ∈ Finset.Icc 1 n) : g d = polyDegreePart f d := by
  classical
  apply MonicPoly.ext; rw [polyDegreePart_def, hprod, MonicPoly.coe_prod]
  have hnf_prod : ∀ I : Finset ℕ,
      normalizedFactors (∏ i ∈ I, (g i).1) = ∑ i ∈ I, normalizedFactors (g i).1 := fun I ↦ by
    induction I using Finset.induction_on with
    | empty => simp
    | @insert a I ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, normalizedFactors_mul (g a).ne_zero
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (g i).ne_zero), ih]
  rw [hnf_prod, multiset_filter_sum]
  have hterm : ∀ i ∈ Finset.Icc 1 n,
      (normalizedFactors (g i).1).filter (fun P ↦ P.natDegree = d) =
        if i = d then normalizedFactors (g d).1 else 0 := fun i hi ↦ by
    split_ifs with heq
    · subst heq; rw [Multiset.filter_eq_self]; intro P hP
      exact hdeg i hi P ((Polynomial.mem_normalizedFactors_iff (g i).ne_zero).mp hP).1
        ((Polynomial.mem_normalizedFactors_iff (g i).ne_zero).mp hP).2.2
    · rw [Multiset.filter_eq_nil]; intro P hP hPd
      exact heq ((hdeg i hi P ((Polynomial.mem_normalizedFactors_iff (g i).ne_zero).mp hP).1
        ((Polynomial.mem_normalizedFactors_iff (g i).ne_zero).mp hP).2.2).symm.trans hPd)
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [hd, prod_normalizedFactors_monic]

/-- Characterization of `polyFactType f = ω` for `ω.size = n` via the degree-wise decomposition
`f = ∏ d ∈ Finset.Icc 1 n, g d` with `polyFactType (g d) = ω.slice d`. -/
theorem polyFactType_eq_iff_exists_prod {Fq : Type*} [Field Fq] {n : ℕ} {f : MonicPoly Fq}
    {ω : ExtFactType} (hω : ω.size = n) :
    polyFactType f = ω ↔
      ∃ g : ℕ → MonicPoly Fq, f = ∏ d ∈ Finset.Icc 1 n, g d ∧
        ∀ d ∈ Finset.Icc 1 n, polyFactType (g d) = ω.slice d := by
  constructor
  · intro hf
    exact ⟨polyDegreePart f, (prod_polyDegreePart_eq_of_natDegree_le f
      (by rw [← size_polyFactType, hf, hω])).symm,
      fun d _ ↦ by rw [polyFactType_polyDegreePart, hf]⟩
  · rintro ⟨g, rfl, hg⟩
    have hcop : ((Finset.Icc 1 n : Finset ℕ) : Set ℕ).Pairwise
        fun i j ↦ IsCoprime (g i).1 (g j).1 := by
      intro i hi j hj hij; rw [← isRelPrime_iff_isCoprime]; intro P hPi hPj; by_contra hnu
      obtain ⟨Q, hQi, hQP⟩ := WfDvdMonoid.exists_irreducible_factor hnu
        (fun h0 ↦ (g i).ne_zero (zero_dvd_iff.mp (h0 ▸ hPi)))
      have mem_deg : ∀ k ∈ Finset.Icc 1 n, Q ∣ (g k).1 → Q.natDegree = k := fun k hk hQk ↦ by
        classical
        let Q₀ : Fq[X] := normalize Q
        have hQ₀a : Associated Q Q₀ := (normalize_associated Q).symm
        have hQ₀mem : Q₀ ∈ normalizedFactors (g k).1 :=
          (Polynomial.mem_normalizedFactors_iff (g k).ne_zero).mpr ⟨hQ₀a.irreducible hQi,
            Polynomial.monic_normalize hQi.ne_zero, hQ₀a.dvd_iff_dvd_left.mp hQk⟩
        have hent : (Q₀.natDegree, (normalizedFactors (g k).1).count Q₀) ∈
            (polyFactType (g k)).entries := by
          rw [polyFactType_def]; exact Multiset.mem_map_of_mem _ (Multiset.mem_toFinset.mpr hQ₀mem)
        rw [hg k hk] at hent
        simpa [Q₀, Polynomial.natDegree_normalize] using ExtFactType.fst_eq_of_mem_slice hent
      exact hij ((mem_deg i hi (hQP.trans hPi)).symm.trans (mem_deg j hj (hQP.trans hPj)))
    rw [polyFactType_prod_of_pairwise_coprime _ _ hcop,
      Finset.sum_congr rfl fun d hd ↦ hg d hd, ExtFactType.sum_slice_of_size_le hω.le]

/-- Over a finite field `Fq`, monic polynomials with factorization type
`factTypeOfPartition lam d hd` biject with exponent maps on
`Polynomial.monicIrreduciblesFinset Fq d` whose nonzero values form `lam.parts`. -/
noncomputable def monicPolyFactTypePartitionEquiv {Fq : Type*} [Field Fq] [Finite Fq]
    {m : ℕ} (lam : Nat.Partition m) (d : ℕ) (hd : 1 ≤ d) :
    {g : MonicPoly Fq // polyFactType g = factTypeOfPartition lam d hd} ≃
      {e : Polynomial.monicIrreduciblesFinset Fq d → ℕ //
        (Finset.univ.val.map e).filter (· ≠ 0) = lam.parts} := by
  classical
  set Pfin := Polynomial.monicIrreduciblesFinset Fq d
  have hPfin_m : ∀ Q ∈ Pfin, Q.Monic := fun Q hQ ↦ (Polynomial.mem_monicIrreduciblesFinset.mp hQ).1
  have hPfin_i : ∀ Q ∈ Pfin, Irreducible Q :=
    fun Q hQ ↦ (Polynomial.mem_monicIrreduciblesFinset.mp hQ).2.1
  let toFun : {g : MonicPoly Fq // polyFactType g = factTypeOfPartition lam d hd} →
      {e : Pfin → ℕ // (Finset.univ.val.map e).filter (· ≠ 0) = lam.parts} := fun g ↦
    ⟨fun P ↦ (normalizedFactors g.1.1).count (P : Fq[X]), by
      set s := normalizedFactors g.1.1
      have hsub : ∀ Q ∈ s, Q ∈ Pfin := fun Q hQ ↦ by
        obtain ⟨hQi, hQm, _⟩ := (Polynomial.mem_normalizedFactors_iff g.1.ne_zero).mp hQ
        have hent : (Q.natDegree, s.count Q) ∈ (polyFactType g.1).entries := by
          rw [polyFactType_def]; exact Multiset.mem_map_of_mem _ (Multiset.mem_toFinset.mpr hQ)
        rw [g.2, entries_factTypeOfPartition] at hent
        obtain ⟨_, _, heq⟩ := Multiset.mem_map.mp hent
        exact Polynomial.mem_monicIrreduciblesFinset.mpr ⟨hQm, hQi, congrArg Prod.fst heq.symm⟩
      have hmap_sub : (Finset.univ.filter fun P : Pfin ↦ s.count (P : Fq[X]) ≠ 0).val.map
          Subtype.val = s.toFinset.val := by
        refine (Multiset.Nodup.ext ((Finset.nodup _).map Subtype.val_injective)
          (Finset.nodup _)).mpr fun Q ↦ ?_
        simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ,
          true_and, Multiset.mem_toFinset, Subtype.exists]
        exact ⟨fun ⟨_, _, hcnt, rfl⟩ ↦ Multiset.count_pos.mp (Nat.pos_of_ne_zero hcnt),
          fun hQ ↦ ⟨Q, hsub Q hQ, (Multiset.count_pos.mpr hQ).ne', rfl⟩⟩
      have hentries : (Finset.univ.val.map fun P : Pfin ↦ s.count (P : Fq[X])).filter (· ≠ 0) =
          s.toFinset.val.map fun Q ↦ s.count Q := by
        rw [Multiset.filter_map, ← hmap_sub, Multiset.map_map, Finset.filter_val]; rfl
      have hparts := congrArg (Multiset.map Prod.snd ∘ ExtFactType.entries) g.2
      simp only [Function.comp_apply, polyFactType_def, entries_factTypeOfPartition,
        Multiset.map_map, Multiset.map_id'] at hparts
      exact hentries.trans hparts⟩
  let invFun : {e : Pfin → ℕ // (Finset.univ.val.map e).filter (· ≠ 0) = lam.parts} →
      {g : MonicPoly Fq // polyFactType g = factTypeOfPartition lam d hd} := fun e ↦ by
    let f : Pfin → ℕ := e.1
    have he2 : (Finset.univ.val.map f).filter (· ≠ 0) = lam.parts := e.2
    refine ⟨⟨∏ P : Pfin, (P : Fq[X]) ^ f P,
      Polynomial.monic_prod_of_monic _ _ fun P _ ↦ (hPfin_m P.1 P.2).pow (f P)⟩, ?_⟩
    let g0 : Fq[X] := ∏ P : Pfin, (P : Fq[X]) ^ f P
    have hnf_g0 : normalizedFactors g0 = ∑ P : Pfin, Multiset.replicate (f P) (P : Fq[X]) :=
      normalizedFactors_finset_prod_pow Finset.univ (fun P : Pfin ↦ (P : Fq[X]))
        (fun P _ ↦ hPfin_m P.1 P.2) (fun P _ ↦ hPfin_i P.1 P.2) f
    have hcount : ∀ P : Pfin, (normalizedFactors g0).count (P : Fq[X]) = f P :=
      count_normalizedFactors_subtype_prod_pow Pfin hPfin_m hPfin_i f
    have htoFinset : (normalizedFactors g0).toFinset.val =
        (Finset.univ.filter fun P : Pfin ↦ f P ≠ 0).val.map Subtype.val := by
      refine (Multiset.Nodup.ext (Finset.nodup _)
        ((Finset.nodup _).map Subtype.val_injective)).mpr fun Q ↦ ?_
      simp only [Multiset.mem_toFinset, hnf_g0, Multiset.mem_sum, Finset.mem_univ,
        Multiset.mem_replicate, ne_eq, true_and, Multiset.mem_map, Finset.mem_val,
        Finset.mem_filter, Subtype.exists]
      constructor
      · rintro ⟨P, hP, hne, rfl⟩; exact ⟨Q, hP, hne, rfl⟩
      · rintro ⟨Q', hQ', hne, rfl⟩; exact ⟨Q', hQ', hne, rfl⟩
    apply ExtFactType.ext; rw [polyFactType_def, entries_factTypeOfPartition]
    rw [Multiset.filter_map] at he2; rw [← he2]
    change ((normalizedFactors g0).toFinset.val.map
      fun Q ↦ (Q.natDegree, (normalizedFactors g0).count Q)) = _
    rw [htoFinset, Multiset.map_map, ← Finset.filter_val, Multiset.map_map]
    refine Multiset.map_congr rfl fun P _ ↦ ?_
    have hPdeg : (P : Fq[X]).natDegree = d := (Polynomial.mem_monicIrreduciblesFinset.mp P.2).2.2
    simp only [Function.comp_apply, hPdeg, hcount P]
  refine ⟨toFun, invFun, fun g ↦ Subtype.ext (MonicPoly.ext ?_),
    fun e ↦ Subtype.ext (funext fun P ↦ ?_)⟩
  · change ∏ P : Pfin, (P : Fq[X]) ^ (normalizedFactors g.1.1).count (P : Fq[X]) = g.1.1
    set s := normalizedFactors g.1.1
    have hsub : s.toFinset ⊆ Pfin := fun Q hQ ↦ by
      have hQs := Multiset.mem_toFinset.mp hQ
      obtain ⟨hQi, hQm, _⟩ := (Polynomial.mem_normalizedFactors_iff g.1.ne_zero).mp hQs
      have hent : (Q.natDegree, s.count Q) ∈ (polyFactType g.1).entries := by
        rw [polyFactType_def]; exact Multiset.mem_map_of_mem _ (Multiset.mem_toFinset.mpr hQs)
      rw [g.2, entries_factTypeOfPartition] at hent
      obtain ⟨_, _, heq⟩ := Multiset.mem_map.mp hent
      exact Polynomial.mem_monicIrreduciblesFinset.mpr ⟨hQm, hQi, congrArg Prod.fst heq.symm⟩
    rw [Finset.prod_coe_sort (s := Pfin) (fun Q ↦ Q ^ s.count Q),
      ← Finset.prod_subset hsub fun Q _ hQnot ↦ by
        rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hQnot), pow_zero],
      ← Finset.prod_multiset_count s, prod_normalizedFactors_monic]
  · exact count_normalizedFactors_subtype_prod_pow Pfin hPfin_m hPfin_i e.1 P

/-- The inverse of `monicPolyFactTypePartitionEquiv` sends `e` to `∏ P, P ^ e P`. -/
theorem monicPolyFactTypePartitionEquiv_symm_apply_val {Fq : Type*} [Field Fq] [Finite Fq]
    {m : ℕ} (lam : Nat.Partition m) (d : ℕ) (hd : 1 ≤ d)
    (e : {e : Polynomial.monicIrreduciblesFinset Fq d → ℕ //
      (Finset.univ.val.map e).filter (· ≠ 0) = lam.parts}) :
    ((monicPolyFactTypePartitionEquiv lam d hd).symm e).1.1 =
      ∏ P : Polynomial.monicIrreduciblesFinset Fq d, (P : Fq[X]) ^ e.1 P := by
  unfold monicPolyFactTypePartitionEquiv; rfl

/-- Unique exponent-map representation for monic polynomials with factorization type
`factTypeOfPartition lam d hd`. -/
theorem existsUnique_exponent_of_polyFactType_eq_factTypeOfPartition
    {Fq : Type*} [Field Fq] [Finite Fq] {m : ℕ} {lam : Nat.Partition m} {d : ℕ} (hd : 1 ≤ d)
    {g : MonicPoly Fq} (hg : polyFactType g = factTypeOfPartition lam d hd) :
    ∃! e : Polynomial.monicIrreduciblesFinset Fq d → ℕ,
      (Finset.univ.val.map e).filter (· ≠ 0) = lam.parts ∧
        g.1 = ∏ P : Polynomial.monicIrreduciblesFinset Fq d, (P : Fq[X]) ^ e P := by
  let e0 := monicPolyFactTypePartitionEquiv lam d hd ⟨g, hg⟩
  refine ⟨e0.1, ⟨e0.2, (congrArg (fun x ↦ x.1.1)
    ((monicPolyFactTypePartitionEquiv lam d hd).left_inv ⟨g, hg⟩)).symm⟩,
    fun e ⟨he_parts, he_prod⟩ ↦ ?_⟩
  have happ := congrArg (monicPolyFactTypePartitionEquiv lam d hd)
    (show (monicPolyFactTypePartitionEquiv lam d hd).symm ⟨e, he_parts⟩ = ⟨g, hg⟩ from
      Subtype.ext (MonicPoly.ext he_prod.symm))
  rw [(monicPolyFactTypePartitionEquiv lam d hd).apply_symm_apply] at happ
  exact congrArg Subtype.val happ

/-- No monic polynomial over `Fq` has factorization type `factTypeOfPartition lam d hd` if the
number of parts of `lam` exceeds `monicIrreducibleCount Fq d`. -/
theorem not_exists_polyFactType_eq_factTypeOfPartition_of_lt
    {Fq : Type*} [Field Fq] [Finite Fq] {m : ℕ} {lam : Nat.Partition m} {d : ℕ} (hd : 1 ≤ d)
    (hcard : Polynomial.monicIrreducibleCount Fq d < lam.parts.card) :
    ¬ ∃ g : MonicPoly Fq, polyFactType g = factTypeOfPartition lam d hd := by
  rintro ⟨g, hg⟩
  let e := monicPolyFactTypePartitionEquiv lam d hd ⟨g, hg⟩
  let f : Polynomial.monicIrreduciblesFinset Fq d → ℕ := e.1
  have he2 : (Finset.univ.val.map f).filter (· ≠ 0) = lam.parts := e.2
  have hle : lam.parts.card ≤ (Finset.univ.val.map f).card := by
    rw [← he2]; exact Multiset.card_le_card (Multiset.filter_le _ _)
  rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_coe,
    Polynomial.card_monicIrreduciblesFinset] at hle
  omega

/-- A monic polynomial over `Fq` with factorization type `factTypeOfPartition lam d hd` exists
if and only if `lam` has at most `monicIrreducibleCount Fq d` parts. -/
theorem exists_polyFactType_eq_factTypeOfPartition_iff
    {Fq : Type*} [Field Fq] [Finite Fq] {m : ℕ} (lam : Nat.Partition m) (d : ℕ) (hd : 1 ≤ d) :
    (∃ g : MonicPoly Fq, polyFactType g = factTypeOfPartition lam d hd) ↔
      lam.parts.card ≤ Polynomial.monicIrreducibleCount Fq d := by
  constructor
  · intro h; by_contra hlt
    exact not_exists_polyFactType_eq_factTypeOfPartition_of_lt hd (Nat.lt_of_not_le hlt) h
  · intro hle
    classical
    set Pfin := Polynomial.monicIrreduciblesFinset Fq d
    have hcard : lam.parts.card ≤ Pfin.card := by rwa [Polynomial.card_monicIrreduciblesFinset]
    obtain ⟨l_parts, hl_parts⟩ := Quotient.exists_rep lam.parts
    change (↑l_parts : Multiset ℕ) = lam.parts at hl_parts
    have hl_len : l_parts.length = lam.parts.card := by rw [← hl_parts, Multiset.coe_card]
    let l_irred := (Finset.univ : Finset Pfin).toList.take lam.parts.card
    have hnodup_i : l_irred.Nodup := (Finset.nodup_toList _).sublist (List.take_sublist _ _)
    have hlen_i : l_irred.length = lam.parts.card := by
      rw [List.length_take, Finset.length_toList, Finset.card_univ, Fintype.card_coe,
        Nat.min_eq_left hcard]
    let e : Pfin → ℕ := fun P ↦ if h : P ∈ l_irred then l_parts[l_irred.idxOf P]'(by
      rw [hl_len, ← hlen_i]; exact List.idxOf_lt_length_of_mem h) else 0
    have he_map : l_irred.map e = l_parts :=
      List.ext_getElem (by simp [hlen_i, hl_len]) fun i _ _ ↦ by
        simp only [e, List.getElem_map]; split_ifs with hmem
        · congr 1; exact List.Nodup.idxOf_getElem hnodup_i i _
        · exact (hmem (List.getElem_mem _)).elim
    have hle_ms : (l_irred : Multiset Pfin) ≤ Finset.univ.val :=
      (Multiset.le_iff_subset (Multiset.coe_nodup.mpr hnodup_i)).mpr fun P _ ↦ Finset.mem_univ P
    have he_parts : (Finset.univ.val.map e).filter (· ≠ 0) = lam.parts := by
      conv_lhs => rw [← add_tsub_cancel_of_le hle_ms, Multiset.map_add, Multiset.filter_add]
      have hzero : ((Finset.univ.val - (l_irred : Multiset Pfin)).map e).filter (· ≠ 0) = 0 := by
        rw [Multiset.filter_eq_nil]; intro x hx; obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hx
        have hnot : P ∉ l_irred := fun hmem ↦ by
          have hc := Multiset.count_sub P Finset.univ.val (l_irred : Multiset Pfin)
          have h1 : (Finset.univ.val : Multiset Pfin).count P = 1 :=
            Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_univ P)
          have h2 : (l_irred : Multiset Pfin).count P = 1 :=
            Multiset.count_eq_one_of_mem (Multiset.coe_nodup.mpr hnodup_i)
              (Multiset.mem_coe.mpr hmem)
          have h0 := Multiset.count_pos.mpr hP; omega
        simp [e, hnot]
      have hpos : ((l_irred : Multiset Pfin).map e).filter (· ≠ 0) = lam.parts := by
        rw [Multiset.map_coe, he_map, hl_parts, Multiset.filter_eq_self]
        exact fun a ha ↦ (lam.parts_pos ha).ne'
      rw [hzero, add_zero, hpos]
    exact ⟨((monicPolyFactTypePartitionEquiv lam d hd).symm ⟨e, he_parts⟩).1,
      ((monicPolyFactTypePartitionEquiv lam d hd).symm ⟨e, he_parts⟩).2⟩

end PolyFactType

end Papers.arxiv_1810_00483

end

module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: V. Ch. Venkaiah,
"Efficient Methods in Counting Generalized Necklaces", arXiv:1808.03155 (v1),
https://arxiv.org/abs/1808.03155. Original paper copyright (c) 2018 V. Ch. Venkaiah,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements, algorithms, and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_1808_03155.GeneralizedNecklaces

/-!
# Amortized Algorithms and Arithmetic Complexity for Counting Third-Category Generalized Necklaces

This module formalizes the traced arithmetic execution model, the direct evaluation method, the two
amortized algorithms (caching `λ`-powers and distinct-GCD bucketing), the exact operation-count and
comparative complexity theorems, and the concrete trace verifications of Examples 6 and 7 from
V. Ch. Venkaiah, *Efficient Methods in Counting Generalized Necklaces* (`arXiv:1808.03155v1`,
Abstract and Sections 2–4).

## Main definitions

* `Papers.arxiv_1808_03155.ArithCost`, `Papers.arxiv_1808_03155.Traced`,
  `Papers.arxiv_1808_03155.Traced.pure`, `Papers.arxiv_1808_03155.Traced.bind`,
  `Papers.arxiv_1808_03155.Traced.map`, `Papers.arxiv_1808_03155.Traced.traverseList`,
  `Papers.arxiv_1808_03155.Traced.sumFinset`, `Papers.arxiv_1808_03155.Traced.buildTable`.
* `Papers.arxiv_1808_03155.evalDirect`, `Papers.arxiv_1808_03155.evalAlg1`,
  `Papers.arxiv_1808_03155.distinctGcds`, `Papers.arxiv_1808_03155.gcdBucket`,
  `Papers.arxiv_1808_03155.evalAlg2`, `Papers.arxiv_1808_03155.evalAlg2Prime`.

## Main results

* `Papers.arxiv_1808_03155.evalDirect_val_eq_card`, `Papers.arxiv_1808_03155.evalDirect_fieldExps`,
  `Papers.arxiv_1808_03155.evalDirect_fieldMuls`, `Papers.arxiv_1808_03155.evalDirect_natExps_le`,
  `Papers.arxiv_1808_03155.evalDirect_addSubs_le`.
* `Papers.arxiv_1808_03155.evalAlg1_val_eq_card`, `Papers.arxiv_1808_03155.evalAlg1_fieldExps`,
  `Papers.arxiv_1808_03155.evalDirect_sub_evalAlg1_fieldExps`,
  `Papers.arxiv_1808_03155.evalAlg1_fieldExps_lt_evalDirect`.
* `Papers.arxiv_1808_03155.distinctGcds_eq_divisors`,
  `Papers.arxiv_1808_03155.evalAlg2_val_eq_card`,
  `Papers.arxiv_1808_03155.evalAlg2Prime_eq_evalAlg2`, `Papers.arxiv_1808_03155.evalAlg2_gcdOps`,
  `Papers.arxiv_1808_03155.evalAlg2_bucketOps`, `Papers.arxiv_1808_03155.evalAlg2_intDivs`,
  `Papers.arxiv_1808_03155.evalAlg2_fieldExps_of_pos`,
  `Papers.arxiv_1808_03155.evalAlg2_fieldMuls`.
* `Papers.arxiv_1808_03155.evalAlg2_fieldExps_le_evalAlg1_fieldExps`,
  `Papers.arxiv_1808_03155.evalAlg2_fieldExps_lt_evalAlg1_of_order_or_length`,
  `Papers.arxiv_1808_03155.two_mul_evalAlg2_fieldExps_lt_evalDirect_fieldExps_iff`,
  `Papers.arxiv_1808_03155.two_mul_evalAlg2_fieldExps_lt_evalDirect_fieldExps`.
* `Papers.arxiv_1808_03155.example6_per_unit_contributions`,
  `Papers.arxiv_1808_03155.example6_evalDirect`, `Papers.arxiv_1808_03155.example6_evalAlg1`,
  `Papers.arxiv_1808_03155.example7_buckets_and_tables`,
  `Papers.arxiv_1808_03155.example7_checkpoints`, `Papers.arxiv_1808_03155.example7_evalAlg2`.

## Source correspondence (`arXiv:1808.03155v1`, `main.tex`)

* Abstract (lines 40–46) & Section 2 (lines 275–301): `evalDirectInner`, `evalDirect`,
  `evalDirect_val_eq_card`, `evalDirect_fieldExps`, `evalDirect_fieldMuls`,
  `evalDirect_natExps_le`, `evalDirect_addSubs_le`.
* Section 2, Example 6 (lines 222–287): `example6_per_unit_contributions`, `example6_evalDirect`,
  `example6_evalAlg1`.
* Section 3.1 (lines 303–334): `alg1Step1LambdaExp`, `evalAlg1Inner`, `evalAlg1`,
  `evalAlg1_val_eq_card`, `evalAlg1_fieldExps`, `evalAlg1_fieldMuls`, `evalAlg1_natExps_le`,
  `evalAlg1_addSubs_le`, `evalDirect_sub_evalAlg1_fieldExps`,
  `evalAlg1_fieldExps_lt_evalDirect`.
* Section 3.2 (lines 335–366, 410–418): `alg2Step1Gcdiv`, `distinctGcds`,
  `distinctGcds_eq_divisors`, `distinctGcds_spec`, `gcdBucket`, `alg2Step3Buckets`,
  `alg2Step4LambdaExp`, `alg2Step5Nbygcd`, `evalAlg2`, `evalAlg2Prime`, `evalAlg2Prime_eq_evalAlg2`,
  `evalAlg2_gcdOps`, `evalAlg2_bucketOps`, `evalAlg2_intDivs`, `evalAlg2_fieldExps`,
  `evalAlg2_fieldMuls`, `evalAlg2_natExps_le`, `evalAlg2_addSubs_le`.
* Section 3.2, Example 7 (lines 367–408): `example7_buckets_and_tables`, `example7_checkpoints`,
  `example7_evalAlg2`.
* Section 4 (lines 420–427): `evalAlg2_fieldExps_le_evalAlg1_fieldExps`,
  `evalAlg2_fieldExps_lt_evalAlg1_fieldExps`,
  `two_mul_evalAlg2_fieldExps_lt_evalDirect_fieldExps_iff`,
  `two_mul_evalAlg2_fieldExps_lt_evalDirect_fieldExps`.
-/

public section

open Finset

namespace Papers.arxiv_1808_03155

/-! ### 1. Traced arithmetic cost accumulator and tracked primitive operations -/

section TracedArith

/-- Componentwise arithmetic operation counters tracking the primitive operations executed by
necklace-counting algorithms. -/
@[ext]
structure ArithCost where
  /-- Number of `Nat.gcd` evaluations executed. -/
  gcdOps : ℕ := 0
  /-- Number of bucket-classification equality comparisons executed. -/
  bucketOps : ℕ := 0
  /-- Number of exact integer divisions executed. -/
  intDivs : ℕ := 0
  /-- Number of exponentiations in the multiplicative group of units executed. -/
  fieldExps : ℕ := 0
  /-- Number of multiplications in the multiplicative group of units executed. -/
  fieldMuls : ℕ := 0
  /-- Number of natural-number exponentiations `q ^ e` executed. -/
  natExps : ℕ := 0
  /-- Number of natural-number additions or subtractions executed. -/
  addSubs : ℕ := 0
  deriving DecidableEq, Repr

namespace ArithCost

/-- Zero operation count. -/
instance instZero : Zero ArithCost := ⟨{}⟩

/-- Componentwise addition of operation counts. -/
instance instAdd : Add ArithCost where
  add a b :=
    { gcdOps := a.gcdOps + b.gcdOps, bucketOps := a.bucketOps + b.bucketOps
      intDivs := a.intDivs + b.intDivs, fieldExps := a.fieldExps + b.fieldExps
      fieldMuls := a.fieldMuls + b.fieldMuls, natExps := a.natExps + b.natExps
      addSubs := a.addSubs + b.addSubs }

/-- Componentwise scalar multiplication of operation counts by `ℕ`. -/
instance instSMulNat : SMul ℕ ArithCost where
  smul k a :=
    { gcdOps := k * a.gcdOps, bucketOps := k * a.bucketOps
      intDivs := k * a.intDivs, fieldExps := k * a.fieldExps
      fieldMuls := k * a.fieldMuls, natExps := k * a.natExps
      addSubs := k * a.addSubs }

@[simp, grind =] theorem zero_gcdOps : (0 : ArithCost).gcdOps = 0 := rfl
@[simp, grind =] theorem zero_bucketOps : (0 : ArithCost).bucketOps = 0 := rfl
@[simp, grind =] theorem zero_intDivs : (0 : ArithCost).intDivs = 0 := rfl
@[simp, grind =] theorem zero_fieldExps : (0 : ArithCost).fieldExps = 0 := rfl
@[simp, grind =] theorem zero_fieldMuls : (0 : ArithCost).fieldMuls = 0 := rfl
@[simp, grind =] theorem zero_natExps : (0 : ArithCost).natExps = 0 := rfl
@[simp, grind =] theorem zero_addSubs : (0 : ArithCost).addSubs = 0 := rfl

@[simp, grind =] theorem add_gcdOps (a b : ArithCost) : (a + b).gcdOps = a.gcdOps + b.gcdOps := rfl
@[simp, grind =]
theorem add_bucketOps (a b : ArithCost) : (a + b).bucketOps = a.bucketOps + b.bucketOps := rfl
@[simp, grind =]
theorem add_intDivs (a b : ArithCost) : (a + b).intDivs = a.intDivs + b.intDivs := rfl
@[simp, grind =]
theorem add_fieldExps (a b : ArithCost) : (a + b).fieldExps = a.fieldExps + b.fieldExps := rfl
@[simp, grind =]
theorem add_fieldMuls (a b : ArithCost) : (a + b).fieldMuls = a.fieldMuls + b.fieldMuls := rfl
@[simp, grind =]
theorem add_natExps (a b : ArithCost) : (a + b).natExps = a.natExps + b.natExps := rfl
@[simp, grind =]
theorem add_addSubs (a b : ArithCost) : (a + b).addSubs = a.addSubs + b.addSubs := rfl

@[simp, grind =] theorem nsmul_gcdOps (k : ℕ) (a : ArithCost) : (k • a).gcdOps = k * a.gcdOps := rfl
@[simp, grind =]
theorem nsmul_bucketOps (k : ℕ) (a : ArithCost) : (k • a).bucketOps = k * a.bucketOps := rfl
@[simp, grind =]
theorem nsmul_intDivs (k : ℕ) (a : ArithCost) : (k • a).intDivs = k * a.intDivs := rfl
@[simp, grind =]
theorem nsmul_fieldExps (k : ℕ) (a : ArithCost) : (k • a).fieldExps = k * a.fieldExps := rfl
@[simp, grind =]
theorem nsmul_fieldMuls (k : ℕ) (a : ArithCost) : (k • a).fieldMuls = k * a.fieldMuls := rfl
@[simp, grind =]
theorem nsmul_natExps (k : ℕ) (a : ArithCost) : (k • a).natExps = k * a.natExps := rfl
@[simp, grind =]
theorem nsmul_addSubs (k : ℕ) (a : ArithCost) : (k • a).addSubs = k * a.addSubs := rfl

/-- `ArithCost` forms an `AddCommMonoid` under componentwise addition. -/
instance instAddCommMonoid : AddCommMonoid ArithCost where
  add_assoc a b c := by ext <;> simp [Nat.add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [Nat.add_comm]
  nsmul := (· • ·)
  nsmul_zero a := by ext <;> simp
  nsmul_succ n a := by ext <;> simp [Nat.succ_mul]

private def gcdOpsHom : ArithCost →+ ℕ := ⟨⟨ArithCost.gcdOps, rfl⟩, fun _ _ ↦ rfl⟩
private def bucketOpsHom : ArithCost →+ ℕ := ⟨⟨ArithCost.bucketOps, rfl⟩, fun _ _ ↦ rfl⟩
private def intDivsHom : ArithCost →+ ℕ := ⟨⟨ArithCost.intDivs, rfl⟩, fun _ _ ↦ rfl⟩
private def fieldExpsHom : ArithCost →+ ℕ := ⟨⟨ArithCost.fieldExps, rfl⟩, fun _ _ ↦ rfl⟩
private def fieldMulsHom : ArithCost →+ ℕ := ⟨⟨ArithCost.fieldMuls, rfl⟩, fun _ _ ↦ rfl⟩
private def natExpsHom : ArithCost →+ ℕ := ⟨⟨ArithCost.natExps, rfl⟩, fun _ _ ↦ rfl⟩
private def addSubsHom : ArithCost →+ ℕ := ⟨⟨ArithCost.addSubs, rfl⟩, fun _ _ ↦ rfl⟩

@[simp, grind =]
theorem sum_gcdOps {ι : Type*} (s : Finset ι) (f : ι → ArithCost) :
    (∑ i ∈ s, f i).gcdOps = ∑ i ∈ s, (f i).gcdOps := map_sum gcdOpsHom f s
@[simp, grind =]
theorem sum_bucketOps {ι : Type*} (s : Finset ι) (f : ι → ArithCost) :
    (∑ i ∈ s, f i).bucketOps = ∑ i ∈ s, (f i).bucketOps := map_sum bucketOpsHom f s
@[simp, grind =]
theorem sum_intDivs {ι : Type*} (s : Finset ι) (f : ι → ArithCost) :
    (∑ i ∈ s, f i).intDivs = ∑ i ∈ s, (f i).intDivs := map_sum intDivsHom f s
@[simp, grind =]
theorem sum_fieldExps {ι : Type*} (s : Finset ι) (f : ι → ArithCost) :
    (∑ i ∈ s, f i).fieldExps = ∑ i ∈ s, (f i).fieldExps := map_sum fieldExpsHom f s
@[simp, grind =]
theorem sum_fieldMuls {ι : Type*} (s : Finset ι) (f : ι → ArithCost) :
    (∑ i ∈ s, f i).fieldMuls = ∑ i ∈ s, (f i).fieldMuls := map_sum fieldMulsHom f s
@[simp, grind =]
theorem sum_natExps {ι : Type*} (s : Finset ι) (f : ι → ArithCost) :
    (∑ i ∈ s, f i).natExps = ∑ i ∈ s, (f i).natExps := map_sum natExpsHom f s
@[simp, grind =]
theorem sum_addSubs {ι : Type*} (s : Finset ι) (f : ι → ArithCost) :
    (∑ i ∈ s, f i).addSubs = ∑ i ∈ s, (f i).addSubs := map_sum addSubsHom f s

end ArithCost

/-- A value of type `α` paired with the `ArithCost` accumulated during its computation. -/
@[ext]
structure Traced (α : Type*) where
  /-- The computed mathematical value. -/
  val : α
  /-- The arithmetic operation count incurred while computing `val`. -/
  cost : ArithCost
  deriving DecidableEq, Repr

namespace Traced

/-- Return a value with zero arithmetic cost. -/
@[expose] def pure {α : Type*} (a : α) : Traced α := ⟨a, 0⟩

/-- Sequential composition of traced computations, accumulating operation counts additively. -/
@[expose] def bind {α β : Type*} (x : Traced α) (f : α → Traced β) : Traced β :=
  ⟨(f x.val).val, x.cost + (f x.val).cost⟩

/-- Apply a pure function to the value of a traced computation without adding operation cost. -/
@[expose] def map {α β : Type*} (f : α → β) (x : Traced α) : Traced β := ⟨f x.val, x.cost⟩

/-- Defining equation for `Traced.pure`. -/
theorem pure_def {α : Type*} (a : α) : Traced.pure a = ⟨a, 0⟩ := rfl
/-- Defining equation for `Traced.bind`. -/
theorem bind_def {α β : Type*} (x : Traced α) (f : α → Traced β) :
    Traced.bind x f = ⟨(f x.val).val, x.cost + (f x.val).cost⟩ := rfl
/-- Defining equation for `Traced.map`. -/
theorem map_def {α β : Type*} (f : α → β) (x : Traced α) :
    Traced.map f x = ⟨f x.val, x.cost⟩ := rfl

@[simp, grind =] theorem pure_val {α : Type*} (a : α) : (Traced.pure a).val = a := rfl
@[simp, grind =] theorem pure_cost {α : Type*} (a : α) : (Traced.pure a).cost = 0 := rfl
@[simp, grind =]
theorem bind_val {α β : Type*} (x : Traced α) (f : α → Traced β) :
    (Traced.bind x f).val = (f x.val).val := rfl
@[simp, grind =]
theorem bind_cost {α β : Type*} (x : Traced α) (f : α → Traced β) :
    (Traced.bind x f).cost = x.cost + (f x.val).cost := rfl
@[simp, grind =]
theorem map_val {α β : Type*} (f : α → β) (x : Traced α) :
    (Traced.map f x).val = f x.val := rfl
@[simp, grind =]
theorem map_cost {α β : Type*} (f : α → β) (x : Traced α) : (Traced.map f x).cost = x.cost := rfl

/-- `Monad` instance on `Traced` enabling sequential composition of traced algorithms. -/
instance instMonad : Monad Traced where
  pure := Traced.pure
  bind := Traced.bind
  map := Traced.map

/-- `LawfulMonad` instance on `Traced`. -/
instance instLawfulMonad : LawfulMonad Traced :=
  LawfulMonad.mk'
    (id_map := fun _ ↦ rfl)
    (pure_bind := fun _ _ ↦ by ext <;> simp [Pure.pure, Bind.bind])
    (bind_assoc := fun _ _ _ ↦ by ext <;> simp [Bind.bind, add_assoc])

/-- Execute a traced computation across a list `l`, collecting values and summing costs. -/
@[expose] def traverseList {α β : Type*} (f : α → Traced β) : List α → Traced (List β)
  | [] => Traced.pure []
  | a :: l =>
    Traced.bind (f a) fun b ↦
      Traced.bind (traverseList f l) fun bs ↦ Traced.pure (b :: bs)

@[simp, grind =]
theorem traverseList_val {α β : Type*} (f : α → Traced β) (l : List α) :
    (traverseList f l).val = l.map (fun a ↦ (f a).val) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [traverseList, ih]

@[simp, grind =]
theorem traverseList_cost {α β : Type*} (f : α → Traced β) (l : List α) :
    (traverseList f l).cost = (l.map (fun a ↦ (f a).cost)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [traverseList, ih]

/-- Componentwise additive sum of traced computations over a finite set `s`. -/
@[expose]
def sumFinset {ι M : Type*} [AddCommMonoid M] (s : Finset ι) (f : ι → Traced M) : Traced M :=
  ⟨∑ i ∈ s, (f i).val, ∑ i ∈ s, (f i).cost⟩

/-- Defining equation for `Traced.sumFinset`. -/
theorem sumFinset_def {ι M : Type*} [AddCommMonoid M] (s : Finset ι) (f : ι → Traced M) :
    sumFinset s f = ⟨∑ i ∈ s, (f i).val, ∑ i ∈ s, (f i).cost⟩ := rfl
@[simp, grind =]
theorem sumFinset_val {ι M : Type*} [AddCommMonoid M] (s : Finset ι) (f : ι → Traced M) :
    (sumFinset s f).val = ∑ i ∈ s, (f i).val := rfl
@[simp, grind =]
theorem sumFinset_cost {ι M : Type*} [AddCommMonoid M] (s : Finset ι) (f : ι → Traced M) :
    (sumFinset s f).cost = ∑ i ∈ s, (f i).cost := rfl

/-- Build a lookup table `ι → β` by evaluating `f i` once per `i ∈ s` and summing costs over `s`. -/
@[expose] def buildTable {ι β : Type*} (s : Finset ι) (f : ι → Traced β) : Traced (ι → β) :=
  ⟨fun i ↦ (f i).val, ∑ i ∈ s, (f i).cost⟩

/-- Defining equation for `Traced.buildTable`. -/
theorem buildTable_def {ι β : Type*} (s : Finset ι) (f : ι → Traced β) :
    buildTable s f = ⟨fun i ↦ (f i).val, ∑ i ∈ s, (f i).cost⟩ := rfl
@[simp, grind =]
theorem buildTable_val {ι β : Type*} (s : Finset ι) (f : ι → Traced β) (i : ι) :
    (buildTable s f).val i = (f i).val := rfl
@[simp, grind =]
theorem buildTable_cost {ι β : Type*} (s : Finset ι) (f : ι → Traced β) :
    (buildTable s f).cost = ∑ i ∈ s, (f i).cost := rfl

end Traced

/-- Tracked greatest common divisor `Nat.gcd a b`, recording `1` `gcdOps`. -/
@[expose] def tracedGcd (a b : ℕ) : Traced ℕ := ⟨Nat.gcd a b, { gcdOps := 1 }⟩
/-- Tracked bucket-membership equality comparison `decide (a = b)`, recording `1` `bucketOps`. -/
@[expose] def tracedBucketEq (a b : ℕ) : Traced Bool := ⟨decide (a = b), { bucketOps := 1 }⟩
/-- Tracked natural-number division `a / b`, recording `1` `intDivs`. -/
@[expose] def tracedNatDiv (a b : ℕ) : Traced ℕ := ⟨a / b, { intDivs := 1 }⟩
/-- Tracked exponentiation `x ^ e` in a monoid `G`, recording `1` `fieldExps`. -/
@[expose]
def tracedFieldPow {G : Type*} [Monoid G] (x : G) (e : ℕ) : Traced G := ⟨x ^ e, { fieldExps := 1 }⟩
/-- Tracked multiplication `x * y` in a magma `G`, recording `1` `fieldMuls`. -/
@[expose] def tracedFieldMul {G : Type*} [Mul G] (x y : G) : Traced G := ⟨x * y, { fieldMuls := 1 }⟩
/-- Tracked natural-number exponentiation `q ^ e`, recording `1` `natExps`. -/
@[expose] def tracedNatPow (q e : ℕ) : Traced ℕ := ⟨q ^ e, { natExps := 1 }⟩
/-- Tracked natural-number addition `a + b`, recording `1` `addSubs`. -/
@[expose] def tracedNatAdd (a b : ℕ) : Traced ℕ := ⟨a + b, { addSubs := 1 }⟩
/-- Tracked natural-number subtraction `a - b`, recording `1` `addSubs`. -/
@[expose] def tracedNatSub (a b : ℕ) : Traced ℕ := ⟨a - b, { addSubs := 1 }⟩

@[simp, grind =] theorem tracedGcd_val (a b : ℕ) : (tracedGcd a b).val = Nat.gcd a b := rfl
@[simp, grind =] theorem tracedGcd_cost (a b : ℕ) : (tracedGcd a b).cost = { gcdOps := 1 } := rfl
@[simp, grind =]
theorem tracedBucketEq_val (a b : ℕ) : (tracedBucketEq a b).val = decide (a = b) := rfl
@[simp, grind =]
theorem tracedBucketEq_cost (a b : ℕ) : (tracedBucketEq a b).cost = { bucketOps := 1 } := rfl
@[simp, grind =] theorem tracedNatDiv_val (a b : ℕ) : (tracedNatDiv a b).val = a / b := rfl
@[simp, grind =]
theorem tracedNatDiv_cost (a b : ℕ) : (tracedNatDiv a b).cost = { intDivs := 1 } := rfl
@[simp, grind =]
theorem tracedFieldPow_val {G : Type*} [Monoid G] (x : G) (e : ℕ) :
    (tracedFieldPow x e).val = x ^ e := rfl
@[simp, grind =]
theorem tracedFieldPow_cost {G : Type*} [Monoid G] (x : G) (e : ℕ) :
    (tracedFieldPow x e).cost = { fieldExps := 1 } := rfl
@[simp, grind =]
theorem tracedFieldMul_val {G : Type*} [Mul G] (x y : G) : (tracedFieldMul x y).val = x * y := rfl
@[simp, grind =]
theorem tracedFieldMul_cost {G : Type*} [Mul G] (x y : G) :
    (tracedFieldMul x y).cost = { fieldMuls := 1 } := rfl
@[simp, grind =] theorem tracedNatPow_val (q e : ℕ) : (tracedNatPow q e).val = q ^ e := rfl
@[simp, grind =]
theorem tracedNatPow_cost (q e : ℕ) : (tracedNatPow q e).cost = { natExps := 1 } := rfl
@[simp, grind =] theorem tracedNatAdd_val (a b : ℕ) : (tracedNatAdd a b).val = a + b := rfl
@[simp, grind =]
theorem tracedNatAdd_cost (a b : ℕ) : (tracedNatAdd a b).cost = { addSubs := 1 } := rfl
@[simp, grind =] theorem tracedNatSub_val (a b : ℕ) : (tracedNatSub a b).val = a - b := rfl
@[simp, grind =]
theorem tracedNatSub_cost (a b : ℕ) : (tracedNatSub a b).cost = { addSubs := 1 } := rfl

/-- Traced inner summand executed whenever `prod = 1`: evaluates `q ^ g`, subtracts `1`, and
accumulates via `tracedNatAdd`, incurring `1` `natExps` and `2` `addSubs` when `prod = 1` and `0`
operations otherwise. -/
@[expose]
def tracedCondAddTerm {G : Type*} [One G] [DecidableEq G] (q g : ℕ) (prod : G) : Traced ℕ :=
  if prod = 1 then
    Traced.bind (tracedNatPow q g) fun qp ↦
      Traced.bind (tracedNatSub qp 1) fun term ↦ tracedNatAdd 0 term
  else Traced.pure 0

/-- Defining equation for `tracedCondAddTerm`. -/
theorem tracedCondAddTerm_def {G : Type*} [One G] [DecidableEq G] (q g : ℕ) (prod : G) :
    tracedCondAddTerm q g prod =
      if prod = 1 then
        Traced.bind (tracedNatPow q g) fun qp ↦
          Traced.bind (tracedNatSub qp 1) fun term ↦ tracedNatAdd 0 term
      else Traced.pure 0 := rfl

@[simp, grind =]
theorem tracedCondAddTerm_val {G : Type*} [One G] [DecidableEq G] (q g : ℕ) (prod : G) :
    (tracedCondAddTerm q g prod).val = if prod = 1 then q ^ g - 1 else 0 := by
  unfold tracedCondAddTerm; split_ifs <;> simp

@[simp, grind =]
theorem tracedCondAddTerm_cost {G : Type*} [One G] [DecidableEq G] (q g : ℕ) (prod : G) :
    (tracedCondAddTerm q g prod).cost = if prod = 1 then { natExps := 1, addSubs := 2 } else 0 := by
  unfold tracedCondAddTerm; split_ifs <;> rfl

end TracedArith

/-! ### 2. Direct evaluation (`evalDirect`, Abstract & Section 2) -/

section DirectEvaluation

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- Single `(t, i)` iteration of the direct evaluation method: computes `g = gcd(n, i)`,
`t ^ (n / g)`, `c ^ (i / g)`, their product, and conditionally adds `|F| ^ g - 1`. -/
@[expose] def evalDirectStep (n : ℕ) (c t : Fˣ) (i : ℕ) : Traced ℕ :=
  Traced.bind (tracedGcd n i) fun g ↦
    Traced.bind (tracedFieldPow t (n / g)) fun texp ↦
      Traced.bind (tracedFieldPow c (i / g)) fun cexp ↦
        Traced.bind (tracedFieldMul texp cexp) fun prod ↦
          tracedCondAddTerm (Fintype.card F) g prod

/-- Defining equation for `evalDirectStep`. -/
theorem evalDirectStep_def (n : ℕ) (c t : Fˣ) (i : ℕ) :
    evalDirectStep F n c t i =
      Traced.bind (tracedGcd n i) fun g ↦
        Traced.bind (tracedFieldPow t (n / g)) fun texp ↦
          Traced.bind (tracedFieldPow c (i / g)) fun cexp ↦
            Traced.bind (tracedFieldMul texp cexp) fun prod ↦
              tracedCondAddTerm (Fintype.card F) g prod := rfl

/-- Inner double loop of direct evaluation over `t ∈ Fˣ` and `i ∈ Finset.Icc 1 (orderOf c * n)`. -/
@[expose] noncomputable def evalDirectInner (n : ℕ) (c : Fˣ) : Traced ℕ :=
  Traced.sumFinset (Finset.univ : Finset Fˣ) fun t ↦
    Traced.sumFinset (Finset.Icc 1 (orderOf c * n)) fun i ↦ evalDirectStep F n c t i

/-- Defining equation for `evalDirectInner`. -/
theorem evalDirectInner_def (n : ℕ) (c : Fˣ) :
    evalDirectInner F n c =
      Traced.sumFinset (Finset.univ : Finset Fˣ) fun t ↦
        Traced.sumFinset (Finset.Icc 1 (orderOf c * n)) fun i ↦ evalDirectStep F n c t i := rfl

/-- Direct evaluation of the third-category generalized-necklace count `e(n, q)` over `F`. -/
@[expose] noncomputable def evalDirect (n : ℕ) (c : Fˣ) : Traced ℕ :=
  Traced.map (fun s ↦ s / ((Fintype.card F - 1) * orderOf c * n) + 1) (evalDirectInner F n c)

/-- Defining equation for `evalDirect`. -/
theorem evalDirect_def (n : ℕ) (c : Fˣ) :
    evalDirect F n c =
      Traced.map (fun s ↦ s / ((Fintype.card F - 1) * orderOf c * n) + 1)
        (evalDirectInner F n c) := rfl

@[simp, grind =]
theorem evalDirect_val (n : ℕ) (c : Fˣ) :
    (evalDirect F n c).val =
      (evalDirectInner F n c).val / ((Fintype.card F - 1) * orderOf c * n) + 1 := rfl
@[simp, grind =]
theorem evalDirect_cost (n : ℕ) (c : Fˣ) : (evalDirect F n c).cost = (evalDirectInner F n c).cost :=
  rfl

/-- Correctness of the direct inner loop: `(evalDirectInner F n c).val = eInnerSum F n c`. -/
theorem evalDirectInner_val (n : ℕ) (c : Fˣ) : (evalDirectInner F n c).val = eInnerSum F n c := by
  rw [evalDirectInner_def, eInnerSum_def, Traced.sumFinset_val]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Traced.sumFinset_val, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [evalDirectStep_def]

/-- Correctness of direct evaluation: for `0 < n`, `(evalDirect F n c).val` equals
`Fintype.card (ThirdCategoryNecklace F n c)`. -/
theorem evalDirect_val_eq_card {n : ℕ} (hn : 0 < n) (c : Fˣ) :
    (evalDirect F n c).val = Fintype.card (ThirdCategoryNecklace F n c) := by
  rw [evalDirect_val, evalDirectInner_val, card_thirdCategoryNecklace_eq_nat hn c]

/-- Rational correctness of direct evaluation: for `0 < n`, `((evalDirect F n c).val : ℚ)` equals
`eFormula F n c`. -/
theorem evalDirect_val_cast_eq_eFormula {n : ℕ} (hn : 0 < n) (c : Fˣ) :
    ((evalDirect F n c).val : ℚ) = eFormula F n c := by
  rw [evalDirect_val_eq_card F hn c, card_thirdCategoryNecklace_eq_eFormula hn c]

/-- Direct evaluation executes `(|F| - 1) * orderOf c * n` GCD computations. -/
theorem evalDirect_gcdOps (n : ℕ) (c : Fˣ) :
    (evalDirect F n c).cost.gcdOps = (Fintype.card F - 1) * orderOf c * n := by
  simp only [evalDirect_cost, evalDirectInner_def, evalDirectStep_def, Traced.sumFinset_cost,
    ArithCost.sum_gcdOps, Traced.bind_cost, ArithCost.add_gcdOps, tracedGcd_cost,
    tracedFieldPow_cost, tracedFieldMul_cost, tracedCondAddTerm_cost, apply_ite ArithCost.gcdOps,
    ArithCost.zero_gcdOps, ite_self, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_units, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, mul_one, mul_assoc]

/-- Direct evaluation executes `2 * (|F| - 1) * orderOf c * n` field-unit exponentiations. -/
theorem evalDirect_fieldExps (n : ℕ) (c : Fˣ) :
    (evalDirect F n c).cost.fieldExps = 2 * (Fintype.card F - 1) * orderOf c * n := by
  simp only [evalDirect_cost, evalDirectInner_def, evalDirectStep_def, Traced.sumFinset_cost,
    ArithCost.sum_fieldExps, Traced.bind_cost, ArithCost.add_fieldExps, tracedGcd_cost,
    tracedFieldPow_cost, tracedFieldMul_cost, tracedCondAddTerm_cost, apply_ite ArithCost.fieldExps,
    ArithCost.zero_fieldExps, ite_self, zero_add, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_units, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
  ring

/-- Direct evaluation executes `(|F| - 1) * orderOf c * n` field-unit multiplications. -/
theorem evalDirect_fieldMuls (n : ℕ) (c : Fˣ) :
    (evalDirect F n c).cost.fieldMuls = (Fintype.card F - 1) * orderOf c * n := by
  simp only [evalDirect_cost, evalDirectInner_def, evalDirectStep_def, Traced.sumFinset_cost,
    ArithCost.sum_fieldMuls, Traced.bind_cost, ArithCost.add_fieldMuls, tracedGcd_cost,
    tracedFieldPow_cost, tracedFieldMul_cost, tracedCondAddTerm_cost, apply_ite ArithCost.fieldMuls,
    ArithCost.zero_fieldMuls, ite_self, zero_add, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_units, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
  ring

/-- Exact count of natural-number exponentiations `|F| ^ gcd(n, i)` in direct evaluation. -/
theorem evalDirect_natExps_eq (n : ℕ) (c : Fˣ) :
    (evalDirect F n c).cost.natExps =
      ∑ t : Fˣ,
        ((Finset.Icc 1 (orderOf c * n)).filter
          (fun i ↦ t ^ (n / Nat.gcd n i) * c ^ (i / Nat.gcd n i) = 1)).card := by
  rw [evalDirect_cost, evalDirectInner_def, Traced.sumFinset_cost, ArithCost.sum_natExps]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Traced.sumFinset_cost, ArithCost.sum_natExps, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [evalDirectStep_def, Traced.bind_cost, ArithCost.add_natExps, tracedGcd_cost,
    tracedFieldPow_cost, tracedFieldMul_cost, tracedCondAddTerm_cost, tracedGcd_val,
    tracedFieldPow_val, tracedFieldMul_val, apply_ite ArithCost.natExps, ArithCost.zero_natExps,
    zero_add]

/-- Direct evaluation executes at most `(|F| - 1) * orderOf c * n` natural-number exponentiations.
-/
theorem evalDirect_natExps_le (n : ℕ) (c : Fˣ) :
    (evalDirect F n c).cost.natExps ≤ (Fintype.card F - 1) * orderOf c * n := by
  rw [evalDirect_natExps_eq]
  calc
    ∑ t : Fˣ,
        ((Finset.Icc 1 (orderOf c * n)).filter
          (fun i ↦ t ^ (n / Nat.gcd n i) * c ^ (i / Nat.gcd n i) = 1)).card
        ≤ ∑ _t : Fˣ, (Finset.Icc 1 (orderOf c * n)).card :=
          Finset.sum_le_sum fun t _ ↦ Finset.card_filter_le _ _
    _ = (Fintype.card F - 1) * orderOf c * n := by simp [Fintype.card_units, mul_assoc]

/-- Direct evaluation executes `2 * (evalDirect F n c).cost.natExps` additions or subtractions. -/
theorem evalDirect_addSubs_eq_two_mul_natExps (n : ℕ) (c : Fˣ) :
    (evalDirect F n c).cost.addSubs = 2 * (evalDirect F n c).cost.natExps := by
  rw [evalDirect_cost, evalDirectInner_def, Traced.sumFinset_cost, ArithCost.sum_addSubs,
    ArithCost.sum_natExps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Traced.sumFinset_cost, ArithCost.sum_addSubs, ArithCost.sum_natExps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [evalDirectStep_def, Traced.bind_cost, ArithCost.add_addSubs, ArithCost.add_natExps,
    tracedGcd_cost, tracedFieldPow_cost, tracedFieldMul_cost, tracedCondAddTerm_cost,
    apply_ite ArithCost.addSubs, apply_ite ArithCost.natExps, ArithCost.zero_addSubs,
    ArithCost.zero_natExps, zero_add]
  split_ifs <;> rfl

/-- Direct evaluation executes at most `2 * (|F| - 1) * orderOf c * n` additions or subtractions. -/
theorem evalDirect_addSubs_le (n : ℕ) (c : Fˣ) :
    (evalDirect F n c).cost.addSubs ≤ 2 * (Fintype.card F - 1) * orderOf c * n := by
  rw [evalDirect_addSubs_eq_two_mul_natExps, mul_assoc 2, mul_assoc 2]
  exact Nat.mul_le_mul_left 2 (evalDirect_natExps_le F n c)

end DirectEvaluation

/-! ### 3. Section 3.1 algorithm: caching `λ`-powers (`evalAlg1`) -/

section AlgorithmOne

/-- Step 1 of Section 3.1: precompute `λ-exp[i] = c ^ (i / gcd(n, i))` once for each
`i ∈ Finset.Icc 1 (orderOf c * n)`. -/
@[expose] noncomputable def alg1Step1LambdaExp {F : Type*} [Field F] (n : ℕ) (c : Fˣ) :
    Traced (ℕ → Fˣ) :=
  Traced.buildTable (Finset.Icc 1 (orderOf c * n)) fun i ↦ tracedFieldPow c (i / Nat.gcd n i)

/-- Defining equation for `alg1Step1LambdaExp`. -/
theorem alg1Step1LambdaExp_def {F : Type*} [Field F] (n : ℕ) (c : Fˣ) :
    alg1Step1LambdaExp n c =
      Traced.buildTable (Finset.Icc 1 (orderOf c * n)) fun i ↦
        tracedFieldPow c (i / Nat.gcd n i) := rfl

@[simp, grind =]
theorem alg1Step1LambdaExp_val {F : Type*} [Field F] (n : ℕ) (c : Fˣ) (i : ℕ) :
    (alg1Step1LambdaExp n c).val i = c ^ (i / Nat.gcd n i) := rfl

@[simp, grind =]
theorem alg1Step1LambdaExp_cost {F : Type*} [Field F] (n : ℕ) (c : Fˣ) :
    (alg1Step1LambdaExp n c).cost = { fieldExps := orderOf c * n } := by
  ext <;> simp [alg1Step1LambdaExp_def]

/-- Step 1 of Section 3.1 executes exactly `orderOf c * n` field-unit exponentiations. -/
theorem alg1Step1_fieldExps {F : Type*} [Field F] (n : ℕ) (c : Fˣ) :
    (alg1Step1LambdaExp n c).cost.fieldExps = orderOf c * n := by
  simp

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- Step 3 of Section 3.1 for fixed `(i, t)` using precomputed `lambdaExp`. -/
@[expose] def evalAlg1Step (n : ℕ) (lambdaExp : ℕ → Fˣ) (i : ℕ) (t : Fˣ) : Traced ℕ :=
  Traced.bind (tracedFieldPow t (n / Nat.gcd n i)) fun texp ↦
    Traced.bind (tracedFieldMul texp (lambdaExp i)) fun prod ↦
      tracedCondAddTerm (Fintype.card F) (Nat.gcd n i) prod

/-- Defining equation for `evalAlg1Step`. -/
theorem evalAlg1Step_def (n : ℕ) (lambdaExp : ℕ → Fˣ) (i : ℕ) (t : Fˣ) :
    evalAlg1Step F n lambdaExp i t =
      Traced.bind (tracedFieldPow t (n / Nat.gcd n i)) fun texp ↦
        Traced.bind (tracedFieldMul texp (lambdaExp i)) fun prod ↦
          tracedCondAddTerm (Fintype.card F) (Nat.gcd n i) prod := rfl

/-- Steps 1–4 of Section 3.1: precomputes `lambdaExp` once via `alg1Step1LambdaExp`, then sums
`evalAlg1Step` over `i ∈ Finset.Icc 1 (orderOf c * n)` and `t ∈ Fˣ`. -/
@[expose] noncomputable def evalAlg1Inner (n : ℕ) (c : Fˣ) : Traced ℕ :=
  Traced.bind (alg1Step1LambdaExp n c) fun lambdaExp ↦
    Traced.sumFinset (Finset.Icc 1 (orderOf c * n)) fun i ↦
      Traced.sumFinset (Finset.univ : Finset Fˣ) fun t ↦ evalAlg1Step F n lambdaExp i t

/-- Defining equation for `evalAlg1Inner`. -/
theorem evalAlg1Inner_def (n : ℕ) (c : Fˣ) :
    evalAlg1Inner F n c =
      Traced.bind (alg1Step1LambdaExp n c) fun lambdaExp ↦
        Traced.sumFinset (Finset.Icc 1 (orderOf c * n)) fun i ↦
          Traced.sumFinset (Finset.univ : Finset Fˣ) fun t ↦ evalAlg1Step F n lambdaExp i t := rfl

/-- Full Section 3.1 algorithm (`Steps 1–5`) computing the third-category necklace count. -/
@[expose] noncomputable def evalAlg1 (n : ℕ) (c : Fˣ) : Traced ℕ :=
  Traced.map (fun s ↦ s / ((Fintype.card F - 1) * orderOf c * n) + 1) (evalAlg1Inner F n c)

/-- Defining equation for `evalAlg1`. -/
theorem evalAlg1_def (n : ℕ) (c : Fˣ) :
    evalAlg1 F n c =
      Traced.map (fun s ↦ s / ((Fintype.card F - 1) * orderOf c * n) + 1)
        (evalAlg1Inner F n c) := rfl

@[simp, grind =]
theorem evalAlg1_val (n : ℕ) (c : Fˣ) :
    (evalAlg1 F n c).val =
      (evalAlg1Inner F n c).val / ((Fintype.card F - 1) * orderOf c * n) + 1 := rfl
@[simp, grind =]
theorem evalAlg1_cost (n : ℕ) (c : Fˣ) : (evalAlg1 F n c).cost = (evalAlg1Inner F n c).cost := rfl

/-- Correctness of the Section 3.1 inner loop: `(evalAlg1Inner F n c).val = eInnerSum F n c`. -/
theorem evalAlg1Inner_val (n : ℕ) (c : Fˣ) : (evalAlg1Inner F n c).val = eInnerSum F n c := by
  rw [evalAlg1Inner_def, Traced.bind_val, Traced.sumFinset_val, eInnerSum_def]
  trans ∑ i ∈ Finset.Icc 1 (orderOf c * n),
      ∑ t : Fˣ, if t ^ (n / Nat.gcd n i) * c ^ (i / Nat.gcd n i) = 1 then
        Fintype.card F ^ Nat.gcd n i - 1 else 0
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Traced.sumFinset_val]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [evalAlg1Step_def]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_filter]

/-- Value equivalence between Section 3.1 (`evalAlg1`) and direct evaluation (`evalDirect`). -/
theorem evalAlg1_val_eq_direct (n : ℕ) (c : Fˣ) : (evalAlg1 F n c).val = (evalDirect F n c).val :=
  by rw [evalAlg1_val, evalDirect_val, evalAlg1Inner_val, evalDirectInner_val]

/-- Correctness of Section 3.1: for `0 < n`, `(evalAlg1 F n c).val` equals
`Fintype.card (ThirdCategoryNecklace F n c)`. -/
theorem evalAlg1_val_eq_card {n : ℕ} (hn : 0 < n) (c : Fˣ) :
    (evalAlg1 F n c).val = Fintype.card (ThirdCategoryNecklace F n c) := by
  rw [evalAlg1_val_eq_direct, evalDirect_val_eq_card F hn c]

/-- Section 3.1 executes `orderOf c * n + (|F| - 1) * orderOf c * n` field-unit exponentiations. -/
theorem evalAlg1_fieldExps (n : ℕ) (c : Fˣ) :
    (evalAlg1 F n c).cost.fieldExps = orderOf c * n + (Fintype.card F - 1) * orderOf c * n := by
  simp only [evalAlg1_cost, evalAlg1Inner_def, evalAlg1Step_def, Traced.bind_cost,
    ArithCost.add_fieldExps, alg1Step1LambdaExp_cost, Traced.sumFinset_cost,
    ArithCost.sum_fieldExps, tracedFieldPow_cost, tracedFieldMul_cost, tracedCondAddTerm_cost,
    apply_ite ArithCost.fieldExps, ArithCost.zero_fieldExps, ite_self, add_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_units, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
  ring

/-- Simplified field-unit exponentiation count for Section 3.1: `|F| * orderOf c * n`. -/
theorem evalAlg1_fieldExps_eq_card_mul (n : ℕ) (c : Fˣ) :
    (evalAlg1 F n c).cost.fieldExps = Fintype.card F * orderOf c * n := by
  have h1 : 1 ≤ Fintype.card F := Nat.succ_le_of_lt Fintype.card_pos
  rw [evalAlg1_fieldExps]
  calc
    orderOf c * n + (Fintype.card F - 1) * orderOf c * n
        = (1 + (Fintype.card F - 1)) * (orderOf c * n) := by ring
    _ = Fintype.card F * orderOf c * n := by rw [Nat.add_sub_of_le h1, mul_assoc]

/-- Section 3.1 executes `(|F| - 1) * orderOf c * n` field-unit multiplications. -/
theorem evalAlg1_fieldMuls (n : ℕ) (c : Fˣ) :
    (evalAlg1 F n c).cost.fieldMuls = (Fintype.card F - 1) * orderOf c * n := by
  simp only [evalAlg1_cost, evalAlg1Inner_def, evalAlg1Step_def, Traced.bind_cost,
    ArithCost.add_fieldMuls, alg1Step1LambdaExp_cost, Traced.sumFinset_cost,
    ArithCost.sum_fieldMuls, tracedFieldPow_cost, tracedFieldMul_cost, tracedCondAddTerm_cost,
    apply_ite ArithCost.fieldMuls, ArithCost.zero_fieldMuls, ite_self, zero_add, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_units, Nat.card_Icc, Nat.add_sub_cancel,
    smul_eq_mul]
  ring

/-- Section 3.1 executes the same number of natural-number exponentiations as direct evaluation. -/
theorem evalAlg1_natExps_eq_evalDirect (n : ℕ) (c : Fˣ) :
    (evalAlg1 F n c).cost.natExps = (evalDirect F n c).cost.natExps := by
  rw [evalDirect_natExps_eq, evalAlg1_cost, evalAlg1Inner_def, Traced.bind_cost,
    ArithCost.add_natExps, alg1Step1LambdaExp_cost, zero_add, Traced.sumFinset_cost,
    ArithCost.sum_natExps]
  trans ∑ i ∈ Finset.Icc 1 (orderOf c * n),
      ∑ t : Fˣ, if t ^ (n / Nat.gcd n i) * c ^ (i / Nat.gcd n i) = 1 then 1 else 0
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Traced.sumFinset_cost, ArithCost.sum_natExps]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [evalAlg1Step_def, Traced.bind_cost, ArithCost.add_natExps, tracedFieldPow_cost,
      tracedFieldMul_cost, tracedCondAddTerm_cost, tracedFieldPow_val, tracedFieldMul_val,
      alg1Step1LambdaExp_val, apply_ite ArithCost.natExps, ArithCost.zero_natExps, zero_add]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.card_filter]

/-- Section 3.1 executes at most `(|F| - 1) * orderOf c * n` natural-number exponentiations. -/
theorem evalAlg1_natExps_le (n : ℕ) (c : Fˣ) :
    (evalAlg1 F n c).cost.natExps ≤ (Fintype.card F - 1) * orderOf c * n := by
  rw [evalAlg1_natExps_eq_evalDirect]; exact evalDirect_natExps_le F n c

/-- Section 3.1 executes `2 * (evalAlg1 F n c).cost.natExps` additions or subtractions. -/
theorem evalAlg1_addSubs_eq_two_mul_natExps (n : ℕ) (c : Fˣ) :
    (evalAlg1 F n c).cost.addSubs = 2 * (evalAlg1 F n c).cost.natExps := by
  rw [evalAlg1_cost, evalAlg1Inner_def, Traced.bind_cost, ArithCost.add_addSubs,
    ArithCost.add_natExps, alg1Step1LambdaExp_cost, zero_add, zero_add, Traced.sumFinset_cost,
    ArithCost.sum_addSubs, ArithCost.sum_natExps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Traced.sumFinset_cost, ArithCost.sum_addSubs, ArithCost.sum_natExps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [evalAlg1Step_def, Traced.bind_cost, ArithCost.add_addSubs, ArithCost.add_natExps,
    tracedFieldPow_cost, tracedFieldMul_cost, tracedCondAddTerm_cost, apply_ite ArithCost.addSubs,
    apply_ite ArithCost.natExps, ArithCost.zero_addSubs, ArithCost.zero_natExps, zero_add]
  split_ifs <;> rfl

/-- Section 3.1 executes at most `2 * (|F| - 1) * orderOf c * n` additions or subtractions. -/
theorem evalAlg1_addSubs_le (n : ℕ) (c : Fˣ) :
    (evalAlg1 F n c).cost.addSubs ≤ 2 * (Fintype.card F - 1) * orderOf c * n := by
  rw [evalAlg1_addSubs_eq_two_mul_natExps, mul_assoc 2, mul_assoc 2]
  exact Nat.mul_le_mul_left 2 (evalAlg1_natExps_le F n c)

/-- Exact field-unit exponentiation savings of Section 3.1 over direct evaluation:
`(|F| - 2) * orderOf c * n`. -/
theorem evalDirect_sub_evalAlg1_fieldExps (n : ℕ) (c : Fˣ) :
    (evalDirect F n c).cost.fieldExps - (evalAlg1 F n c).cost.fieldExps =
      (Fintype.card F - 2) * orderOf c * n := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [evalDirect_fieldExps, evalAlg1_fieldExps_eq_card_mul]
  have hrew : 2 * (Fintype.card F - 1) * orderOf c * n =
      (Fintype.card F + (Fintype.card F - 2)) * (orderOf c * n) := by
    have h2 : Fintype.card F + (Fintype.card F - 2) = 2 * (Fintype.card F - 1) := by omega
    rw [h2, mul_assoc]
  rw [hrew, add_mul, mul_assoc (Fintype.card F), Nat.add_sub_cancel_left, mul_assoc]

/-- Whenever `2 < |F|` and `0 < n`, Section 3.1 performs strictly fewer field-unit exponentiations
than direct evaluation. -/
theorem evalAlg1_fieldExps_lt_evalDirect {n : ℕ} (hn : 0 < n) (hq : 2 < Fintype.card F) (c : Fˣ) :
    (evalAlg1 F n c).cost.fieldExps < (evalDirect F n c).cost.fieldExps := by
  have hr : 0 < orderOf c := (isOfFinOrder_of_finite c).orderOf_pos
  have hdiff : 0 < (Fintype.card F - 2) * orderOf c * n :=
    Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt hq) hr) hn
  have hsub := evalDirect_sub_evalAlg1_fieldExps F n c
  omega

end AlgorithmOne

/-! ### 4. Section 3.2 algorithm: distinct-GCD bucketing (`evalAlg2` & `evalAlg2Prime`) -/

section AlgorithmTwo

/-- Step 1 of Section 3.2: compute `gcdiv[i] = Nat.gcd n i` once for each
`i ∈ Finset.Icc 1 (orderOf c * n)`. -/
@[expose] noncomputable def alg2Step1Gcdiv {F : Type*} [Field F] (n : ℕ) (c : Fˣ) :
    Traced (ℕ → ℕ) :=
  Traced.buildTable (Finset.Icc 1 (orderOf c * n)) fun i ↦ tracedGcd n i

/-- Defining equation for `alg2Step1Gcdiv`. -/
theorem alg2Step1Gcdiv_def {F : Type*} [Field F] (n : ℕ) (c : Fˣ) :
    alg2Step1Gcdiv n c = Traced.buildTable (Finset.Icc 1 (orderOf c * n)) fun i ↦ tracedGcd n i :=
  rfl
@[simp, grind =]
theorem alg2Step1Gcdiv_val {F : Type*} [Field F] (n : ℕ) (c : Fˣ) (i : ℕ) :
    (alg2Step1Gcdiv n c).val i = Nat.gcd n i := rfl
@[simp, grind =]
theorem alg2Step1Gcdiv_cost {F : Type*} [Field F] (n : ℕ) (c : Fˣ) :
    (alg2Step1Gcdiv n c).cost = { gcdOps := orderOf c * n } := by ext <;> simp [alg2Step1Gcdiv_def]

/-- Step 2 of Section 3.2: the finite set of distinct values of `Nat.gcd n i` for
`1 ≤ i ≤ orderOf c * n`. -/
@[expose] noncomputable def distinctGcds {F : Type*} [Field F] (n : ℕ) (c : Fˣ) : Finset ℕ :=
  (Finset.Icc 1 (orderOf c * n)).image (Nat.gcd n)

/-- Defining equation for `distinctGcds`. -/
theorem distinctGcds_def {F : Type*} [Field F] (n : ℕ) (c : Fˣ) :
    distinctGcds n c = (Finset.Icc 1 (orderOf c * n)).image (Nat.gcd n) := rfl

/-- For `0 < n`, `distinctGcds n c` coincides with `n.divisors`. -/
theorem distinctGcds_eq_divisors {F : Type*} [Field F] [Finite F] {n : ℕ} (hn : 0 < n) (c : Fˣ) :
    distinctGcds n c = n.divisors :=
  Nat.image_Icc_gcd_eq_divisors hn (isOfFinOrder_of_finite c).orderOf_pos

/-- For `0 < n`, `(distinctGcds n c).card = n.divisors.card`. -/
theorem distinctGcds_card_eq_card_divisors {F : Type*} [Field F] [Finite F] {n : ℕ} (hn : 0 < n)
    (c : Fˣ) : (distinctGcds n c).card = n.divisors.card := by rw [distinctGcds_eq_divisors hn c]

/-- Verification of the three defining properties stated in Step 2 of Section 3.2. -/
theorem distinctGcds_spec {F : Type*} [Field F] (n : ℕ) (c : Fˣ) :
    (∀ g ∈ distinctGcds n c, ∃ k ∈ Finset.Icc 1 (orderOf c * n), g = Nat.gcd n k) ∧
      ((distinctGcds n c).sort (· ≤ ·)).Nodup ∧
      (∀ k ∈ Finset.Icc 1 (orderOf c * n), Nat.gcd n k ∈ distinctGcds n c) := by
  refine ⟨fun g hg ↦ ?_, Finset.sort_nodup _ _, fun k hk ↦ Finset.mem_image_of_mem (Nat.gcd n) hk⟩
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hg
  exact ⟨k, hk, rfl⟩

/-- Step 3 of Section 3.2: bucket `G_g = {i ∈ [1, orderOf c * n] | gcd(n, i) = g}`. -/
@[expose] noncomputable def gcdBucket {F : Type*} [Field F] (n : ℕ) (c : Fˣ) (g : ℕ) :
    Finset ℕ :=
  (Finset.Icc 1 (orderOf c * n)).filter (fun i ↦ Nat.gcd n i = g)

/-- Defining equation for `gcdBucket`. -/
theorem gcdBucket_def {F : Type*} [Field F] (n : ℕ) (c : Fˣ) (g : ℕ) :
    gcdBucket n c g = (Finset.Icc 1 (orderOf c * n)).filter (fun i ↦ Nat.gcd n i = g) := rfl
@[simp, grind =]
theorem mem_gcdBucket {F : Type*} [Field F] (n : ℕ) (c : Fˣ) {g i : ℕ} :
    i ∈ gcdBucket n c g ↔ i ∈ Finset.Icc 1 (orderOf c * n) ∧ Nat.gcd n i = g := Finset.mem_filter

/-- The buckets `gcdBucket n c g` for distinct `g` are pairwise disjoint. -/
theorem gcdBucket_pairwiseDisjoint {F : Type*} [Field F] (n : ℕ) (c : Fˣ) :
    (distinctGcds n c : Set ℕ).PairwiseDisjoint (gcdBucket n c) := by
  intro g₁ _ g₂ _ hne
  refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ hne ?_
  exact ((mem_gcdBucket n c).mp hi₁).2.symm.trans ((mem_gcdBucket n c).mp hi₂).2

/-- The buckets `gcdBucket n c g` (`g ∈ distinctGcds n c`) partition `Icc 1 (orderOf c * n)`. -/
theorem biUnion_gcdBucket {F : Type*} [Field F] (n : ℕ) (c : Fˣ) :
    (distinctGcds n c).biUnion (gcdBucket n c) = Finset.Icc 1 (orderOf c * n) := by
  ext i
  simp only [Finset.mem_biUnion, mem_gcdBucket, distinctGcds_def, Finset.mem_image]
  exact ⟨fun ⟨_, _, hi, _⟩ ↦ hi, fun hi ↦ ⟨Nat.gcd n i, ⟨i, hi, rfl⟩, hi, rfl⟩⟩

/-- The bucket cardinalities sum to `orderOf c * n`. -/
theorem sum_card_gcdBucket {F : Type*} [Field F] (n : ℕ) (c : Fˣ) :
    ∑ g ∈ distinctGcds n c, (gcdBucket n c g).card = orderOf c * n := by
  rw [← Finset.card_biUnion (gcdBucket_pairwiseDisjoint n c), biUnion_gcdBucket, Nat.card_Icc,
    Nat.add_sub_cancel]

/-- Exact totient cardinality of each bucket: for `0 < n` and `g ∈ n.divisors`,
`(gcdBucket n c g).card = orderOf c * Nat.totient (n / g)`. -/
theorem card_gcdBucket_eq_mul_totient {F : Type*} [Field F] {n : ℕ} (hn : 0 < n)
    (c : Fˣ) {g : ℕ} (hg : g ∈ n.divisors) :
    (gcdBucket n c g).card = orderOf c * Nat.totient (n / g) :=
  Nat.card_filter_Icc_gcd_eq_mul_totient hn (orderOf c) (Nat.dvd_of_mem_divisors hg)

/-- Traced execution of Steps 2–3 of Section 3.2 via `tracedBucketEq`. -/
@[expose] noncomputable def alg2Step3Buckets {F : Type*} [Field F] (n : ℕ) (c : Fˣ)
    (gcdiv : ℕ → ℕ) : Traced (ℕ → Finset ℕ) :=
  Traced.buildTable (distinctGcds n c) fun g ↦
    Traced.map (fun flags ↦ (Finset.Icc 1 (orderOf c * n)).filter fun i ↦ flags i = true)
      (Traced.buildTable (Finset.Icc 1 (orderOf c * n)) fun i ↦ tracedBucketEq (gcdiv i) g)

/-- Defining equation for `alg2Step3Buckets`. -/
theorem alg2Step3Buckets_def {F : Type*} [Field F] (n : ℕ) (c : Fˣ) (gcdiv : ℕ → ℕ) :
    alg2Step3Buckets n c gcdiv =
      Traced.buildTable (distinctGcds n c) fun g ↦
        Traced.map (fun flags ↦ (Finset.Icc 1 (orderOf c * n)).filter fun i ↦ flags i = true)
          (Traced.buildTable (Finset.Icc 1 (orderOf c * n)) fun i ↦
            tracedBucketEq (gcdiv i) g) := rfl
@[simp, grind =]
theorem alg2Step3Buckets_val {F : Type*} [Field F] (n : ℕ) (c : Fˣ) (g : ℕ) :
    (alg2Step3Buckets n c (alg2Step1Gcdiv n c).val).val g = gcdBucket n c g := by
  ext i; simp [alg2Step3Buckets_def, gcdBucket_def]
@[simp, grind =]
theorem alg2Step3Buckets_cost {F : Type*} [Field F] (n : ℕ) (c : Fˣ)
    (gcdiv : ℕ → ℕ) :
    (alg2Step3Buckets n c gcdiv).cost = { bucketOps := (distinctGcds n c).card * (orderOf c * n) }
  := by ext <;> simp [alg2Step3Buckets_def]

/-- Step 4 of Section 3.2: precompute `λ-exp[i] = c ^ (i / gcdiv i)` over `Icc 1 (orderOf c * n)`.
-/
@[expose] noncomputable def alg2Step4LambdaExp {F : Type*} [Field F] (n : ℕ) (c : Fˣ)
    (gcdiv : ℕ → ℕ) : Traced (ℕ → Fˣ) :=
  Traced.buildTable (Finset.Icc 1 (orderOf c * n)) fun i ↦ tracedFieldPow c (i / gcdiv i)

/-- Defining equation for `alg2Step4LambdaExp`. -/
theorem alg2Step4LambdaExp_def {F : Type*} [Field F] (n : ℕ) (c : Fˣ)
    (gcdiv : ℕ → ℕ) :
    alg2Step4LambdaExp n c gcdiv =
      Traced.buildTable (Finset.Icc 1 (orderOf c * n)) fun i ↦
        tracedFieldPow c (i / gcdiv i) := rfl
@[simp, grind =]
theorem alg2Step4LambdaExp_val {F : Type*} [Field F] (n : ℕ) (c : Fˣ)
    (gcdiv : ℕ → ℕ) (i : ℕ) : (alg2Step4LambdaExp n c gcdiv).val i = c ^ (i / gcdiv i) := rfl
@[simp, grind =]
theorem alg2Step4LambdaExp_cost {F : Type*} [Field F] (n : ℕ) (c : Fˣ)
    (gcdiv : ℕ → ℕ) : (alg2Step4LambdaExp n c gcdiv).cost = { fieldExps := orderOf c * n } := by
  ext <;> simp [alg2Step4LambdaExp_def]

/-- Step 5 of Section 3.2: precompute `nbygcd[g] = n / g` for `g ∈ distinctGcds n c`. -/
@[expose] noncomputable def alg2Step5Nbygcd {F : Type*} [Field F] (n : ℕ) (c : Fˣ) :
    Traced (ℕ → ℕ) :=
  Traced.buildTable (distinctGcds n c) fun g ↦ tracedNatDiv n g

/-- Defining equation for `alg2Step5Nbygcd`. -/
theorem alg2Step5Nbygcd_def {F : Type*} [Field F] (n : ℕ) (c : Fˣ) :
    alg2Step5Nbygcd n c = Traced.buildTable (distinctGcds n c) fun g ↦ tracedNatDiv n g := rfl
@[simp, grind =]
theorem alg2Step5Nbygcd_val {F : Type*} [Field F] (n : ℕ) (c : Fˣ) (g : ℕ) :
    (alg2Step5Nbygcd n c).val g = n / g := rfl
@[simp, grind =]
theorem alg2Step5Nbygcd_cost {F : Type*} [Field F] (n : ℕ) (c : Fˣ) :
    (alg2Step5Nbygcd n c).cost = { intDivs := (distinctGcds n c).card } := by
  ext <;> simp [alg2Step5Nbygcd_def]

/-- Inner bucket loop in Step 6 of Section 3.2 for fixed `(t, g)`: computes `texp = t ^ nbygcd[g]`
once, then loops over `k ∈ buckets g`, multiplying `texp * lambdaExp k` and conditionally adding
`|F| ^ g - 1`. -/
@[expose] def evalAlg2BucketStep (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (buckets : ℕ → Finset ℕ) (lambdaExp : ℕ → Fˣ) (nbygcd : ℕ → ℕ) (t : Fˣ) (g : ℕ) : Traced ℕ :=
  Traced.bind (tracedFieldPow t (nbygcd g)) fun texp ↦
    Traced.sumFinset (buckets g) fun k ↦
      Traced.bind (tracedFieldMul texp (lambdaExp k)) fun prod ↦
        tracedCondAddTerm (Fintype.card F) g prod

/-- Defining equation for `evalAlg2BucketStep`. -/
theorem evalAlg2BucketStep_def (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (buckets : ℕ → Finset ℕ) (lambdaExp : ℕ → Fˣ) (nbygcd : ℕ → ℕ) (t : Fˣ) (g : ℕ) :
    evalAlg2BucketStep F buckets lambdaExp nbygcd t g =
      Traced.bind (tracedFieldPow t (nbygcd g)) fun texp ↦
        Traced.sumFinset (buckets g) fun k ↦
          Traced.bind (tracedFieldMul texp (lambdaExp k)) fun prod ↦
            tracedCondAddTerm (Fintype.card F) g prod := rfl

/-- Steps 1–6 of Section 3.2 over an arbitrary finite field `F`. -/
@[expose] noncomputable def evalAlg2Inner (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) (c : Fˣ) : Traced ℕ :=
  Traced.bind (alg2Step1Gcdiv n c) fun gcdiv ↦
    Traced.bind (alg2Step3Buckets n c gcdiv) fun buckets ↦
      Traced.bind (alg2Step4LambdaExp n c gcdiv) fun lambdaExp ↦
        Traced.bind (alg2Step5Nbygcd n c) fun nbygcd ↦
          Traced.sumFinset (Finset.univ : Finset Fˣ) fun t ↦
            Traced.sumFinset (distinctGcds n c) fun g ↦
              evalAlg2BucketStep F buckets lambdaExp nbygcd t g

/-- Defining equation for `evalAlg2Inner`. -/
theorem evalAlg2Inner_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (c : Fˣ) :
    evalAlg2Inner F n c =
      Traced.bind (alg2Step1Gcdiv n c) fun gcdiv ↦
        Traced.bind (alg2Step3Buckets n c gcdiv) fun buckets ↦
          Traced.bind (alg2Step4LambdaExp n c gcdiv) fun lambdaExp ↦
            Traced.bind (alg2Step5Nbygcd n c) fun nbygcd ↦
              Traced.sumFinset (Finset.univ : Finset Fˣ) fun t ↦
                Traced.sumFinset (distinctGcds n c) fun g ↦
                  evalAlg2BucketStep F buckets lambdaExp nbygcd t g := rfl

/-- Full Section 3.2 distinct-GCD bucketing algorithm (`Steps 1–7`) over a finite field `F`. -/
@[expose] noncomputable def evalAlg2 (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) (c : Fˣ) : Traced ℕ :=
  Traced.map (fun s ↦ s / ((Fintype.card F - 1) * orderOf c * n) + 1) (evalAlg2Inner F n c)

/-- Defining equation for `evalAlg2`. -/
theorem evalAlg2_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (c : Fˣ) :
    evalAlg2 F n c =
      Traced.map (fun s ↦ s / ((Fintype.card F - 1) * orderOf c * n) + 1)
        (evalAlg2Inner F n c) := rfl
@[simp, grind =]
theorem evalAlg2_val (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (c : Fˣ) :
    (evalAlg2 F n c).val =
      (evalAlg2Inner F n c).val / ((Fintype.card F - 1) * orderOf c * n) + 1 := rfl
@[simp, grind =]
theorem evalAlg2_cost (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (c : Fˣ) :
    (evalAlg2 F n c).cost = (evalAlg2Inner F n c).cost := rfl

/-- Prime-field unit conversion for `1 ≤ t < q` over `ZMod q` (`[Fact q.Prime]`). -/
@[expose] def zmodUnitOfNat (q : ℕ) [Fact q.Prime] (t : ℕ) : (ZMod q)ˣ :=
  if h : (t : ZMod q) ≠ 0 then Units.mk0 (t : ZMod q) h else 1

/-- Defining equation for `zmodUnitOfNat`. -/
theorem zmodUnitOfNat_def (q : ℕ) [Fact q.Prime] (t : ℕ) :
    zmodUnitOfNat q t = if h : (t : ZMod q) ≠ 0 then Units.mk0 (t : ZMod q) h else 1 := rfl

private lemma zmod_natCast_ne_zero_of_mem_Ico {q : ℕ} [Fact q.Prime] {t : ℕ}
    (ht : t ∈ Finset.Ico 1 q) : (t : ZMod q) ≠ 0 := by
  rw [Finset.mem_Ico] at ht
  intro h0
  exact (Nat.le_of_dvd ht.1 ((ZMod.natCast_eq_zero_iff t q).mp h0)).not_gt ht.2

@[simp, grind =]
theorem coe_zmodUnitOfNat_of_mem_Ico {q : ℕ} [Fact q.Prime] {t : ℕ} (ht : t ∈ Finset.Ico 1 q) :
    ((zmodUnitOfNat q t : (ZMod q)ˣ) : ZMod q) = (t : ZMod q) := by
  simp [zmodUnitOfNat_def, zmod_natCast_ne_zero_of_mem_Ico ht]

private lemma sum_Ico_zmodUnitOfNat_eq_sum_units {q : ℕ} [Fact q.Prime] {M : Type*}
    [AddCommMonoid M] (f : (ZMod q)ˣ → M) :
    (∑ t ∈ Finset.Ico 1 q, f (zmodUnitOfNat q t)) = ∑ u : (ZMod q)ˣ, f u := by
  refine Finset.sum_bij (fun t _ ↦ zmodUnitOfNat q t) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    (fun _ _ ↦ rfl)
  · intro t₁ ht₁ t₂ ht₂ heq
    have hval := congrArg (fun u : (ZMod q)ˣ ↦ (u : ZMod q).val) heq
    rw [coe_zmodUnitOfNat_of_mem_Ico ht₁, coe_zmodUnitOfNat_of_mem_Ico ht₂,
      ZMod.val_natCast_of_lt (Finset.mem_Ico.mp ht₁).2,
      ZMod.val_natCast_of_lt (Finset.mem_Ico.mp ht₂).2] at hval
    exact hval
  · intro u _
    have hu_pos : 0 < (u : ZMod q).val :=
      Nat.pos_of_ne_zero fun h0 ↦ u.ne_zero ((ZMod.val_eq_zero _).mp h0)
    have hu_mem : (u : ZMod q).val ∈ Finset.Ico 1 q :=
      Finset.mem_Ico.mpr ⟨hu_pos, ZMod.val_lt (u : ZMod q)⟩
    refine ⟨(u : ZMod q).val, hu_mem, Units.ext ?_⟩
    rw [coe_zmodUnitOfNat_of_mem_Ico hu_mem, ZMod.natCast_zmod_val]

/-- Prime-field variant of Steps 1–6 of Section 3.2 iterating literally over `t ∈ Finset.Ico 1 q`
(`1 ≤ t < q`) over `ZMod q` (`[Fact q.Prime]`). -/
@[expose]
noncomputable def evalAlg2PrimeInner (q : ℕ) [Fact q.Prime] (n : ℕ) (c : (ZMod q)ˣ) : Traced ℕ :=
  Traced.bind (alg2Step1Gcdiv n c) fun gcdiv ↦
    Traced.bind (alg2Step3Buckets n c gcdiv) fun buckets ↦
      Traced.bind (alg2Step4LambdaExp n c gcdiv) fun lambdaExp ↦
        Traced.bind (alg2Step5Nbygcd n c) fun nbygcd ↦
          Traced.sumFinset (Finset.Ico 1 q) fun t ↦
            Traced.sumFinset (distinctGcds n c) fun g ↦
              evalAlg2BucketStep (ZMod q) buckets lambdaExp nbygcd (zmodUnitOfNat q t) g

/-- Defining equation for `evalAlg2PrimeInner`. -/
theorem evalAlg2PrimeInner_def (q : ℕ) [Fact q.Prime] (n : ℕ) (c : (ZMod q)ˣ) :
    evalAlg2PrimeInner q n c =
      Traced.bind (alg2Step1Gcdiv n c) fun gcdiv ↦
        Traced.bind (alg2Step3Buckets n c gcdiv) fun buckets ↦
          Traced.bind (alg2Step4LambdaExp n c gcdiv) fun lambdaExp ↦
            Traced.bind (alg2Step5Nbygcd n c) fun nbygcd ↦
              Traced.sumFinset (Finset.Ico 1 q) fun t ↦
                Traced.sumFinset (distinctGcds n c) fun g ↦
                  evalAlg2BucketStep (ZMod q) buckets lambdaExp nbygcd (zmodUnitOfNat q t) g := rfl

/-- Full prime-field variant of Section 3.2 (`Steps 1–7`) over `ZMod q` (`[Fact q.Prime]`). -/
@[expose]
noncomputable def evalAlg2Prime (q : ℕ) [Fact q.Prime] (n : ℕ) (c : (ZMod q)ˣ) : Traced ℕ :=
  Traced.map (fun s ↦ s / ((q - 1) * orderOf c * n) + 1) (evalAlg2PrimeInner q n c)

/-- Defining equation for `evalAlg2Prime`. -/
theorem evalAlg2Prime_def (q : ℕ) [Fact q.Prime] (n : ℕ) (c : (ZMod q)ˣ) :
    evalAlg2Prime q n c =
      Traced.map (fun s ↦ s / ((q - 1) * orderOf c * n) + 1) (evalAlg2PrimeInner q n c) := rfl

/-- Exact equality (both value and full `ArithCost`) between `evalAlg2Prime q n c` and
`evalAlg2 (ZMod q) n c`. -/
theorem evalAlg2Prime_eq_evalAlg2 (q : ℕ) [Fact q.Prime] (n : ℕ) (c : (ZMod q)ˣ) :
    evalAlg2Prime q n c = evalAlg2 (ZMod q) n c := by
  have hinner : evalAlg2PrimeInner q n c = evalAlg2Inner (ZMod q) n c := by
    rw [evalAlg2PrimeInner_def, evalAlg2Inner_def]
    refine Traced.ext ?_ ?_
    · simp only [Traced.bind_val, Traced.sumFinset_val]
      exact sum_Ico_zmodUnitOfNat_eq_sum_units
        (fun u ↦ ∑ g ∈ distinctGcds n c, (evalAlg2BucketStep (ZMod q) _ _ _ u g).val)
    · simp only [Traced.bind_cost, Traced.sumFinset_cost]
      rw [sum_Ico_zmodUnitOfNat_eq_sum_units
        (fun u ↦ ∑ g ∈ distinctGcds n c, (evalAlg2BucketStep (ZMod q) _ _ _ u g).cost)]
  rw [evalAlg2Prime_def, evalAlg2_def, hinner, ZMod.card]

section AlgorithmTwoAnalysis

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- Correctness of the Section 3.2 inner loop: `(evalAlg2Inner F n c).val = eInnerSum F n c`. -/
theorem evalAlg2Inner_val (n : ℕ) (c : Fˣ) : (evalAlg2Inner F n c).val = eInnerSum F n c := by
  rw [evalAlg2Inner_def, eInnerSum_def]
  simp only [Traced.bind_val, Traced.sumFinset_val]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to
    (g := Nat.gcd n) (t := distinctGcds n c)
    (fun i hi ↦ Finset.mem_image_of_mem (Nat.gcd n) hi)]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [evalAlg2BucketStep_def, Traced.bind_val, Traced.sumFinset_val, alg2Step3Buckets_val,
    gcdBucket_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkg : Nat.gcd n k = g := (Finset.mem_filter.mp hk).2
  simp [hkg]

/-- Value equivalence between Section 3.2 (`evalAlg2`) and direct evaluation (`evalDirect`). -/
theorem evalAlg2_val_eq_direct (n : ℕ) (c : Fˣ) : (evalAlg2 F n c).val = (evalDirect F n c).val :=
  by rw [evalAlg2_val, evalDirect_val, evalAlg2Inner_val, evalDirectInner_val]

/-- Correctness of Section 3.2: for `0 < n`, `(evalAlg2 F n c).val` equals
`Fintype.card (ThirdCategoryNecklace F n c)`. -/
theorem evalAlg2_val_eq_card {n : ℕ} (hn : 0 < n) (c : Fˣ) :
    (evalAlg2 F n c).val = Fintype.card (ThirdCategoryNecklace F n c) := by
  rw [evalAlg2_val_eq_direct, evalDirect_val_eq_card F hn c]

/-- Section 3.2 executes `orderOf c * n` GCD computations (all in Step 1). -/
theorem evalAlg2_gcdOps (n : ℕ) (c : Fˣ) : (evalAlg2 F n c).cost.gcdOps = orderOf c * n := by
  simp only [evalAlg2_cost, evalAlg2Inner_def, Traced.bind_cost, ArithCost.add_gcdOps,
    alg2Step1Gcdiv_cost, alg2Step3Buckets_cost, alg2Step4LambdaExp_cost, alg2Step5Nbygcd_cost,
    Traced.sumFinset_cost, ArithCost.sum_gcdOps, evalAlg2BucketStep_def, tracedFieldPow_cost,
    tracedFieldMul_cost, tracedCondAddTerm_cost, apply_ite ArithCost.gcdOps,
    ArithCost.zero_gcdOps, ite_self, add_zero, Finset.sum_const_zero]

/-- Section 3.2 executes `(distinctGcds n c).card * (orderOf c * n)` bucket operations. -/
theorem evalAlg2_bucketOps (n : ℕ) (c : Fˣ) :
    (evalAlg2 F n c).cost.bucketOps = (distinctGcds n c).card * (orderOf c * n) := by
  simp only [evalAlg2_cost, evalAlg2Inner_def, Traced.bind_cost, ArithCost.add_bucketOps,
    alg2Step1Gcdiv_cost, alg2Step3Buckets_cost, alg2Step4LambdaExp_cost, alg2Step5Nbygcd_cost,
    Traced.sumFinset_cost, ArithCost.sum_bucketOps, evalAlg2BucketStep_def, tracedFieldPow_cost,
    tracedFieldMul_cost, tracedCondAddTerm_cost, apply_ite ArithCost.bucketOps,
    ArithCost.zero_bucketOps, ite_self, zero_add, add_zero, Finset.sum_const_zero]

/-- Section 3.2 executes `(distinctGcds n c).card` integer divisions (all in Step 5). -/
theorem evalAlg2_intDivs (n : ℕ) (c : Fˣ) :
    (evalAlg2 F n c).cost.intDivs = (distinctGcds n c).card := by
  simp only [evalAlg2_cost, evalAlg2Inner_def, Traced.bind_cost, ArithCost.add_intDivs,
    alg2Step1Gcdiv_cost, alg2Step3Buckets_cost, alg2Step4LambdaExp_cost, alg2Step5Nbygcd_cost,
    Traced.sumFinset_cost, ArithCost.sum_intDivs, evalAlg2BucketStep_def, tracedFieldPow_cost,
    tracedFieldMul_cost, tracedCondAddTerm_cost, apply_ite ArithCost.intDivs,
    ArithCost.zero_intDivs, ite_self, zero_add, add_zero, Finset.sum_const_zero]

/-- Section 3.2 executes `orderOf c * n + (|F| - 1) * (distinctGcds n c).card` field-unit
exponentiations (`orderOf c * n` in Step 4 plus `(|F| - 1) * d` in Step 6). -/
theorem evalAlg2_fieldExps (n : ℕ) (c : Fˣ) :
    (evalAlg2 F n c).cost.fieldExps =
      orderOf c * n + (Fintype.card F - 1) * (distinctGcds n c).card := by
  simp only [evalAlg2_cost, evalAlg2Inner_def, Traced.bind_cost, ArithCost.add_fieldExps,
    alg2Step1Gcdiv_cost, alg2Step3Buckets_cost, alg2Step4LambdaExp_cost, alg2Step5Nbygcd_cost,
    Traced.sumFinset_cost, ArithCost.sum_fieldExps, evalAlg2BucketStep_def, tracedFieldPow_cost,
    tracedFieldMul_cost, tracedCondAddTerm_cost, apply_ite ArithCost.fieldExps,
    ArithCost.zero_fieldExps, ite_self, zero_add, add_zero, Finset.sum_const_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_units, smul_eq_mul, mul_one]

/-- For `0 < n`, Section 3.2 executes `orderOf c * n + (|F| - 1) * n.divisors.card` field-unit
exponentiations. -/
theorem evalAlg2_fieldExps_of_pos {n : ℕ} (hn : 0 < n) (c : Fˣ) :
    (evalAlg2 F n c).cost.fieldExps = orderOf c * n + (Fintype.card F - 1) * n.divisors.card := by
  rw [evalAlg2_fieldExps, distinctGcds_card_eq_card_divisors hn c]

/-- Section 3.2 executes `(|F| - 1) * (orderOf c * n)` field-unit multiplications (all in Step 6).
-/
theorem evalAlg2_fieldMuls (n : ℕ) (c : Fˣ) :
    (evalAlg2 F n c).cost.fieldMuls = (Fintype.card F - 1) * (orderOf c * n) := by
  simp only [evalAlg2_cost, evalAlg2Inner_def, Traced.bind_cost, ArithCost.add_fieldMuls,
    alg2Step1Gcdiv_cost, alg2Step3Buckets_cost, alg2Step4LambdaExp_cost, alg2Step5Nbygcd_cost,
    Traced.sumFinset_cost, ArithCost.sum_fieldMuls, evalAlg2BucketStep_def, tracedFieldPow_cost,
    tracedFieldMul_cost, tracedCondAddTerm_cost, apply_ite ArithCost.fieldMuls,
    ArithCost.zero_fieldMuls, ite_self, zero_add, add_zero, Finset.sum_const, smul_eq_mul, mul_one,
    alg2Step3Buckets_val, Finset.card_univ, Fintype.card_units, sum_card_gcdBucket]

/-- Section 3.2 executes the same number of natural-number exponentiations as direct evaluation. -/
theorem evalAlg2_natExps_eq_evalDirect (n : ℕ) (c : Fˣ) :
    (evalAlg2 F n c).cost.natExps = (evalDirect F n c).cost.natExps := by
  rw [evalDirect_natExps_eq, evalAlg2_cost, evalAlg2Inner_def]
  simp only [Traced.bind_cost, ArithCost.add_natExps, alg2Step1Gcdiv_cost, alg2Step3Buckets_cost,
    alg2Step4LambdaExp_cost, alg2Step5Nbygcd_cost, Traced.sumFinset_cost, ArithCost.sum_natExps,
    zero_add]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.card_filter, ← Finset.sum_fiberwise_of_maps_to
    (g := Nat.gcd n) (t := distinctGcds n c)
    (fun i hi ↦ Finset.mem_image_of_mem (Nat.gcd n) hi)]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [evalAlg2BucketStep_def, Traced.bind_cost, ArithCost.add_natExps, tracedFieldPow_cost,
    zero_add, Traced.sumFinset_cost, ArithCost.sum_natExps, alg2Step3Buckets_val, gcdBucket_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkg : Nat.gcd n k = g := (Finset.mem_filter.mp hk).2
  simp only [Traced.bind_cost, ArithCost.add_natExps, tracedFieldMul_cost, tracedCondAddTerm_cost,
    tracedFieldPow_val, tracedFieldMul_val, alg2Step4LambdaExp_val, alg2Step5Nbygcd_val,
    alg2Step1Gcdiv_val, apply_ite ArithCost.natExps, ArithCost.zero_natExps, zero_add, hkg]

/-- Section 3.2 executes at most `(|F| - 1) * (orderOf c * n)` natural-number exponentiations. -/
theorem evalAlg2_natExps_le (n : ℕ) (c : Fˣ) :
    (evalAlg2 F n c).cost.natExps ≤ (Fintype.card F - 1) * (orderOf c * n) := by
  rw [evalAlg2_natExps_eq_evalDirect, ← mul_assoc]; exact evalDirect_natExps_le F n c

/-- Section 3.2 executes `2 * (evalAlg2 F n c).cost.natExps` additions or subtractions. -/
theorem evalAlg2_addSubs_eq_two_mul_natExps (n : ℕ) (c : Fˣ) :
    (evalAlg2 F n c).cost.addSubs = 2 * (evalAlg2 F n c).cost.natExps := by
  rw [evalAlg2_cost, evalAlg2Inner_def]
  simp only [Traced.bind_cost, ArithCost.add_addSubs, ArithCost.add_natExps, alg2Step1Gcdiv_cost,
    alg2Step3Buckets_cost, alg2Step4LambdaExp_cost, alg2Step5Nbygcd_cost, Traced.sumFinset_cost,
    ArithCost.sum_addSubs, ArithCost.sum_natExps, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [evalAlg2BucketStep_def, Traced.bind_cost, ArithCost.add_addSubs, ArithCost.add_natExps,
    tracedFieldPow_cost, zero_add, zero_add, Traced.sumFinset_cost, ArithCost.sum_addSubs,
    ArithCost.sum_natExps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Traced.bind_cost, ArithCost.add_addSubs, ArithCost.add_natExps, tracedFieldMul_cost,
    tracedCondAddTerm_cost, apply_ite ArithCost.addSubs, apply_ite ArithCost.natExps,
    ArithCost.zero_addSubs, ArithCost.zero_natExps, zero_add]
  split_ifs <;> rfl

/-- Section 3.2 executes at most `2 * (|F| - 1) * (orderOf c * n)` additions or subtractions. -/
theorem evalAlg2_addSubs_le (n : ℕ) (c : Fˣ) :
    (evalAlg2 F n c).cost.addSubs ≤ 2 * (Fintype.card F - 1) * (orderOf c * n) := by
  rw [evalAlg2_addSubs_eq_two_mul_natExps, mul_assoc 2]
  exact Nat.mul_le_mul_left 2 (evalAlg2_natExps_le F n c)

end AlgorithmTwoAnalysis

end AlgorithmTwo

/-! ### 5. Section 4 comparative complexity theorems -/

section ComparativeComplexity

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- For every `0 < n`, Section 3.2 never uses more field-unit exponentiations than Section 3.1. -/
theorem evalAlg2_fieldExps_le_evalAlg1_fieldExps {n : ℕ} (hn : 0 < n) (c : Fˣ) :
    (evalAlg2 F n c).cost.fieldExps ≤ (evalAlg1 F n c).cost.fieldExps := by
  rw [evalAlg2_fieldExps_of_pos F hn c, evalAlg1_fieldExps, mul_assoc (Fintype.card F - 1)]
  have hd_le_rn : n.divisors.card ≤ orderOf c * n :=
    (Nat.card_divisors_le_self n).trans
      (Nat.le_mul_of_pos_left n (isOfFinOrder_of_finite c).orderOf_pos)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hd_le_rn) _

/-- Whenever `0 < n` and `n.divisors.card < orderOf c * n`, Section 3.2 executes strictly fewer
field-unit exponentiations than Section 3.1. -/
theorem evalAlg2_fieldExps_lt_evalAlg1_fieldExps {n : ℕ} (hn : 0 < n) (c : Fˣ)
    (hlt : n.divisors.card < orderOf c * n) :
    (evalAlg2 F n c).cost.fieldExps < (evalAlg1 F n c).cost.fieldExps := by
  rw [evalAlg2_fieldExps_of_pos F hn c, evalAlg1_fieldExps, mul_assoc (Fintype.card F - 1)]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hlt (Nat.sub_pos_of_lt Fintype.one_lt_card))
    _

/-- If `0 < n` and either `1 < orderOf c` or `3 ≤ n`, then Section 3.2 strictly improves on
Section 3.1 in field-unit exponentiations. -/
theorem evalAlg2_fieldExps_lt_evalAlg1_of_order_or_length {n : ℕ} (hn : 0 < n) (c : Fˣ)
    (h : 1 < orderOf c ∨ 3 ≤ n) :
    (evalAlg2 F n c).cost.fieldExps < (evalAlg1 F n c).cost.fieldExps := by
  apply evalAlg2_fieldExps_lt_evalAlg1_fieldExps F hn c
  rcases h with hr | hn3
  · exact (Nat.card_divisors_le_self n).trans_lt (lt_mul_of_one_lt_left hn hr)
  · have hsub : n.divisors ⊂ Finset.Icc 1 n := by
      refine Finset.ssubset_iff_of_subset (fun d hd ↦ Finset.mem_Icc.mpr
          ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn,
            Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)⟩) |>.mpr
        ⟨n - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun hmem ↦ ?_⟩
      have hdvd : n - 1 ∣ n := Nat.dvd_of_mem_divisors hmem
      have h1 : n - 1 ∣ 1 := by
        have := Nat.dvd_sub hdvd (dvd_refl (n - 1))
        rwa [Nat.sub_sub_self (by omega)] at this
      have := Nat.le_of_dvd Nat.one_pos h1
      omega
    have hdiv_lt : n.divisors.card < n := by simpa using Finset.card_lt_card hsub
    exact hdiv_lt.trans_le (Nat.le_mul_of_pos_left n (isOfFinOrder_of_finite c).orderOf_pos)

/-- Exact characterization of when Section 3.2 achieves a strictly greater than 50% reduction in
field-unit exponentiations relative to direct evaluation (`main.tex` Section 4, lines 424–425). -/
theorem two_mul_evalAlg2_fieldExps_lt_evalDirect_fieldExps_iff {n : ℕ} (hn : 0 < n) (c : Fˣ) :
    2 * (evalAlg2 F n c).cost.fieldExps < (evalDirect F n c).cost.fieldExps ↔
      orderOf c * n + (Fintype.card F - 1) * n.divisors.card <
        (Fintype.card F - 1) * orderOf c * n := by
  rw [evalAlg2_fieldExps_of_pos F hn c, evalDirect_fieldExps, mul_assoc 2, mul_assoc 2]
  exact Nat.mul_lt_mul_left (by decide : 0 < 2)

/-- Unconditional strictly-greater-than-50% field-exponentiation reduction of Section 3.2 over
direct evaluation whenever `0 < n` and `2 ≤ (|F| - 2) * (orderOf c - 1)` (covering all
`|F| ≥ 4, orderOf c ≥ 2` and `|F| = 3, orderOf c ≥ 3`). -/
theorem two_mul_evalAlg2_fieldExps_lt_evalDirect_fieldExps_of_mul_ge {n : ℕ} (hn : 0 < n) (c : Fˣ)
    (hqr : 2 ≤ (Fintype.card F - 2) * (orderOf c - 1)) :
    2 * (evalAlg2 F n c).cost.fieldExps < (evalDirect F n c).cost.fieldExps := by
  rw [two_mul_evalAlg2_fieldExps_lt_evalDirect_fieldExps_iff F hn c]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1 : 1 ≤ Fintype.card F := by omega
  have hr : 1 ≤ orderOf c := (isOfFinOrder_of_finite c).orderOf_pos
  have hcoef : orderOf c + (Fintype.card F - 1) < (Fintype.card F - 1) * orderOf c := by
    zify [hq, hq1, hr] at hqr ⊢; nlinarith
  calc
    orderOf c * n + (Fintype.card F - 1) * n.divisors.card
        ≤ orderOf c * n + (Fintype.card F - 1) * n :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.card_divisors_le_self n)) _
    _ = (orderOf c + (Fintype.card F - 1)) * n := (Nat.add_mul _ _ _).symm
    _ < (Fintype.card F - 1) * orderOf c * n := Nat.mul_lt_mul_of_pos_right hcoef hn

/-- Section 3.2 cuts field-unit exponentiations by strictly more than 50% relative to direct
evaluation for every `0 < n`, `4 ≤ |F|`, and `2 ≤ orderOf c`. -/
theorem two_mul_evalAlg2_fieldExps_lt_evalDirect_fieldExps {n : ℕ} (hn : 0 < n)
    (hq : 4 ≤ Fintype.card F) {c : Fˣ} (hr : 2 ≤ orderOf c) :
    2 * (evalAlg2 F n c).cost.fieldExps < (evalDirect F n c).cost.fieldExps :=
  two_mul_evalAlg2_fieldExps_lt_evalDirect_fieldExps_of_mul_ge F hn c <| by
    calc
      2 = 2 * 1 := (Nat.mul_one 2).symm
      _ ≤ (Fintype.card F - 2) * (orderOf c - 1) := Nat.mul_le_mul (by omega) (by omega)

end ComparativeComplexity

/-! ### 6. Concrete verification of Examples 6 and 7 (`ZMod 11`, `n = 2`, `λ = 3`) -/

section ConcreteExamples

local instance instFactPrimeElevenAlg : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The `10` units `1, 2, ..., 10` in `(ZMod 11)ˣ` listed in increasing representative order. -/
@[expose] def zmodElevenUnitsList : List (ZMod 11)ˣ := (List.range' 1 10).map (zmodUnitOfNat 11)

/-- Per-unit inner sum contribution in Example 6 for a given unit `t : (ZMod 11)ˣ`. -/
@[expose] noncomputable def example6UnitContrib (t : (ZMod 11)ˣ) : ℕ :=
  (Traced.sumFinset (Finset.Icc 1 (orderOf threeUnitZModEleven * 2)) fun i ↦
    evalDirectStep (ZMod 11) 2 threeUnitZModEleven t i).val

/-- **Example 6 (`main.tex` lines 222–273)**: for `q = 11`, `n = 2`, `λ = 3`, the per-unit inner
contributions for `t = 1, 2, ..., 10` equal `[130, 10, 130, 130, 130, 10, 10, 10, 130, 10]`,
summing to `700`. -/
theorem example6_per_unit_contributions :
    zmodElevenUnitsList.map example6UnitContrib =
      [130, 10, 130, 130, 130, 10, 10, 10, 130, 10] ∧
      (zmodElevenUnitsList.map example6UnitContrib).sum = 700 := by
  have hcontrib : ∀ t : (ZMod 11)ˣ, example6UnitContrib t =
      ∑ i ∈ Finset.Icc 1 10,
        if t ^ (2 / Nat.gcd 2 i) * threeUnitZModEleven ^ (i / Nat.gcd 2 i) = 1 then
          11 ^ Nat.gcd 2 i - 1
        else 0 := fun t ↦ by
    simp [example6UnitContrib, orderOf_threeUnitZModEleven, evalDirectStep_def, ZMod.card]
  have hlist : zmodElevenUnitsList.map example6UnitContrib =
      [130, 10, 130, 130, 130, 10, 10, 10, 130, 10] := by
    rw [List.map_congr_left fun t _ ↦ hcontrib t]; decide
  exact ⟨hlist, by rw [hlist]; decide⟩

/-- **Example 6 direct evaluation (`main.tex` lines 275–287)**: on `(ZMod 11, 2, 3)`, direct
evaluation returns `8` with `fieldExps = 200`, `fieldMuls = 100`, `natExps = 15`, `addSubs = 30`. -/
theorem example6_evalDirect :
    (evalDirect (ZMod 11) 2 threeUnitZModEleven).val = 8 ∧
      (evalDirect (ZMod 11) 2 threeUnitZModEleven).cost.fieldExps = 200 ∧
      (evalDirect (ZMod 11) 2 threeUnitZModEleven).cost.fieldMuls = 100 ∧
      (evalDirect (ZMod 11) 2 threeUnitZModEleven).cost.natExps = 15 ∧
      (evalDirect (ZMod 11) 2 threeUnitZModEleven).cost.addSubs = 30 := by
  have hne : (evalDirect (ZMod 11) 2 threeUnitZModEleven).cost.natExps = 15 := by
    rw [evalDirect_natExps_eq, orderOf_threeUnitZModEleven]; decide
  refine ⟨?_, ?_, ?_, hne, by rw [evalDirect_addSubs_eq_two_mul_natExps, hne]⟩
  · rw [evalDirect_val_eq_card (ZMod 11) (by decide) threeUnitZModEleven,
      card_thirdCategoryNecklace_zmod_eleven_two]
  · rw [evalDirect_fieldExps, ZMod.card, orderOf_threeUnitZModEleven]
  · rw [evalDirect_fieldMuls, ZMod.card, orderOf_threeUnitZModEleven]

/-- **Example 6 via Section 3.1 (`main.tex` lines 321–331)**: on `(ZMod 11, 2, 3)`, `evalAlg1`
returns `8` with `fieldExps = 110`, `fieldMuls = 100`, `natExps = 15`, and `addSubs = 30`. -/
theorem example6_evalAlg1 :
    (evalAlg1 (ZMod 11) 2 threeUnitZModEleven).val = 8 ∧
      (evalAlg1 (ZMod 11) 2 threeUnitZModEleven).cost.fieldExps = 110 ∧
      (evalAlg1 (ZMod 11) 2 threeUnitZModEleven).cost.fieldMuls = 100 ∧
      (evalAlg1 (ZMod 11) 2 threeUnitZModEleven).cost.natExps = 15 ∧
      (evalAlg1 (ZMod 11) 2 threeUnitZModEleven).cost.addSubs = 30 := by
  have hne : (evalAlg1 (ZMod 11) 2 threeUnitZModEleven).cost.natExps = 15 := by
    rw [evalAlg1_natExps_eq_evalDirect, example6_evalDirect.2.2.2.1]
  refine ⟨?_, ?_, ?_, hne, by rw [evalAlg1_addSubs_eq_two_mul_natExps, hne]⟩
  · rw [evalAlg1_val_eq_card (ZMod 11) (by decide) threeUnitZModEleven,
      card_thirdCategoryNecklace_zmod_eleven_two]
  · rw [evalAlg1_fieldExps, ZMod.card, orderOf_threeUnitZModEleven]
  · rw [evalAlg1_fieldMuls, ZMod.card, orderOf_threeUnitZModEleven]

/-- **Example 7 preprocessing tables (`main.tex` lines 369–384)**: on `(ZMod 11, 2, 3)`,
`distinctGcds = {1, 2}`, `G₁ = {1, 3, 5, 7, 9}`, `G₂ = {2, 4, 6, 8, 10}`, the `λ-exp` table equals
`[3, 3, 5, 9, 1, 5, 9, 4, 4, 1]` in `ZMod 11`, `nbygcd 1 = 2`, and `nbygcd 2 = 1`. -/
theorem example7_buckets_and_tables :
    distinctGcds 2 threeUnitZModEleven = {1, 2} ∧
      gcdBucket 2 threeUnitZModEleven 1 = {1, 3, 5, 7, 9} ∧
      gcdBucket 2 threeUnitZModEleven 2 = {2, 4, 6, 8, 10} ∧
      (List.range' 1 10).map
        (fun i ↦ ((alg2Step4LambdaExp 2 threeUnitZModEleven
          (alg2Step1Gcdiv 2 threeUnitZModEleven).val).val i : ZMod 11)) =
        [3, 3, 5, 9, 1, 5, 9, 4, 4, 1] ∧
      (alg2Step5Nbygcd 2 threeUnitZModEleven).val 1 = 2 ∧
      (alg2Step5Nbygcd 2 threeUnitZModEleven).val 2 = 1 := by
  refine ⟨by rw [distinctGcds_def, orderOf_threeUnitZModEleven]; decide,
    by rw [gcdBucket_def, orderOf_threeUnitZModEleven]; decide,
    by rw [gcdBucket_def, orderOf_threeUnitZModEleven]; decide,
    by simp only [alg2Step4LambdaExp_val, alg2Step1Gcdiv_val]; decide, rfl, rfl⟩

/-- Single `(t, g)` Step-6 bucket increment on the Example 7 instance `(ZMod 11, 2, 3)`. -/
@[expose] noncomputable def example7StepDelta (t g : ℕ) : ℕ :=
  (evalAlg2BucketStep (ZMod 11) (gcdBucket 2 threeUnitZModEleven)
    (alg2Step4LambdaExp 2 threeUnitZModEleven (alg2Step1Gcdiv 2 threeUnitZModEleven).val).val
    (alg2Step5Nbygcd 2 threeUnitZModEleven).val (zmodUnitOfNat 11 t) g).val

/-- Running `count` after executing the `(t, g)` pairs in `pairs` during Step 6 of Example 7. -/
@[expose] noncomputable def example7RunningCount (pairs : List (ℕ × ℕ)) : ℕ :=
  (pairs.map fun p ↦ example7StepDelta p.1 p.2).sum

/-- Ordered list of all `20` `(t, g)` pairs (`1 ≤ t < 11`, `g ∈ [1, 2]`) visited in Step 6 of
Example 7. -/
@[expose] def example7AllPairs : List (ℕ × ℕ) := (List.range' 1 10).flatMap fun t ↦ [(t, 1), (t, 2)]

/-- **Example 7 Step-6 trace checkpoints (`main.tex` lines 385–408)**: verifies running `count` at
`(t=1, g=1) ↦ 10`, `(t=1, g=2) ↦ 130`, `(t=2, g=1) ↦ 140`, `(t=2, g=2) ↦ 140`, `(t=3, g=1) ↦ 150`,
`(t=9, g=2) ↦ 690`, `(t=10, g=1) ↦ 700`, and `(t=10, g=2) ↦ 700`. -/
theorem example7_checkpoints :
    example7RunningCount (example7AllPairs.take 1) = 10 ∧
      example7RunningCount (example7AllPairs.take 2) = 130 ∧
      example7RunningCount (example7AllPairs.take 3) = 140 ∧
      example7RunningCount (example7AllPairs.take 4) = 140 ∧
      example7RunningCount (example7AllPairs.take 5) = 150 ∧
      example7RunningCount (example7AllPairs.take 18) = 690 ∧
      example7RunningCount (example7AllPairs.take 19) = 700 ∧
      example7RunningCount example7AllPairs = 700 := by
  have hdelta : ∀ t g, example7StepDelta t g =
      ∑ k ∈ (Finset.Icc 1 10).filter (fun i ↦ Nat.gcd 2 i = g),
        if (zmodUnitOfNat 11 t) ^ (2 / g) * threeUnitZModEleven ^ (k / Nat.gcd 2 k) = 1 then
          11 ^ g - 1 else 0 := fun t g ↦ by
    simp [example7StepDelta, evalAlg2BucketStep_def, gcdBucket_def, orderOf_threeUnitZModEleven,
      ZMod.card]
  simp only [example7RunningCount, example7AllPairs, hdelta]; decide

/-- **Example 7 complexity (`main.tex` lines 405–418)**: on `(ZMod 11, 2, 3)`, `evalAlg2` and
`evalAlg2Prime` return `8` with `gcdOps = 10`, `bucketOps = 20`, `intDivs = 2`, `fieldExps = 30`
(`2 * 30 < 200`), `fieldMuls = 100`, `natExps = 15`, and `addSubs = 30`. -/
theorem example7_evalAlg2 :
    (evalAlg2 (ZMod 11) 2 threeUnitZModEleven).val = 8 ∧
      (evalAlg2Prime 11 2 threeUnitZModEleven).val = 8 ∧
      (evalAlg2 (ZMod 11) 2 threeUnitZModEleven).cost.gcdOps = 10 ∧
      (evalAlg2 (ZMod 11) 2 threeUnitZModEleven).cost.bucketOps = 20 ∧
      (evalAlg2 (ZMod 11) 2 threeUnitZModEleven).cost.intDivs = 2 ∧
      (evalAlg2 (ZMod 11) 2 threeUnitZModEleven).cost.fieldExps = 30 ∧
      (evalAlg2 (ZMod 11) 2 threeUnitZModEleven).cost.fieldMuls = 100 ∧
      (evalAlg2 (ZMod 11) 2 threeUnitZModEleven).cost.natExps = 15 ∧
      (evalAlg2 (ZMod 11) 2 threeUnitZModEleven).cost.addSubs = 30 ∧
      2 * (evalAlg2 (ZMod 11) 2 threeUnitZModEleven).cost.fieldExps <
        (evalDirect (ZMod 11) 2 threeUnitZModEleven).cost.fieldExps := by
  have hval : (evalAlg2 (ZMod 11) 2 threeUnitZModEleven).val = 8 := by
    rw [evalAlg2_val_eq_card (ZMod 11) (by decide) threeUnitZModEleven,
      card_thirdCategoryNecklace_zmod_eleven_two]
  have hdcard : (distinctGcds 2 threeUnitZModEleven).card = 2 := by
    rw [example7_buckets_and_tables.1]; decide
  have hfe : (evalAlg2 (ZMod 11) 2 threeUnitZModEleven).cost.fieldExps = 30 := by
    rw [evalAlg2_fieldExps, ZMod.card, orderOf_threeUnitZModEleven, hdcard]
  have hne : (evalAlg2 (ZMod 11) 2 threeUnitZModEleven).cost.natExps = 15 := by
    rw [evalAlg2_natExps_eq_evalDirect, example6_evalDirect.2.2.2.1]
  refine ⟨hval, by rw [evalAlg2Prime_eq_evalAlg2, hval],
    by rw [evalAlg2_gcdOps, orderOf_threeUnitZModEleven],
    by rw [evalAlg2_bucketOps, hdcard, orderOf_threeUnitZModEleven],
    by rw [evalAlg2_intDivs, hdcard], hfe,
    by rw [evalAlg2_fieldMuls, ZMod.card, orderOf_threeUnitZModEleven], hne,
    by rw [evalAlg2_addSubs_eq_two_mul_natExps, hne],
    by rw [hfe, example6_evalDirect.2.1]; decide⟩

end ConcreteExamples

end Papers.arxiv_1808_03155

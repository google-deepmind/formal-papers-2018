module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis Bright, Dragomir Z. Djokovic, Ilias
   Kotsireas, Vijay Ganesh, "A SAT+CAS Approach to Finding Good Matrices: New Examples and
   Counterexamples", arXiv:1811.05094v1 (2018-11-13), https://arxiv.org/abs/1811.05094v1, DOI:
   https://doi.org/10.1609/aaai.v33i01.33011435. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1811_05094.Equivalence
public import Papers.arxiv_1811_05094.ProductTheorem
public import PaperLib.Combinatorics.BooleanFunction.CNFFormula
public import PaperLib.Combinatorics.BooleanFunction.Literal

/-!
# Programmatic SAT Encoding, Enumeration Pipeline, and Parity CNF Clauses

Formalization of the Boolean SAT encoding (Section 3), programmatic callback Steps 3–6, four-step
enumeration pipeline (Section 4), frequency and pair-matching optimizations, and uncompression and
parity CNF clauses from Bright, Đoković, Kotsireas, and Ganesh (`arXiv:1811.05094v1`).

## Main declarations

1. **Boolean encoding and `2(n+1)`-variable symmetry reduction**:
   - `boolToPmOne`, `pmOneToBool`, `varIdx`, `decodeSeq`, `decodeQuad`, `encodeQuad`.
   - `eqVarClauses`, `neqVarClauses`, `normSymmFormula`, `normSymmFormula_iff`.
   - `halfVarIdx`, `halfAssignToFull`, `fullAssignToHalf`, `halfAssignEquivSkewSymm`,
     `halfAssignToFull_normSymm_iff`.
2. **Programmatic SAT callback Steps 3–6**:
   - `blockSeqClause`, `blockPairClause`, `blockTripleClause`, `blockQuadClause`.
   - `callbackStep3_sound`, `callbackStep4_sound`, `callbackStep5_sound`,
     `callbackStep6_blocking_sound`, `callbackStep6_psd_iff`.
3. **Enumeration pipeline Steps 1–3 and Section 4 (Optimizations)**:
   - `step1RowSums`, `step1RowSumsFinset`, `step1CoordSet`, `skewCompressedSet`,
     `symmCompressedSet`, `compressedQuadSet`, `enumerationPipeline_complete`.
   - `forall_seqPSD_le_four_mul_iff_pos_half`, `sum_seqPSD_threeCompress_iff_seqPAF`,
     `compressedQuadSet_iff_seqPAF`, `compressedQuadSet_iff_pair_match`,
     `compressedQuadSet_iff_paf_pair_match`.
4. **Uncompression and parity CNF clauses**:
   - `threeCompressEntryClauses`, `threeCompressSeqFormula`, `threeCompressQuadFormula`.
   - `parity3Clauses`, `parity3Clauses_iff`, `parity3Clauses_odd_true_iff`,
     `IsGoodDefiningRows.satisfies_parity3Clauses`.
   - `parity5Vars`, `parity5ClausesOddNeg`, `parity5ClausesEvenNeg`,
     `IsGoodDefiningRows.satisfies_parity5ClausesOddNeg`,
     `IsGoodDefiningRows.not_satisfies_parity5ClausesEvenNeg`,
     `not_forall_parity5ClausesEvenNeg`, `erratum2_witness_order3`.

## Source correspondence

- `good.tex` (`arXiv:1811.05094v1`):
  - Section 3 (lines 521–576): Boolean encoding and programmatic callback Steps 1–6.
  - Section 4 (lines 640–770): Steps 1–4 enumeration pipeline, `3`-compression CNF, and parity CNF.
  - Section 4 (lines 812–842): half-range PSD symmetry, Step 3 pair splitting, and compressed PAF.

## Formalization notes

See `README.md` (`## Formalization Notes`, Notes 1–2) for the two Section 4 (Step 4) parity CNF
statement discrepancies (`good.tex` line 756 vs. lines 759–762 for `parity3Clauses`, and lines
768–769 for even- vs. odd-negated length-5 parity clauses).
-/

public section
namespace Papers.arxiv_1811_05094
open BooleanFunction
open scoped BigOperators

/-! ### 1. Boolean-to-`{±1}` Encoding and Reduced `2(n+1)` Symmetry Space -/
section BoolEncoding

/-- Map `Bool` to `{±1} ⊂ ℤ`: `true ↦ 1`, `false ↦ -1`. -/
@[expose] def boolToPmOne (b : Bool) : ℤ := if b then 1 else -1
theorem boolToPmOne_def (b : Bool) : boolToPmOne b = if b then 1 else -1 := rfl
@[simp, grind =] theorem boolToPmOne_true : boolToPmOne true = 1 := rfl
@[simp, grind =] theorem boolToPmOne_false : boolToPmOne false = -1 := rfl
theorem boolToPmOne_isPmOne (b : Bool) :
    boolToPmOne b = 1 ∨ boolToPmOne b = -1 := by cases b <;> simp
@[simp, grind =] theorem barZMod2_boolToPmOne (b : Bool) :
    barZMod2 (boolToPmOne b) = if b then 0 else 1 := by cases b <;> decide
theorem boolToPmOne_injective : Function.Injective boolToPmOne :=
  fun a b h ↦ by cases a <;> cases b <;> simp_all
@[simp, grind =] theorem boolToPmOne_eq_iff (b₁ b₂ : Bool) :
    boolToPmOne b₁ = boolToPmOne b₂ ↔ b₁ = b₂ := boolToPmOne_injective.eq_iff
@[simp, grind =] theorem boolToPmOne_not (b : Bool) :
    boolToPmOne (!b) = -boolToPmOne b := by cases b <;> rfl
private lemma boolToPmOne_eq_one_iff (b) : boolToPmOne b = 1 ↔ b = true := by cases b <;> decide
private lemma boolToPmOne_eq_neg_iff (a b) :
    boolToPmOne a = -boolToPmOne b ↔ a ≠ b := by cases a <;> cases b <;> decide

/-- Map `{±1} ⊂ ℤ` to `Bool`: `1 ↦ true`, `-1 ↦ false`. -/
@[expose] def pmOneToBool (x : ℤ) : Bool := decide (x = 1)
theorem pmOneToBool_def (x : ℤ) : pmOneToBool x = decide (x = 1) := rfl
@[simp, grind =] theorem pmOneToBool_one : pmOneToBool 1 = true := rfl
@[simp, grind =] theorem pmOneToBool_neg_one : pmOneToBool (-1) = false := rfl
@[simp, grind =] theorem boolToPmOne_pmOneToBool {x : ℤ} (hx : x = 1 ∨ x = -1) :
    boolToPmOne (pmOneToBool x) = x := by rcases hx with rfl | rfl <;> rfl
@[simp, grind =] theorem pmOneToBool_boolToPmOne (b : Bool) :
    pmOneToBool (boolToPmOne b) = b := by cases b <;> rfl

/-- Variable index in `Fin (4 * n)` for entry `j : Fin n` of row `r : Fin 4`. -/
@[expose] def varIdx (n : ℕ) (r : Fin 4) (j : Fin n) : Fin (4 * n) := finProdFinEquiv (r, j)
theorem varIdx_def (n : ℕ) (r : Fin 4) (j : Fin n) : varIdx n r j = finProdFinEquiv (r, j) := rfl
theorem varIdx_injective (n : ℕ) :
    Function.Injective (fun p : Fin 4 × Fin n ↦ varIdx n p.1 p.2) := finProdFinEquiv.injective
@[simp, grind =] theorem varIdx_eq_iff {n : ℕ} {r₁ r₂ : Fin 4} {j₁ j₂ : Fin n} :
    varIdx n r₁ j₁ = varIdx n r₂ j₂ ↔ r₁ = r₂ ∧ j₁ = j₂ := by simp [varIdx_def]

/-- Decode row `r : Fin 4` of a `4n`-variable Boolean assignment as a `{±1}`-sequence. -/
@[expose] def decodeSeq {n : ℕ} (z : Fin (4 * n) → Bool) (r : Fin 4) : Fin n → ℤ :=
  fun j ↦ boolToPmOne (z (varIdx n r j))
theorem decodeSeq_def {n : ℕ} (z : Fin (4 * n) → Bool) (r : Fin 4) :
    decodeSeq z r = fun j ↦ boolToPmOne (z (varIdx n r j)) := rfl
@[simp, grind =] theorem decodeSeq_apply {n : ℕ} (z : Fin (4 * n) → Bool) (r : Fin 4)
    (j : Fin n) : decodeSeq z r j = boolToPmOne (z (varIdx n r j)) := rfl
theorem decodeSeq_isPmOneSeq {n : ℕ} (z : Fin (4 * n) → Bool) (r : Fin 4) :
    IsPmOneSeq (decodeSeq z r) := isPmOneSeq_iff.mpr fun _ ↦ boolToPmOne_isPmOne _

/-- Decode a `4n`-variable Boolean assignment as `(a, b, c, d)`. -/
@[expose] def decodeQuad {n : ℕ} (z : Fin (4 * n) → Bool) :
    (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) :=
  (decodeSeq z 0, decodeSeq z 1, decodeSeq z 2, decodeSeq z 3)
theorem decodeQuad_def {n : ℕ} (z : Fin (4 * n) → Bool) :
    decodeQuad z = (decodeSeq z 0, decodeSeq z 1, decodeSeq z 2, decodeSeq z 3) := rfl
private lemma decodeQuad_vec {n : ℕ} (z : Fin (4 * n) → Bool) (r : Fin 4) :
    ![(decodeQuad z).1, (decodeQuad z).2.1, (decodeQuad z).2.2.1, (decodeQuad z).2.2.2] r =
      decodeSeq z r := by fin_cases r <;> rfl

/-- Encode a quadruple `(a, b, c, d)` as a `4n`-variable Boolean assignment. -/
@[expose] def encodeQuad {n : ℕ}
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) : Fin (4 * n) → Bool :=
  fun v ↦ let p := finProdFinEquiv.symm v; pmOneToBool (![q.1, q.2.1, q.2.2.1, q.2.2.2] p.1 p.2)
theorem encodeQuad_def {n : ℕ} (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :
    encodeQuad q = fun v ↦ let p := finProdFinEquiv.symm v
      pmOneToBool (![q.1, q.2.1, q.2.2.1, q.2.2.2] p.1 p.2) := rfl
@[simp, grind =] theorem encodeQuad_varIdx {n : ℕ}
    (q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) (r : Fin 4) (j : Fin n) :
    encodeQuad q (varIdx n r j) = pmOneToBool (![q.1, q.2.1, q.2.2.1, q.2.2.2] r j) := by
  simp [encodeQuad_def, varIdx_def]
theorem decodeQuad_encodeQuad {n : ℕ}
    {q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)} (ha : IsPmOneSeq q.1)
    (hb : IsPmOneSeq q.2.1) (hc : IsPmOneSeq q.2.2.1) (hd : IsPmOneSeq q.2.2.2) :
    decodeQuad (encodeQuad q) = q := by
  have hs : ∀ (r : Fin 4) (s : Fin n → ℤ), IsPmOneSeq s →
      (∀ j, ![q.1, q.2.1, q.2.2.1, q.2.2.2] r j = s j) → decodeSeq (encodeQuad q) r = s := by
    intro r s hs' he; ext j; rw [decodeSeq_apply, encodeQuad_varIdx, he j]
    exact boolToPmOne_pmOneToBool (isPmOneSeq_iff.mp hs' j)
  rcases q with ⟨a, b, c, d⟩; exact Prod.ext (hs 0 a ha fun _ ↦ rfl)
    (Prod.ext (hs 1 b hb fun _ ↦ rfl) (Prod.ext (hs 2 c hc fun _ ↦ rfl) (hs 3 d hd fun _ ↦ rfl)))
@[simp, grind =] theorem encodeQuad_decodeQuad {n : ℕ} (z : Fin (4 * n) → Bool) :
    encodeQuad (decodeQuad z) = z := by
  ext v; obtain ⟨⟨r, j⟩, rfl⟩ := finProdFinEquiv.surjective v
  change encodeQuad (decodeQuad z) (varIdx n r j) = z (varIdx n r j)
  rw [encodeQuad_varIdx, decodeQuad_vec, decodeSeq_apply, pmOneToBool_boolToPmOne]

/-- Two 2-clauses encoding `z u = z v`. -/
@[expose] def eqVarClauses {d : ℕ} (u v : Fin d) : Finset (Finset (Literal d)) :=
  {{⟨u, false⟩, ⟨v, true⟩}, {⟨u, true⟩, ⟨v, false⟩}}
theorem eqVarClauses_def {d : ℕ} (u v : Fin d) :
    eqVarClauses u v = {{⟨u, false⟩, ⟨v, true⟩}, {⟨u, true⟩, ⟨v, false⟩}} := rfl
/-- Two 2-clauses encoding `z u ≠ z v`. -/
@[expose] def neqVarClauses {d : ℕ} (u v : Fin d) : Finset (Finset (Literal d)) :=
  {{⟨u, true⟩, ⟨v, true⟩}, {⟨u, false⟩, ⟨v, false⟩}}
theorem neqVarClauses_def {d : ℕ} (u v : Fin d) :
    neqVarClauses u v = {{⟨u, true⟩, ⟨v, true⟩}, {⟨u, false⟩, ⟨v, false⟩}} := rfl
theorem eqVarClauses_iff {d : ℕ} (u v : Fin d) (z : Fin d → Bool) :
    (∀ C ∈ eqVarClauses u v, evalClause C z = true) ↔ z u = z v := by
  simp only [eqVarClauses_def, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq, evalClause_eq_true_iff, Literal.eval_eq_true_iff, exists_eq_or_imp, exists_eq_left]
  cases z u <;> cases z v <;> simp
theorem neqVarClauses_iff {d : ℕ} (u v : Fin d) (z : Fin d → Bool) :
    (∀ C ∈ neqVarClauses u v, evalClause C z = true) ↔ z u ≠ z v := by
  simp only [neqVarClauses_def, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq, evalClause_eq_true_iff, Literal.eval_eq_true_iff, exists_eq_or_imp, exists_eq_left]
  cases z u <;> cases z v <;> simp

/-- Symmetry CNF clauses on `Fin (4 * n)` for odd `n`. -/
def normSymmFormula (n : ℕ) (hn : Odd n) : Finset (Finset (Literal (4 * n))) :=
  (Finset.univ.image fun r : Fin 4 ↦ {⟨varIdx n r ⟨0, hn.pos⟩, true⟩}) ∪
  (Finset.univ.biUnion fun k : Fin (n / 2) ↦ neqVarClauses (varIdx n 0 ⟨k.1 + 1, by
    have := k.2; omega⟩) (varIdx n 0 ⟨n - (k.1 + 1), by have := k.2; omega⟩)) ∪
  (({1, 2, 3} : Finset (Fin 4)).biUnion fun r ↦ Finset.univ.biUnion fun k : Fin (n / 2) ↦
    eqVarClauses (varIdx n r ⟨k.1 + 1, by have := k.2; omega⟩)
      (varIdx n r ⟨n - (k.1 + 1), by have := k.2; omega⟩))
theorem normSymmFormula_def (n : ℕ) (hn : Odd n) : normSymmFormula n hn =
    (Finset.univ.image fun r : Fin 4 ↦ {⟨varIdx n r ⟨0, hn.pos⟩, true⟩}) ∪
    (Finset.univ.biUnion fun k : Fin (n / 2) ↦ neqVarClauses (varIdx n 0 ⟨k.1 + 1, by
      have := k.2; omega⟩) (varIdx n 0 ⟨n - (k.1 + 1), by have := k.2; omega⟩)) ∪
    (({1, 2, 3} : Finset (Fin 4)).biUnion fun r ↦ Finset.univ.biUnion fun k : Fin (n / 2) ↦
      eqVarClauses (varIdx n r ⟨k.1 + 1, by have := k.2; omega⟩)
        (varIdx n r ⟨n - (k.1 + 1), by have := k.2; omega⟩)) := by rfl
private lemma forall_half_clauses {n : ℕ} (hn : Odd n)
    (f : Fin n → Fin n → Finset (Finset (Literal (4 * n)))) (P : Fin n → Fin n → Prop)
    (z : Fin (4 * n) → Bool) (hf : ∀ i j, (∀ C ∈ f i j, evalClause C z = true) ↔ P i j) :
    (∀ C ∈ Finset.univ.biUnion fun k : Fin (n / 2) ↦ f ⟨k.1 + 1, by have := k.2; omega⟩
      ⟨n - (k.1 + 1), by have := k.2; omega⟩, evalClause C z = true) ↔
      ∀ (i : ℕ) (hi : i < n) (hi1 : 1 ≤ i), 2 * i < n → P ⟨i, hi⟩ ⟨n - i, by omega⟩ := by
  have h2m : 2 * (n / 2) + 1 = n := by obtain ⟨m, rfl⟩ := hn; omega
  simp_rw [Finset.mem_biUnion, Finset.mem_univ, true_and, forall_exists_index,
    forall_comm (α := Finset (Literal (4 * n))), hf]
  exact ⟨fun h i hi hi1 h2i ↦ by
    simpa [show (⟨i - 1 + 1, by omega⟩ : Fin n) = ⟨i, hi⟩ from Fin.ext (by dsimp; omega),
      show (⟨n - (i - 1 + 1), by omega⟩ : Fin n) = ⟨n - i, by omega⟩ from
        Fin.ext (by dsimp; omega)] using h ⟨i - 1, by omega⟩,
    fun h k ↦ h (k.1 + 1) (by omega) (by omega) (by omega)⟩
/-- `z` satisfies `normSymmFormula n hn` iff `decodeQuad z` is a normalized search quadruple. -/
theorem normSymmFormula_iff (n : ℕ) (hn : Odd n) (z : Fin (4 * n) → Bool) :
    (∀ C ∈ normSymmFormula n hn, evalClause C z = true) ↔
      IsNormalizedSearchQuadruple hn (decodeQuad z).1 (decodeQuad z).2.1
        (decodeQuad z).2.2.1 (decodeQuad z).2.2.2 := by
  rw [normSymmFormula_def, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion,
    isNormalizedSearchQuadruple_iff, isSkewSeq_iff_half hn,
    isSymmSeq_iff_half hn, isSymmSeq_iff_half hn, isSymmSeq_iff_half hn]
  simp only [Finset.mem_union, or_imp, forall_and]
  have h0 : (∀ C ∈ Finset.univ.image (fun r : Fin 4 ↦ {⟨varIdx n r ⟨0, hn.pos⟩, true⟩}),
      evalClause C z = true) ↔ ∀ r : Fin 4, z (varIdx n r ⟨0, hn.pos⟩) = true := by
    simp [evalClause_eq_true_iff]
  rw [h0, forall_half_clauses hn _ _ z
      (fun i j ↦ neqVarClauses_iff (varIdx n 0 i) (varIdx n 0 j) z),
    forall_half_clauses hn _ _ z (fun i j ↦ eqVarClauses_iff (varIdx n 1 i) (varIdx n 1 j) z),
    forall_half_clauses hn _ _ z (fun i j ↦ eqVarClauses_iff (varIdx n 2 i) (varIdx n 2 j) z),
    forall_half_clauses hn _ _ z (fun i j ↦ eqVarClauses_iff (varIdx n 3 i) (varIdx n 3 j) z)]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, decodeQuad_def, decodeSeq_apply, boolToPmOne_eq_one_iff,
    boolToPmOne_eq_neg_iff, boolToPmOne_eq_iff, decodeSeq_isPmOneSeq, true_and]; tauto

/-- For odd `n`, the half-range encoding uses `4 * (n / 2 + 1) = 2 * (n + 1)` variables. -/
theorem four_mul_half_add_one_eq {n : ℕ} (hn : Odd n) : 4 * (n / 2 + 1) = 2 * (n + 1) := by
  obtain ⟨m, rfl⟩ := hn; omega
/-- Variable index in the reduced `2(n+1)`-variable encoding `Fin (4 * (n / 2 + 1))`. -/
@[expose] def halfVarIdx (n : ℕ) (r : Fin 4) (i : Fin (n / 2 + 1)) : Fin (4 * (n / 2 + 1)) :=
  varIdx (n / 2 + 1) r i
theorem halfVarIdx_def (n : ℕ) (r : Fin 4) (i : Fin (n / 2 + 1)) :
    halfVarIdx n r i = varIdx (n / 2 + 1) r i := rfl

/-- Expand a reduced `2(n+1)`-variable assignment (`0 ≤ i ≤ n / 2`) into `4n` variables. -/
def halfAssignToFull {n : ℕ} (_hn : Odd n) (y : Fin (4 * (n / 2 + 1)) → Bool) :
    Fin (4 * n) → Bool := fun v ↦ let p := finProdFinEquiv.symm v
  if hj : p.2.1 ≤ n / 2 then y (halfVarIdx n p.1 ⟨p.2.1, Nat.lt_succ_of_le hj⟩)
  else if p.1 = 0 then !(y (halfVarIdx n 0 ⟨n - p.2.1, by omega⟩))
  else y (halfVarIdx n p.1 ⟨n - p.2.1, by omega⟩)
theorem halfAssignToFull_def {n : ℕ} (hn : Odd n) (y : Fin (4 * (n / 2 + 1)) → Bool) :
    halfAssignToFull hn y = fun v ↦ let p := finProdFinEquiv.symm v
      if hj : p.2.1 ≤ n / 2 then y (halfVarIdx n p.1 ⟨p.2.1, Nat.lt_succ_of_le hj⟩)
      else if p.1 = 0 then !(y (halfVarIdx n 0 ⟨n - p.2.1, by omega⟩))
      else y (halfVarIdx n p.1 ⟨n - p.2.1, by omega⟩) := by rfl
@[simp] private lemma halfAssignToFull_varIdx {n : ℕ} (hn : Odd n)
    (y : Fin (4 * (n / 2 + 1)) → Bool) (r : Fin 4) (j : Fin n) :
    halfAssignToFull hn y (varIdx n r j) = if hj : j.1 ≤ n / 2 then y (halfVarIdx n r ⟨j.1,
      Nat.lt_succ_of_le hj⟩) else if r = 0 then !(y (halfVarIdx n 0 ⟨n - j.1, by omega⟩))
      else y (halfVarIdx n r ⟨n - j.1, by omega⟩) := by
  rw [halfAssignToFull_def, varIdx_def]; simp only [Equiv.symm_apply_apply]

/-- Restrict a `4n`-variable assignment to the `2(n+1)` half-range variables (`0 ≤ i ≤ n / 2`). -/
def fullAssignToHalf {n : ℕ} (hn : Odd n) (z : Fin (4 * n) → Bool) :
    Fin (4 * (n / 2 + 1)) → Bool := fun w ↦ let p := finProdFinEquiv.symm w
  z (varIdx n p.1 ⟨p.2.1, by have := p.2.2; have := hn.pos; omega⟩)
theorem fullAssignToHalf_def {n : ℕ} (hn : Odd n) (z : Fin (4 * n) → Bool) :
    fullAssignToHalf hn z = fun w ↦ let p := finProdFinEquiv.symm w
      z (varIdx n p.1 ⟨p.2.1, by have := p.2.2; have := hn.pos; omega⟩) := by rfl
@[simp] private lemma fullAssignToHalf_halfVarIdx {n : ℕ} (hn : Odd n) (z : Fin (4 * n) → Bool)
    (r : Fin 4) (i : Fin (n / 2 + 1)) : fullAssignToHalf hn z (halfVarIdx n r i) =
      z (varIdx n r ⟨i.1, by have := i.2; have := hn.pos; omega⟩) := by
  rw [fullAssignToHalf_def, halfVarIdx_def, varIdx_def]; simp only [Equiv.symm_apply_apply]
@[simp] theorem fullAssignToHalf_halfAssignToFull {n : ℕ} (hn : Odd n)
    (y : Fin (4 * (n / 2 + 1)) → Bool) : fullAssignToHalf hn (halfAssignToFull hn y) = y := by
  ext w; obtain ⟨⟨r, i⟩, rfl⟩ := finProdFinEquiv.surjective w
  change fullAssignToHalf hn (halfAssignToFull hn y) (halfVarIdx n r i) = y (halfVarIdx n r i)
  simp [Nat.le_of_lt_succ i.isLt]
theorem halfAssignToFull_injective {n : ℕ} (hn : Odd n) :
    Function.Injective (halfAssignToFull hn) :=
  fun _ _ h ↦ by simpa using congrArg (fullAssignToHalf hn) h
theorem halfAssignToFull_skew_symm {n : ℕ} (hn : Odd n) {y : Fin (4 * (n / 2 + 1)) → Bool}
    (hy0 : y (halfVarIdx n 0 0) = true) :
    IsSkewSeq (decodeQuad (halfAssignToFull hn y)).1 ∧
      IsSymmSeq (decodeQuad (halfAssignToFull hn y)).2.1 ∧
      IsSymmSeq (decodeQuad (halfAssignToFull hn y)).2.2.1 ∧
      IsSymmSeq (decodeQuad (halfAssignToFull hn y)).2.2.2 := by
  have h2m : 2 * (n / 2) + 1 = n := by obtain ⟨m, rfl⟩ := hn; omega
  have hs : ∀ r : Fin 4, r ≠ 0 → IsSymmSeq (decodeSeq (halfAssignToFull hn y) r) := fun r hr ↦
    (isSymmSeq_iff_half hn).mpr fun i _ _ h2i ↦ by simp [show i ≤ n / 2 by omega, show
      ¬ n - i ≤ n / 2 by omega, hr, show (⟨n - (n - i), by omega⟩ : Fin (n / 2 + 1)) =
      ⟨i, by omega⟩ from Fin.ext (by dsimp; omega)]
  rw [decodeQuad_def]; refine ⟨(isSkewSeq_iff_half hn).mpr ⟨by simp [hy0], fun i _ _ h2i ↦ by
    simp [show i ≤ n / 2 by omega, show ¬ n - i ≤ n / 2 by omega, show (⟨n - (n - i),
      by omega⟩ : Fin (n / 2 + 1)) = ⟨i, by omega⟩ from Fin.ext (by dsimp; omega)]⟩,
    hs 1 (by decide), hs 2 (by decide), hs 3 (by decide)⟩
theorem halfAssignToFull_fullAssignToHalf {n : ℕ} (hn : Odd n) {z : Fin (4 * n) → Bool}
    (hsk : IsSkewSeq (decodeQuad z).1) (hbs : IsSymmSeq (decodeQuad z).2.1)
    (hcs : IsSymmSeq (decodeQuad z).2.2.1) (hds : IsSymmSeq (decodeQuad z).2.2.2) :
    fullAssignToHalf hn z (halfVarIdx n 0 0) = true ∧
      halfAssignToFull hn (fullAssignToHalf hn z) = z := by
  have h2m : 2 * (n / 2) + 1 = n := by obtain ⟨m, rfl⟩ := hn; omega
  obtain ⟨ha0, hask⟩ := (isSkewSeq_iff_half hn).mp hsk
  refine ⟨by simpa [decodeQuad_def, boolToPmOne_eq_one_iff] using ha0, ?_⟩
  ext v; obtain ⟨⟨r, j⟩, rfl⟩ := finProdFinEquiv.surjective v
  change halfAssignToFull hn (fullAssignToHalf hn z) (varIdx n r j) = z (varIdx n r j)
  rw [halfAssignToFull_varIdx]; split_ifs with hj hr
  · simp
  · subst hr; have h := hask (n - j.1) (by omega) (by omega) (by omega)
    simp only [show (⟨n - (n - j.1), by omega⟩ : Fin n) = j from Fin.ext (by dsimp; omega),
      decodeQuad_def, decodeSeq_apply, boolToPmOne_eq_neg_iff] at h
    rw [fullAssignToHalf_halfVarIdx]
    cases h1 : z (varIdx n 0 ⟨n - j.1, by omega⟩) <;> cases h2 : z (varIdx n 0 j) <;> simp_all
  · have hs : ∀ {r' : Fin 4}, IsSymmSeq (decodeSeq z r') →
        z (varIdx n r' ⟨n - j.1, by omega⟩) = z (varIdx n r' j) := fun h ↦ by
      simpa [show (⟨n - (n - j.1), by omega⟩ : Fin n) = j from Fin.ext (by dsimp; omega),
        decodeSeq_apply] using (isSymmSeq_iff_half hn).mp h (n - j.1) (by omega) (by omega)
          (by omega)
    rw [fullAssignToHalf_halfVarIdx]
    fin_cases r <;> [exact absurd rfl hr; exact hs hbs; exact hs hcs; exact hs hds]
/-- Bijection between reduced `2(n+1)`-variable assignments (`a_0 = true`) and skew/symmetric
`4n`-variable assignments. -/
def halfAssignEquivSkewSymm {n : ℕ} (hn : Odd n) :
    { y : Fin (4 * (n / 2 + 1)) → Bool // y (halfVarIdx n 0 0) = true } ≃
      { z : Fin (4 * n) → Bool // IsSkewSeq (decodeQuad z).1 ∧ IsSymmSeq (decodeQuad z).2.1 ∧
        IsSymmSeq (decodeQuad z).2.2.1 ∧ IsSymmSeq (decodeQuad z).2.2.2 } where
  toFun y := ⟨halfAssignToFull hn y.1, halfAssignToFull_skew_symm hn y.2⟩
  invFun z := ⟨fullAssignToHalf hn z.1,
    (halfAssignToFull_fullAssignToHalf hn z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2).1⟩
  left_inv y := Subtype.ext (fullAssignToHalf_halfAssignToFull hn y.1)
  right_inv z := Subtype.ext
    (halfAssignToFull_fullAssignToHalf hn z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2).2
theorem halfAssignToFull_normSymm_iff {n : ℕ} (hn : Odd n) (y : Fin (4 * (n / 2 + 1)) → Bool) :
    (∀ C ∈ normSymmFormula n hn, evalClause C (halfAssignToFull hn y) = true) ↔
      ∀ r : Fin 4, y (halfVarIdx n r 0) = true := by
  rw [normSymmFormula_iff, isNormalizedSearchQuadruple_iff]
  refine ⟨fun h r ↦ ?_, fun hy ↦ ?_⟩
  · have hr0 : decodeSeq (halfAssignToFull hn y) r ⟨0, hn.pos⟩ = 1 := by
      rw [decodeQuad_def] at h; fin_cases r <;> [exact ((isSkewSeq_iff_half hn).mp
        h.2.2.2.2.1).1; exact h.2.2.2.2.2.2.2.2.1; exact h.2.2.2.2.2.2.2.2.2.1;
        exact h.2.2.2.2.2.2.2.2.2.2]
    simpa [boolToPmOne_eq_one_iff] using hr0
  · obtain ⟨hsk, hbs, hcs, hds⟩ := halfAssignToFull_skew_symm hn (hy 0)
    have h0 : ∀ r : Fin 4, decodeSeq (halfAssignToFull hn y) r ⟨0, hn.pos⟩ = 1 :=
      fun r ↦ by simp [hy r]
    exact ⟨decodeSeq_isPmOneSeq _ 0, decodeSeq_isPmOneSeq _ 1, decodeSeq_isPmOneSeq _ 2,
      decodeSeq_isPmOneSeq _ 3, hsk, hbs, hcs, hds, h0 1, h0 2, h0 3⟩

end BoolEncoding

/-! ### 2. Programmatic SAT Callback Steps 1–6 -/
section ProgrammaticSAT

/-- Blocking clause `¬x_0^cur ∨ ... ∨ ¬x_{n-1}^cur` for sequence `x` on block `r`. -/
def blockSeqClause (n : ℕ) (r : Fin 4) (x : Fin n → ℤ) : Finset (Literal (4 * n)) :=
  Finset.univ.image fun j : Fin n ↦ ⟨varIdx n r j, !(pmOneToBool (x j))⟩
theorem blockSeqClause_def (n : ℕ) (r : Fin 4) (x : Fin n → ℤ) : blockSeqClause n r x =
    Finset.univ.image fun j : Fin n ↦ ⟨varIdx n r j, !(pmOneToBool (x j))⟩ := by rfl
/-- Blocking clause forbidding `(x, y)` on blocks `(r₁, r₂)`. -/
def blockPairClause (n : ℕ) (r₁ r₂ : Fin 4) (x y : Fin n → ℤ) : Finset (Literal (4 * n)) :=
  blockSeqClause n r₁ x ∪ blockSeqClause n r₂ y
theorem blockPairClause_def (n : ℕ) (r₁ r₂ : Fin 4) (x y : Fin n → ℤ) :
    blockPairClause n r₁ r₂ x y = blockSeqClause n r₁ x ∪ blockSeqClause n r₂ y := by rfl
/-- Blocking clause forbidding `(x, y, w)` on blocks `(r₁, r₂, r₃)`. -/
def blockTripleClause (n : ℕ) (r₁ r₂ r₃ : Fin 4) (x y w : Fin n → ℤ) :
    Finset (Literal (4 * n)) :=
  blockSeqClause n r₁ x ∪ blockSeqClause n r₂ y ∪ blockSeqClause n r₃ w
theorem blockTripleClause_def (n : ℕ) (r₁ r₂ r₃ : Fin 4) (x y w : Fin n → ℤ) :
    blockTripleClause n r₁ r₂ r₃ x y w =
      blockSeqClause n r₁ x ∪ blockSeqClause n r₂ y ∪ blockSeqClause n r₃ w := by rfl
/-- Exhaustive blocking clause forbidding quadruple `(a, b, c, d)`. -/
def blockQuadClause (n : ℕ) (a b c d : Fin n → ℤ) : Finset (Literal (4 * n)) :=
  blockSeqClause n 0 a ∪ blockSeqClause n 1 b ∪ blockSeqClause n 2 c ∪ blockSeqClause n 3 d
theorem blockQuadClause_def (n : ℕ) (a b c d : Fin n → ℤ) : blockQuadClause n a b c d =
    blockSeqClause n 0 a ∪ blockSeqClause n 1 b ∪ blockSeqClause n 2 c ∪
      blockSeqClause n 3 d := by rfl

theorem evalClause_blockSeqClause_eq_false_iff {n : ℕ} {r : Fin 4} {x : Fin n → ℤ}
    (hx : IsPmOneSeq x) (z : Fin (4 * n) → Bool) :
    evalClause (blockSeqClause n r x) z = false ↔ decodeSeq z r = x := by
  simp only [blockSeqClause_def, evalClause_eq_false_iff, Finset.mem_image, Finset.mem_univ,
    true_and, forall_exists_index, forall_apply_eq_imp_iff, Literal.eval_eq_false_iff,
    funext_iff, decodeSeq_apply]
  refine forall_congr' fun j ↦ ?_
  rcases isPmOneSeq_iff.mp hx j with hxj | hxj <;> cases z (varIdx n r j) <;> simp [hxj]
theorem evalClause_blockSeqClause_eq_true_iff {n : ℕ} {r : Fin 4} {x : Fin n → ℤ}
    (hx : IsPmOneSeq x) (z : Fin (4 * n) → Bool) : evalClause (blockSeqClause n r x) z = true ↔
      decodeSeq z r ≠ x := by
  rw [← Bool.not_eq_false, ne_eq, evalClause_blockSeqClause_eq_false_iff hx]
theorem evalClause_blockPairClause_eq_false_iff {n : ℕ} {r₁ r₂ : Fin 4} {x y : Fin n → ℤ}
    (hx : IsPmOneSeq x) (hy : IsPmOneSeq y) (z : Fin (4 * n) → Bool) :
    evalClause (blockPairClause n r₁ r₂ x y) z = false ↔
      decodeSeq z r₁ = x ∧ decodeSeq z r₂ = y := by
  rw [blockPairClause_def, evalClause_union, Bool.or_eq_false_iff,
    evalClause_blockSeqClause_eq_false_iff hx, evalClause_blockSeqClause_eq_false_iff hy]
theorem evalClause_blockTripleClause_eq_false_iff {n : ℕ} {r₁ r₂ r₃ : Fin 4} {x y w : Fin n → ℤ}
    (hx : IsPmOneSeq x) (hy : IsPmOneSeq y) (hw : IsPmOneSeq w) (z : Fin (4 * n) → Bool) :
    evalClause (blockTripleClause n r₁ r₂ r₃ x y w) z = false ↔
      decodeSeq z r₁ = x ∧ decodeSeq z r₂ = y ∧ decodeSeq z r₃ = w := by
  simp only [blockTripleClause_def, evalClause_union, Bool.or_eq_false_iff,
    evalClause_blockSeqClause_eq_false_iff hx, evalClause_blockSeqClause_eq_false_iff hy,
    evalClause_blockSeqClause_eq_false_iff hw, and_assoc]
theorem evalClause_blockQuadClause_eq_false_iff {n : ℕ} {a b c d : Fin n → ℤ} (ha : IsPmOneSeq a)
    (hb : IsPmOneSeq b) (hc : IsPmOneSeq c) (hd : IsPmOneSeq d) (z : Fin (4 * n) → Bool) :
    evalClause (blockQuadClause n a b c d) z = false ↔ decodeQuad z = (a, b, c, d) := by
  simp only [blockQuadClause_def, evalClause_union, Bool.or_eq_false_iff,
    evalClause_blockSeqClause_eq_false_iff ha, evalClause_blockSeqClause_eq_false_iff hb,
    evalClause_blockSeqClause_eq_false_iff hc, evalClause_blockSeqClause_eq_false_iff hd,
    decodeQuad_def, Prod.mk.injEq, and_assoc]
theorem evalClause_blockQuadClause_eq_true_iff {n : ℕ} {a b c d : Fin n → ℤ} (ha : IsPmOneSeq a)
    (hb : IsPmOneSeq b) (hc : IsPmOneSeq c) (hd : IsPmOneSeq d) (z : Fin (4 * n) → Bool) :
    evalClause (blockQuadClause n a b c d) z = true ↔ decodeQuad z ≠ (a, b, c, d) := by
  rw [← Bool.not_eq_false, ne_eq, evalClause_blockQuadClause_eq_false_iff ha hb hc hd]

private lemma not_good_of_psd_sum_gt {n : ℕ} (S : Finset (Fin 4)) {z : Fin (4 * n) → Bool}
    (hg : IsGoodDefiningRows (decodeQuad z).1 (decodeQuad z).2.1 (decodeQuad z).2.2.1
      (decodeQuad z).2.2.2) (k : ℤ) (hlt : 4 * (n : ℝ) < ∑ r ∈ S, seqPSD (decodeSeq z r) k) :
    False := by
  have hle := hg.sum_seqPSD_le S k; simp_rw [decodeQuad_vec] at hle; linarith
/-- Soundness of callback Step 3 via Corollary 3 (`IsGoodDefiningRows.sum_seqPSD_le`). -/
theorem callbackStep3_sound {n : ℕ} {r : Fin 4} {x : Fin n → ℤ} (hx : IsPmOneSeq x) {k : ℤ}
    (hpsd : 4 * (n : ℝ) < seqPSD x k) {z : Fin (4 * n) → Bool} (hgood : IsGoodDefiningRows
      (decodeQuad z).1 (decodeQuad z).2.1 (decodeQuad z).2.2.1 (decodeQuad z).2.2.2) :
    evalClause (blockSeqClause n r x) z = true := by
  rw [evalClause_blockSeqClause_eq_true_iff hx]; intro h
  exact not_good_of_psd_sum_gt {r} hgood k (by simpa [h] using hpsd)
/-- Soundness of callback Step 4 on distinct blocks `r₁ ≠ r₂`. -/
theorem callbackStep4_sound {n : ℕ} {r₁ r₂ : Fin 4} (h12 : r₁ ≠ r₂) {x y : Fin n → ℤ}
    (hx : IsPmOneSeq x) (hy : IsPmOneSeq y) {k : ℤ}
    (hpsd : 4 * (n : ℝ) < seqPSD x k + seqPSD y k) {z : Fin (4 * n) → Bool} (hgood :
      IsGoodDefiningRows (decodeQuad z).1 (decodeQuad z).2.1 (decodeQuad z).2.2.1
        (decodeQuad z).2.2.2) : evalClause (blockPairClause n r₁ r₂ x y) z = true := by
  rw [← Bool.not_eq_false]; intro hf
  obtain ⟨h1, h2⟩ := (evalClause_blockPairClause_eq_false_iff hx hy z).mp hf
  exact not_good_of_psd_sum_gt {r₁, r₂} hgood k (by simpa [Finset.sum_pair h12, h1, h2] using hpsd)
/-- Soundness of callback Step 5 on distinct blocks `r₁, r₂, r₃`. -/
theorem callbackStep5_sound {n : ℕ} {r₁ r₂ r₃ : Fin 4} (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃)
    (h23 : r₂ ≠ r₃) {x y w : Fin n → ℤ} (hx : IsPmOneSeq x) (hy : IsPmOneSeq y) (hw : IsPmOneSeq w)
    {k : ℤ} (hpsd : 4 * (n : ℝ) < seqPSD x k + seqPSD y k + seqPSD w k) {z : Fin (4 * n) → Bool}
    (hgood : IsGoodDefiningRows (decodeQuad z).1 (decodeQuad z).2.1
      (decodeQuad z).2.2.1 (decodeQuad z).2.2.2) :
    evalClause (blockTripleClause n r₁ r₂ r₃ x y w) z = true := by
  rw [← Bool.not_eq_false]; intro hf
  obtain ⟨h1, h2, h3⟩ := (evalClause_blockTripleClause_eq_false_iff hx hy hw z).mp hf
  have hsum : ∑ r ∈ ({r₁, r₂, r₃} : Finset (Fin 4)), seqPSD (decodeSeq z r) k =
      seqPSD x k + seqPSD y k + seqPSD w k := by
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, h1, h2, h3, add_assoc]
  exact not_good_of_psd_sum_gt {r₁, r₂, r₃} hgood k (hsum ▸ hpsd)
/-- Soundness of Step 6 exhaustive blocking clause on any distinct decoded quadruple. -/
theorem callbackStep6_blocking_sound {n : ℕ} {a b c d : Fin n → ℤ} (ha : IsPmOneSeq a)
    (hb : IsPmOneSeq b) (hc : IsPmOneSeq c) (hd : IsPmOneSeq d) {z : Fin (4 * n) → Bool}
    (hne : decodeQuad z ≠ (a, b, c, d)) : evalClause (blockQuadClause n a b c d) z = true :=
  (evalClause_blockQuadClause_eq_true_iff ha hb hc hd z).mpr hne
/-- Soundness & completeness of Step 6 PSD check under normalized symmetry constraints. -/
theorem callbackStep6_psd_iff {n : ℕ} (hn : Odd n) {z : Fin (4 * n) → Bool}
    (hnorm : IsNormalizedSearchQuadruple hn (decodeQuad z).1 (decodeQuad z).2.1
      (decodeQuad z).2.2.1 (decodeQuad z).2.2.2) :
    IsGoodDefiningRows (decodeQuad z).1 (decodeQuad z).2.1 (decodeQuad z).2.2.1
        (decodeQuad z).2.2.2 ↔ ∀ k : ℤ, seqPSD (decodeQuad z).1 k + seqPSD (decodeQuad z).2.1 k +
        seqPSD (decodeQuad z).2.2.1 k + seqPSD (decodeQuad z).2.2.2 k = 4 * (n : ℝ) := by
  rw [isNormalizedSearchQuadruple_iff] at hnorm
  exact isGoodDefiningRows_iff_seqPSD hnorm.1 hnorm.2.1 hnorm.2.2.1 hnorm.2.2.2.1
    hnorm.2.2.2.2.1 hnorm.2.2.2.2.2.1 hnorm.2.2.2.2.2.2.1 hnorm.2.2.2.2.2.2.2.1

end ProgrammaticSAT

/-! ### 3. Enumeration Pipeline Steps 1–3 and §4.6 Optimizations -/
section EnumerationPipeline

/-- Step 1 solution set: `(x, y, z)` with `x^2 + y^2 + z^2 = 4*n - 1`, `x ≡ y ≡ z ≡ n [ZMOD 4]`. -/
def step1RowSums (n : ℕ) : Set (ℤ × ℤ × ℤ) := {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 =
  4 * (n : ℤ) - 1 ∧ p.1 ≡ (n : ℤ) [ZMOD 4] ∧ p.2.1 ≡ (n : ℤ) [ZMOD 4] ∧ p.2.2 ≡ (n : ℤ) [ZMOD 4]}
theorem step1RowSums_def (n : ℕ) : step1RowSums n = {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 =
    4 * (n : ℤ) - 1 ∧ p.1 ≡ (n : ℤ) [ZMOD 4] ∧ p.2.1 ≡ (n : ℤ) [ZMOD 4] ∧
      p.2.2 ≡ (n : ℤ) [ZMOD 4]} := by rfl
@[simp, grind =] theorem mem_step1RowSums_iff {n : ℕ} {p : ℤ × ℤ × ℤ} :
    p ∈ step1RowSums n ↔ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 4 * (n : ℤ) - 1 ∧
      p.1 ≡ (n : ℤ) [ZMOD 4] ∧ p.2.1 ≡ (n : ℤ) [ZMOD 4] ∧ p.2.2 ≡ (n : ℤ) [ZMOD 4] := Iff.rfl

/-- Computable finite enumeration of `step1RowSums n` bounded by `±(Nat.sqrt (4 * n) + 1)`. -/
def step1RowSumsFinset (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  let I := Finset.Icc (-((Nat.sqrt (4 * n) : ℤ) + 1)) ((Nat.sqrt (4 * n) : ℤ) + 1)
  (I ×ˢ I ×ˢ I).filter fun p ↦ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 4 * (n : ℤ) - 1 ∧
    p.1 % 4 = (n : ℤ) % 4 ∧ p.2.1 % 4 = (n : ℤ) % 4 ∧ p.2.2 % 4 = (n : ℤ) % 4
theorem step1RowSumsFinset_def (n : ℕ) : step1RowSumsFinset n =
    let I := Finset.Icc (-((Nat.sqrt (4 * n) : ℤ) + 1)) ((Nat.sqrt (4 * n) : ℤ) + 1)
    (I ×ˢ I ×ˢ I).filter fun p ↦ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 4 * (n : ℤ) - 1 ∧
      p.1 % 4 = (n : ℤ) % 4 ∧ p.2.1 % 4 = (n : ℤ) % 4 ∧ p.2.2 % 4 = (n : ℤ) % 4 := by rfl
private lemma abs_le_sqrt_add_one {n : ℕ} {x : ℤ} (hx : x ^ 2 ≤ 4 * (n : ℤ)) :
    -((Nat.sqrt (4 * n) : ℤ) + 1) ≤ x ∧ x ≤ (Nat.sqrt (4 * n) : ℤ) + 1 := by
  have h : |x| ≤ (Nat.sqrt (4 * n) : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact Int.ofNat_le.mpr <| Nat.le_sqrt.mpr <| by
      zify; simpa [sq, sq_abs] using hx
  obtain ⟨h1, h2⟩ := abs_le.mp h; exact ⟨by linarith, by linarith⟩
@[simp, grind =] theorem mem_step1RowSumsFinset_iff {n : ℕ} {p : ℤ × ℤ × ℤ} :
    p ∈ step1RowSumsFinset n ↔ p ∈ step1RowSums n := by
  rw [step1RowSumsFinset_def, mem_step1RowSums_iff]
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Int.ModEq]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨abs_le_sqrt_add_one (by nlinarith [h.1]),
    abs_le_sqrt_add_one (by nlinarith [h.1]), abs_le_sqrt_add_one (by nlinarith [h.1])⟩, h⟩⟩

/-- Coordinates occurring in `step1RowSums n`. -/
def step1CoordSet (n : ℕ) : Set ℤ :=
  {s | ∃ p ∈ step1RowSums n, s = p.1 ∨ s = p.2.1 ∨ s = p.2.2}
theorem step1CoordSet_def (n : ℕ) :
    step1CoordSet n = {s | ∃ p ∈ step1RowSums n, s = p.1 ∨ s = p.2.1 ∨ s = p.2.2} := by rfl
@[simp, grind =] theorem mem_step1CoordSet_iff {n : ℕ} {s : ℤ} :
    s ∈ step1CoordSet n ↔ ∃ p ∈ step1RowSums n, s = p.1 ∨ s = p.2.1 ∨ s = p.2.2 := Iff.rfl
theorem sq_le_of_mem_step1CoordSet {n : ℕ} {s : ℤ} (hs : s ∈ step1CoordSet n) :
    s ^ 2 ≤ 4 * (n : ℤ) - 1 := by
  obtain ⟨⟨x, y, z⟩, hp, rfl | rfl | rfl⟩ := hs <;> nlinarith [hp.1]

/-- Step 2 set `S_sk` of `3`-compressions of skew `{±1}`-sequences passing `PSD ≤ 4 * n`. -/
def skewCompressedSet (n : ℕ) : Set (Fin (n / 3) → ℤ) := {a' | ∃ a : Fin n → ℤ,
  IsPmOneSeq a ∧ IsSkewSeq a ∧ (∀ k : ℤ, seqPSD a k ≤ 4 * (n : ℝ)) ∧ threeCompress a = a'}
theorem skewCompressedSet_def (n : ℕ) : skewCompressedSet n = {a' | ∃ a : Fin n → ℤ,
    IsPmOneSeq a ∧ IsSkewSeq a ∧ (∀ k : ℤ, seqPSD a k ≤ 4 * (n : ℝ)) ∧
      threeCompress a = a'} := by rfl
@[simp, grind =] theorem mem_skewCompressedSet_iff {n : ℕ} {a' : Fin (n / 3) → ℤ} :
    a' ∈ skewCompressedSet n ↔ ∃ a : Fin n → ℤ, IsPmOneSeq a ∧ IsSkewSeq a ∧
      (∀ k : ℤ, seqPSD a k ≤ 4 * (n : ℝ)) ∧ threeCompress a = a' := Iff.rfl

/-- Step 2 set `S_sy` of `3`-compressions of normalized symmetric `{±1}`-sequences. -/
def symmCompressedSet (n : ℕ) (hn : Odd n) : Set (Fin (n / 3) → ℤ) := {b' | ∃ b : Fin n → ℤ,
  IsPmOneSeq b ∧ IsSymmSeq b ∧ b ⟨0, hn.pos⟩ = 1 ∧ (∀ k : ℤ, seqPSD b k ≤ 4 * (n : ℝ)) ∧
    seqRowSum b ∈ step1CoordSet n ∧ threeCompress b = b'}
theorem symmCompressedSet_def (n : ℕ) (hn : Odd n) : symmCompressedSet n hn =
    {b' | ∃ b : Fin n → ℤ, IsPmOneSeq b ∧ IsSymmSeq b ∧ b ⟨0, hn.pos⟩ = 1 ∧
      (∀ k : ℤ, seqPSD b k ≤ 4 * (n : ℝ)) ∧ seqRowSum b ∈ step1CoordSet n ∧
        threeCompress b = b'} := by rfl
@[simp, grind =] theorem mem_symmCompressedSet_iff {n : ℕ} {hn : Odd n} {b' : Fin (n / 3) → ℤ} :
    b' ∈ symmCompressedSet n hn ↔ ∃ b : Fin n → ℤ, IsPmOneSeq b ∧ IsSymmSeq b ∧
      b ⟨0, hn.pos⟩ = 1 ∧ (∀ k : ℤ, seqPSD b k ≤ 4 * (n : ℝ)) ∧
        seqRowSum b ∈ step1CoordSet n ∧ threeCompress b = b' := Iff.rfl

/-- Step 3 set `S_q` of `3`-compressed quadruples in `S_sk × S_sy^3` satisfying Theorem 6. -/
def compressedQuadSet (n : ℕ) (hn : Odd n) :
    Set ((Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ)) :=
  {q' | q'.1 ∈ skewCompressedSet n ∧ q'.2.1 ∈ symmCompressedSet n hn ∧
    q'.2.2.1 ∈ symmCompressedSet n hn ∧ q'.2.2.2 ∈ symmCompressedSet n hn ∧
    ∀ k : ℤ, seqPSD q'.1 k + seqPSD q'.2.1 k + seqPSD q'.2.2.1 k + seqPSD q'.2.2.2 k =
      4 * (n : ℝ)}
theorem compressedQuadSet_def (n : ℕ) (hn : Odd n) : compressedQuadSet n hn =
    {q' | q'.1 ∈ skewCompressedSet n ∧ q'.2.1 ∈ symmCompressedSet n hn ∧
      q'.2.2.1 ∈ symmCompressedSet n hn ∧ q'.2.2.2 ∈ symmCompressedSet n hn ∧
      ∀ k : ℤ, seqPSD q'.1 k + seqPSD q'.2.1 k + seqPSD q'.2.2.1 k + seqPSD q'.2.2.2 k =
        4 * (n : ℝ)} := by rfl
@[simp, grind =] theorem mem_compressedQuadSet_iff {n : ℕ} {hn : Odd n}
    {q' : (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ)} :
    q' ∈ compressedQuadSet n hn ↔ q'.1 ∈ skewCompressedSet n ∧ q'.2.1 ∈ symmCompressedSet n hn ∧
      q'.2.2.1 ∈ symmCompressedSet n hn ∧ q'.2.2.2 ∈ symmCompressedSet n hn ∧
      ∀ k : ℤ, seqPSD q'.1 k + seqPSD q'.2.1 k + seqPSD q'.2.2.1 k + seqPSD q'.2.2.2 k =
        4 * (n : ℝ) := Iff.rfl

/-- Section 4.6 half-range PSD equivalence whenever `(seqRowSum x)^2 ≤ 4 * n`. -/
theorem forall_seqPSD_le_four_mul_iff_pos_half {n : ℕ} (hn : Odd n) (x : Fin n → ℤ)
    (h0 : (seqRowSum x : ℝ) ^ 2 ≤ 4 * (n : ℝ)) : (∀ k : ℤ, seqPSD x k ≤ 4 * (n : ℝ)) ↔
      ∀ k : ℕ, 0 < k → 2 * k < n → seqPSD x k ≤ 4 * (n : ℝ) :=
  forall_seqPSD_le_iff_pos_half hn x h0
theorem forall_seqPSD_le_four_mul_iff_pos_half_of_skew {n : ℕ} (hn : Odd n) {a : Fin n → ℤ}
    (ha : IsSkewSeq a) : (∀ k : ℤ, seqPSD a k ≤ 4 * (n : ℝ)) ↔
      ∀ k : ℕ, 0 < k → 2 * k < n → seqPSD a k ≤ 4 * (n : ℝ) :=
  forall_seqPSD_le_four_mul_iff_pos_half hn a <| by
    rw [ha.seqRowSum_eq_one hn, Int.cast_one, one_pow]
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.pos
    linarith
theorem forall_seqPSD_le_four_mul_iff_pos_half_of_step1 {n : ℕ} (hn : Odd n) {b : Fin n → ℤ}
    (hb : seqRowSum b ∈ step1CoordSet n) : (∀ k : ℤ, seqPSD b k ≤ 4 * (n : ℝ)) ↔
      ∀ k : ℕ, 0 < k → 2 * k < n → seqPSD b k ≤ 4 * (n : ℝ) :=
  forall_seqPSD_le_four_mul_iff_pos_half hn b <| by
    have hsq : ((seqRowSum b ^ 2 : ℤ) : ℝ) ≤ ((4 * (n : ℤ) - 1 : ℤ) : ℝ) :=
      Int.cast_le.mpr (sq_le_of_mem_step1CoordSet hb)
    push_cast at hsq; linarith

/-- Section 4.6 compressed PAF equivalence for `compressedQuadSet`. -/
theorem sum_seqPSD_threeCompress_iff_seqPAF {n : ℕ} [NeZero (n / 3)]
    (a' b' c' d' : Fin (n / 3) → ℤ) :
    (∀ k : ℤ, seqPSD a' k + seqPSD b' k + seqPSD c' k + seqPSD d' k = 4 * (n : ℝ)) ↔
      ∀ k : Fin (n / 3), seqPAF a' k.1 + seqPAF b' k.1 + seqPAF c' k.1 + seqPAF d' k.1 =
        if k.1 = 0 then 4 * (n : ℤ) else 0 := by
  simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using
    (sum_seqPAF_eq_const_iff_sum_seqPSD_eq (4 * (n : ℤ)) a' b' c' d').symm
theorem compressedQuadSet_iff_seqPAF {n : ℕ} (hn : Odd n) [NeZero (n / 3)]
    {q' : (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ)} :
    q' ∈ compressedQuadSet n hn ↔ q'.1 ∈ skewCompressedSet n ∧ q'.2.1 ∈ symmCompressedSet n hn ∧
      q'.2.2.1 ∈ symmCompressedSet n hn ∧ q'.2.2.2 ∈ symmCompressedSet n hn ∧
      ∀ k : Fin (n / 3), seqPAF q'.1 k.1 + seqPAF q'.2.1 k.1 + seqPAF q'.2.2.1 k.1 +
        seqPAF q'.2.2.2 k.1 = if k.1 = 0 then 4 * (n : ℤ) else 0 := by
  rw [mem_compressedQuadSet_iff, sum_seqPSD_threeCompress_iff_seqPAF]

/-- Section 4.6 Step 3 PSD pair-matching characterization (`good.tex` lines 824–830): a quadruple
of 3-compressions `(a', b', c', d') ∈ S_sk × S_sy^3` lies in `S_q` iff `(a', b')` and `(c', d')`
satisfy `seqPSD ≤ 4n` pairwise and `seqPSD a' k + seqPSD b' k = 4n - (seqPSD c' k + seqPSD d' k)`.
-/
theorem compressedQuadSet_iff_pair_match {n : ℕ} (hn : Odd n)
    {q' : (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ)} :
    q' ∈ compressedQuadSet n hn ↔ q'.1 ∈ skewCompressedSet n ∧ q'.2.1 ∈ symmCompressedSet n hn ∧
      q'.2.2.1 ∈ symmCompressedSet n hn ∧ q'.2.2.2 ∈ symmCompressedSet n hn ∧
      (∀ k : ℤ, seqPSD q'.1 k + seqPSD q'.2.1 k ≤ 4 * (n : ℝ)) ∧
      (∀ k : ℤ, seqPSD q'.2.2.1 k + seqPSD q'.2.2.2 k ≤ 4 * (n : ℝ)) ∧
      (∀ k : ℤ, seqPSD q'.1 k + seqPSD q'.2.1 k =
        4 * (n : ℝ) - (seqPSD q'.2.2.1 k + seqPSD q'.2.2.2 k)) := by
  rw [mem_compressedQuadSet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩,
      fun ⟨_, _, heq⟩ k ↦ ?_⟩
  · linarith [h k, seqPSD_nonneg q'.2.2.1 k, seqPSD_nonneg q'.2.2.2 k]
  · linarith [h k, seqPSD_nonneg q'.1 k, seqPSD_nonneg q'.2.1 k]
  · linarith [h k]
  · linarith [heq k]

/-- Section 4.6 Step 3 integer PAF pair-matching characterization (`good.tex` lines 833–838):
membership in `S_q` is equivalent to `∑ seqPAF = 4n` at lag `0` and
`seqPAF a' k + seqPAF b' k = -(seqPAF c' k + seqPAF d' k)` for all `0 < k < n / 3`. -/
theorem compressedQuadSet_iff_paf_pair_match {n : ℕ} (hn : Odd n) [NeZero (n / 3)]
    {q' : (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ)} :
    q' ∈ compressedQuadSet n hn ↔ q'.1 ∈ skewCompressedSet n ∧ q'.2.1 ∈ symmCompressedSet n hn ∧
      q'.2.2.1 ∈ symmCompressedSet n hn ∧ q'.2.2.2 ∈ symmCompressedSet n hn ∧
      seqPAF q'.1 0 + seqPAF q'.2.1 0 + seqPAF q'.2.2.1 0 + seqPAF q'.2.2.2 0 = 4 * (n : ℤ) ∧
      ∀ k : ℕ, 0 < k → k < n / 3 →
        seqPAF q'.1 k + seqPAF q'.2.1 k = -(seqPAF q'.2.2.1 k + seqPAF q'.2.2.2 k) := by
  rw [compressedQuadSet_iff_seqPAF]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h ↦ ⟨?_, fun k hk0 hkm ↦ ?_⟩, fun ⟨h0, hpos⟩ k ↦ ?_⟩
  · simpa using h 0
  · have hk := h ⟨k, hkm⟩
    simp only [Nat.ne_of_gt hk0, ↓reduceIte] at hk
    linarith
  · by_cases hk0 : k.1 = 0
    · simp only [hk0, Nat.cast_zero, ↓reduceIte]; exact h0
    · simp only [hk0, ↓reduceIte]
      have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero hk0
      linarith [hpos k.1 hk_pos k.2]

/-- Completeness of enumeration pipeline Steps 1–3 for odd order `n` divisible by `3`. -/
theorem enumerationPipeline_complete {n : ℕ} (hn : Odd n) (hd : 3 ∣ n) {a b c d : Fin n → ℤ}
    (h : IsGoodDefiningRows a b c d) (hb0 : b ⟨0, hn.pos⟩ = 1) (hc0 : c ⟨0, hn.pos⟩ = 1)
    (hd0 : d ⟨0, hn.pos⟩ = 1) : (seqRowSum b, seqRowSum c, seqRowSum d) ∈ step1RowSums n ∧
      threeCompress a ∈ skewCompressedSet n ∧ threeCompress b ∈ symmCompressedSet n hn ∧
      threeCompress c ∈ symmCompressedSet n hn ∧ threeCompress d ∈ symmCompressedSet n hn ∧
      threeCompressQuad (a, b, c, d) ∈ compressedQuadSet n hn := by
  have hm := h.seqRowSum_modEq_four hn hb0 hc0 hd0
  have hs : (seqRowSum b, seqRowSum c, seqRowSum d) ∈ step1RowSums n :=
    ⟨h.sum_seqRowSum_sq_eq hn, hm.1, hm.2.1, hm.2.2⟩
  have ha' : threeCompress a ∈ skewCompressedSet n :=
    ⟨a, h.isPmOneSeq_first, h.isSkewSeq_first, fun k ↦ (h.seqPSD_le_four_mul k).1, rfl⟩
  have hb' : threeCompress b ∈ symmCompressedSet n hn := ⟨b, h.isPmOneSeq_second,
    h.isSymmSeq_second, hb0, fun k ↦ (h.seqPSD_le_four_mul k).2.1, ⟨_, hs, Or.inl rfl⟩, rfl⟩
  have hc' : threeCompress c ∈ symmCompressedSet n hn := ⟨c, h.isPmOneSeq_third,
    h.isSymmSeq_third, hc0, fun k ↦ (h.seqPSD_le_four_mul k).2.2.1,
    ⟨_, hs, Or.inr (Or.inl rfl)⟩, rfl⟩
  have hd' : threeCompress d ∈ symmCompressedSet n hn := ⟨d, h.isPmOneSeq_fourth,
    h.isSymmSeq_fourth, hd0, fun k ↦ (h.seqPSD_le_four_mul k).2.2.2,
    ⟨_, hs, Or.inr (Or.inr rfl)⟩, rfl⟩
  refine ⟨hs, ha', hb', hc', hd', ?_⟩
  rw [mem_compressedQuadSet_iff, threeCompressQuad_apply]
  exact ⟨ha', hb', hc', hd', fun k ↦ h.sum_seqPSD_threeCompress_eq hd k⟩

end EnumerationPipeline

/-! ### 4. Uncompression & Parity CNF Clauses -/
section UncompressionAndParity

/-- CNF clauses on `(v₀, v₁, v₂)` encoding `±1` sum `= c` (`good.tex` lines 731–753). -/
def threeCompressEntryClauses {d : ℕ} (v₀ v₁ v₂ : Fin d) (c : ℤ) :
    Finset (Finset (Literal d)) :=
  if c = 3 then {{⟨v₀, true⟩}, {⟨v₁, true⟩}, {⟨v₂, true⟩}}
  else if c = 1 then {{⟨v₀, false⟩, ⟨v₁, false⟩, ⟨v₂, false⟩}, {⟨v₀, true⟩, ⟨v₁, true⟩},
    {⟨v₀, true⟩, ⟨v₂, true⟩}, {⟨v₁, true⟩, ⟨v₂, true⟩}}
  else if c = -1 then {{⟨v₀, true⟩, ⟨v₁, true⟩, ⟨v₂, true⟩}, {⟨v₀, false⟩, ⟨v₁, false⟩},
    {⟨v₀, false⟩, ⟨v₂, false⟩}, {⟨v₁, false⟩, ⟨v₂, false⟩}}
  else if c = -3 then {{⟨v₀, false⟩}, {⟨v₁, false⟩}, {⟨v₂, false⟩}} else {∅}
theorem threeCompressEntryClauses_def {d : ℕ} (v₀ v₁ v₂ : Fin d) (c : ℤ) :
    threeCompressEntryClauses v₀ v₁ v₂ c =
      if c = 3 then {{⟨v₀, true⟩}, {⟨v₁, true⟩}, {⟨v₂, true⟩}}
      else if c = 1 then {{⟨v₀, false⟩, ⟨v₁, false⟩, ⟨v₂, false⟩}, {⟨v₀, true⟩, ⟨v₁, true⟩},
        {⟨v₀, true⟩, ⟨v₂, true⟩}, {⟨v₁, true⟩, ⟨v₂, true⟩}}
      else if c = -1 then {{⟨v₀, true⟩, ⟨v₁, true⟩, ⟨v₂, true⟩}, {⟨v₀, false⟩, ⟨v₁, false⟩},
        {⟨v₀, false⟩, ⟨v₂, false⟩}, {⟨v₁, false⟩, ⟨v₂, false⟩}}
      else if c = -3 then {{⟨v₀, false⟩}, {⟨v₁, false⟩}, {⟨v₂, false⟩}} else {∅} := by rfl
theorem threeCompressEntryClauses_iff {d : ℕ} (v₀ v₁ v₂ : Fin d) (c : ℤ) (z : Fin d → Bool) :
    (∀ C ∈ threeCompressEntryClauses v₀ v₁ v₂ c, evalClause C z = true) ↔
      boolToPmOne (z v₀) + boolToPmOne (z v₁) + boolToPmOne (z v₂) = c := by
  rw [threeCompressEntryClauses_def]
  cases h0 : z v₀ <;> cases h1 : z v₁ <;> cases h2 : z v₂ <;> split_ifs <;>
    simp_all [Finset.mem_insert, Finset.mem_singleton, evalClause_eq_true_iff,
      Literal.eval_eq_true_iff, evalClause_empty, false_iff] <;> omega

/-- CNF clauses forcing `threeCompress (decodeSeq z r) = x'`. -/
def threeCompressSeqFormula {n : ℕ} (r : Fin 4) (x' : Fin (n / 3) → ℤ) :
    Finset (Finset (Literal (4 * n))) :=
  Finset.univ.biUnion fun k : Fin (n / 3) ↦ threeCompressEntryClauses
    (varIdx n r ⟨k.1, by have := k.2; omega⟩) (varIdx n r ⟨k.1 + n / 3, by have := k.2; omega⟩)
    (varIdx n r ⟨k.1 + 2 * (n / 3), by have := k.2; omega⟩) (x' k)
theorem threeCompressSeqFormula_def {n : ℕ} (r : Fin 4) (x' : Fin (n / 3) → ℤ) :
    threeCompressSeqFormula r x' = Finset.univ.biUnion fun k : Fin (n / 3) ↦
      threeCompressEntryClauses (varIdx n r ⟨k.1, by have := k.2; omega⟩)
        (varIdx n r ⟨k.1 + n / 3, by have := k.2; omega⟩)
        (varIdx n r ⟨k.1 + 2 * (n / 3), by have := k.2; omega⟩) (x' k) := by rfl
theorem threeCompressSeqFormula_iff {n : ℕ} (r : Fin 4) (x' : Fin (n / 3) → ℤ)
    (z : Fin (4 * n) → Bool) : (∀ C ∈ threeCompressSeqFormula r x', evalClause C z = true) ↔
      threeCompress (decodeSeq z r) = x' := by
  simp only [threeCompressSeqFormula_def, Finset.mem_biUnion, Finset.mem_univ, true_and,
    forall_exists_index]
  rw [forall_comm]
  simp_rw [threeCompressEntryClauses_iff, funext_iff, threeCompress_apply, decodeSeq_apply]

/-- CNF formula encoding `threeCompressQuad (decodeQuad z) = q'` (`n = 3 * m`). -/
def threeCompressQuadFormula {n : ℕ}
    (q' : (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ)) :
    Finset (Finset (Literal (4 * n))) := threeCompressSeqFormula 0 q'.1 ∪
  threeCompressSeqFormula 1 q'.2.1 ∪ threeCompressSeqFormula 2 q'.2.2.1 ∪
  threeCompressSeqFormula 3 q'.2.2.2
theorem threeCompressQuadFormula_def {n : ℕ}
    (q' : (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ)) :
    threeCompressQuadFormula q' = threeCompressSeqFormula 0 q'.1 ∪
      threeCompressSeqFormula 1 q'.2.1 ∪ threeCompressSeqFormula 2 q'.2.2.1 ∪
      threeCompressSeqFormula 3 q'.2.2.2 := by rfl
theorem threeCompressQuadFormula_iff {n : ℕ}
    (q' : (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ) × (Fin (n / 3) → ℤ))
    (z : Fin (4 * n) → Bool) : (∀ C ∈ threeCompressQuadFormula q', evalClause C z = true) ↔
      threeCompressQuad (decodeQuad z) = q' := by
  rw [threeCompressQuadFormula_def, threeCompressQuad_apply, decodeQuad_def]
  simp only [Finset.mem_union, or_imp, forall_and, threeCompressSeqFormula_iff]
  rcases q' with ⟨a', b', c', d'⟩; simp [Prod.ext_iff, and_assoc]

/-- The four 3-variable parity clauses from `good.tex` lines 759–762. -/
def parity3Clauses {d : ℕ} (v₁ v₂ v₃ : Fin d) : Finset (Finset (Literal d)) :=
  {{⟨v₁, true⟩, ⟨v₂, true⟩, ⟨v₃, true⟩}, {⟨v₁, false⟩, ⟨v₂, false⟩, ⟨v₃, true⟩},
   {⟨v₁, false⟩, ⟨v₂, true⟩, ⟨v₃, false⟩}, {⟨v₁, true⟩, ⟨v₂, false⟩, ⟨v₃, false⟩}}
theorem parity3Clauses_def {d : ℕ} (v₁ v₂ v₃ : Fin d) : parity3Clauses v₁ v₂ v₃ =
    {{⟨v₁, true⟩, ⟨v₂, true⟩, ⟨v₃, true⟩}, {⟨v₁, false⟩, ⟨v₂, false⟩, ⟨v₃, true⟩},
     {⟨v₁, false⟩, ⟨v₂, true⟩, ⟨v₃, false⟩}, {⟨v₁, true⟩, ⟨v₂, false⟩, ⟨v₃, false⟩}} := by rfl
theorem parity3Clauses_iff {d : ℕ} (v₁ v₂ v₃ : Fin d) (z : Fin d → Bool) :
    (∀ C ∈ parity3Clauses v₁ v₂ v₃, evalClause C z = true) ↔
      barZMod2 (boolToPmOne (z v₁)) + barZMod2 (boolToPmOne (z v₂)) +
        barZMod2 (boolToPmOne (z v₃)) = 0 := by
  simp only [parity3Clauses_def, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq, evalClause_eq_true_iff, Literal.eval_eq_true_iff, exists_eq_or_imp, exists_eq_left]
  cases z v₁ <;> cases z v₂ <;> cases z v₃ <;> decide
/-- Refutation of `good.tex` line 756 prose: `parity3Clauses` holds iff an odd number are `true`. -/
theorem parity3Clauses_odd_true_iff {d : ℕ} (v₁ v₂ v₃ : Fin d) (z : Fin d → Bool) :
    (∀ C ∈ parity3Clauses v₁ v₂ v₃, evalClause C z = true) ↔
      ((if z v₁ then 1 else 0) + (if z v₂ then 1 else 0) + (if z v₃ then 1 else 0)) % 2 = 1 := by
  rw [parity3Clauses_iff]; cases z v₁ <;> cases z v₂ <;> cases z v₃ <;> decide
/-- Soundness of `parity3Clauses` for normalized good defining rows of odd order `n = 3 * m`. -/
theorem IsGoodDefiningRows.satisfies_parity3Clauses {n m : ℕ} (hn : Odd n) (hnm : n = 3 * m)
    {a b c d : Fin n → ℤ} (h : IsGoodDefiningRows a b c d)
    (hb0 : b ⟨0, hn.pos⟩ = 1) (hc0 : c ⟨0, hn.pos⟩ = 1) (hd0 : d ⟨0, hn.pos⟩ = 1)
    {z : Fin (4 * n) → Bool} (hz : decodeQuad z = (a, b, c, d)) :
    ∀ C ∈ parity3Clauses (varIdx n 1 ⟨m, by have := hn.pos; omega⟩)
        (varIdx n 2 ⟨m, by have := hn.pos; omega⟩)
        (varIdx n 3 ⟨m, by have := hn.pos; omega⟩), evalClause C z = true := by
  rw [parity3Clauses_iff]; have hm : m < n := by have := hn.pos; omega
  have hd := congrArg (fun q ↦ (q.2.1 ⟨m, hm⟩, q.2.2.1 ⟨m, hm⟩, q.2.2.2 ⟨m, hm⟩)) hz
  simp only [decodeQuad_def, decodeSeq_apply, Prod.mk.injEq] at hd
  rw [hd.1, hd.2.1, hd.2.2]; exact h.barZMod2_sum_third_eq_zero hn hnm hb0 hc0 hd0

/-- The 5 variables `(a_k, a_{2k}, b_k, c_k, d_k)` in Corollary 8 (`good.tex` line 769). -/
@[expose] def parity5Vars {n : ℕ} (k : ℕ) (hk2 : 2 * k < n) : Fin 5 → Fin (4 * n) :=
  ![varIdx n 0 ⟨k, by omega⟩, varIdx n 0 ⟨2 * k, hk2⟩,
    varIdx n 1 ⟨k, by omega⟩, varIdx n 2 ⟨k, by omega⟩, varIdx n 3 ⟨k, by omega⟩]
theorem parity5Vars_def {n : ℕ} (k : ℕ) (hk2 : 2 * k < n) : parity5Vars k hk2 =
    ![varIdx n 0 ⟨k, by omega⟩, varIdx n 0 ⟨2 * k, hk2⟩,
      varIdx n 1 ⟨k, by omega⟩, varIdx n 2 ⟨k, by omega⟩, varIdx n 3 ⟨k, by omega⟩] := rfl
theorem parity5Vars_injective {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k < n) :
    Function.Injective (parity5Vars k hk2) := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp [parity5Vars_def] at h ⊢ <;> omega

/-- Length-5 disjunctive clause built from variable tuple `vars` and polarity tuple `p`. -/
def parityClause {d : ℕ} (vars : Fin 5 → Fin d) (p : Fin 5 → Bool) : Finset (Literal d) :=
  Finset.univ.image fun i : Fin 5 ↦ ⟨vars i, p i⟩
theorem parityClause_def {d : ℕ} (vars : Fin 5 → Fin d) (p : Fin 5 → Bool) :
    parityClause vars p = Finset.univ.image fun i : Fin 5 ↦ ⟨vars i, p i⟩ := by rfl
/-- Number of negated literals (`p i = false`) in a 5-literal polarity tuple `p`. -/
def negLitCount (p : Fin 5 → Bool) : ℕ := ∑ i : Fin 5, if !p i then 1 else 0
theorem negLitCount_def (p : Fin 5 → Bool) :
    negLitCount p = ∑ i : Fin 5, if !p i then 1 else 0 := by rfl
/-- The 16 length-5 clauses with an odd number of negated literals. -/
def parity5ClausesOddNeg {d : ℕ} (vars : Fin 5 → Fin d) : Finset (Finset (Literal d)) :=
  (Finset.univ.filter fun p : Fin 5 → Bool ↦ negLitCount p % 2 = 1).image (parityClause vars)
theorem parity5ClausesOddNeg_def {d : ℕ} (vars : Fin 5 → Fin d) : parity5ClausesOddNeg vars =
    (Finset.univ.filter fun p : Fin 5 → Bool ↦ negLitCount p % 2 = 1).image
      (parityClause vars) := by rfl
/-- The 16 length-5 clauses with an even number of negated literals (`good.tex` lines 768–769). -/
def parity5ClausesEvenNeg {d : ℕ} (vars : Fin 5 → Fin d) : Finset (Finset (Literal d)) :=
  (Finset.univ.filter fun p : Fin 5 → Bool ↦ negLitCount p % 2 = 0).image (parityClause vars)
theorem parity5ClausesEvenNeg_def {d : ℕ} (vars : Fin 5 → Fin d) : parity5ClausesEvenNeg vars =
    (Finset.univ.filter fun p : Fin 5 → Bool ↦ negLitCount p % 2 = 0).image
      (parityClause vars) := by rfl

private lemma parityClause_injective {d : ℕ} {vars : Fin 5 → Fin d}
    (hvars : Function.Injective vars) : Function.Injective (parityClause vars) := fun p₁ p₂ h ↦ by
  ext i; have hm : Literal.mk (vars i) (p₁ i) ∈ parityClause vars p₂ := by
    rw [← h, parityClause_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [parityClause_def] at hm; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
  have hji : j = i := hvars (congrArg Literal.var hj); subst hji
  exact (congrArg Literal.polarity hj).symm
private lemma card_parity_filter_eq :
    (Finset.univ.filter fun p : Fin 5 → Bool ↦ negLitCount p % 2 = 1).card = 16 ∧
      (Finset.univ.filter fun p : Fin 5 → Bool ↦ negLitCount p % 2 = 0).card = 16 := by
  simp only [negLitCount_def]; decide
theorem card_parity5ClausesOddNeg {d : ℕ} {vars : Fin 5 → Fin d}
    (hvars : Function.Injective vars) : (parity5ClausesOddNeg vars).card = 16 := by
  rw [parity5ClausesOddNeg_def, Finset.card_image_of_injective _ (parityClause_injective hvars)]
  exact card_parity_filter_eq.1
theorem card_parity5ClausesEvenNeg {d : ℕ} {vars : Fin 5 → Fin d}
    (hvars : Function.Injective vars) : (parity5ClausesEvenNeg vars).card = 16 := by
  rw [parity5ClausesEvenNeg_def, Finset.card_image_of_injective _ (parityClause_injective hvars)]
  exact card_parity_filter_eq.2

private lemma parity5_sat_iff {d : ℕ} (vars : Fin 5 → Fin d) (z : Fin d → Bool) (r : ℕ)
    (hr : r = 0 ∨ r = 1) :
    (∀ C ∈ (Finset.univ.filter fun p : Fin 5 → Bool ↦ negLitCount p % 2 = r).image
        (parityClause vars), evalClause C z = true) ↔
      ∑ i : Fin 5, barZMod2 (boolToPmOne (z (vars i))) = (r : ZMod 2) := by
  let b : Fin 5 → Bool := fun i ↦ z (vars i)
  have heval : ∀ p : Fin 5 → Bool,
      evalClause (parityClause vars p) z = true ↔ p ≠ fun i ↦ !(b i) := fun p ↦ by
    rw [← Bool.not_eq_false, ne_eq, parityClause_def, evalClause_eq_false_iff]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, Literal.eval_eq_false_iff, funext_iff]
    exact not_congr <| forall_congr' fun i ↦ by dsimp [b]; cases p i <;> cases z (vars i) <;> decide
  have hmod : ((negLitCount (fun i ↦ !(b i)) % 2 : ℕ) : ZMod 2) +
      ∑ i : Fin 5, barZMod2 (boolToPmOne (b i)) = 1 := by
    rw [ZMod.natCast_mod, negLitCount_def, Nat.cast_sum, ← Finset.sum_add_distrib]
    simp_rw [show ∀ i : Fin 5, ((if !(!(b i)) then 1 else 0 : ℕ) : ZMod 2) +
      barZMod2 (boolToPmOne (b i)) = 1 from fun i ↦ by cases b i <;> decide]; decide
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, heval]
  rw [show (∀ p : Fin 5 → Bool, negLitCount p % 2 = r → p ≠ fun i ↦ !(b i)) ↔
    negLitCount (fun i ↦ !(b i)) % 2 ≠ r from
    ⟨fun h heq ↦ h _ heq rfl, fun hne p hp heq ↦ hne (heq ▸ hp)⟩]
  change _ ↔ ∑ i : Fin 5, barZMod2 (boolToPmOne (b i)) = _
  rcases Nat.mod_two_eq_zero_or_one (negLitCount fun i ↦ !(b i)) with hk | hk <;>
    rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1)
      (∑ i : Fin 5, barZMod2 (boolToPmOne (b i))) with hy | hy <;>
    rcases hr with rfl | rfl <;> (rw [hk, hy] at hmod; rw [hk, hy]; revert hmod; decide)
theorem parity5ClausesOddNeg_iff {d : ℕ} (vars : Fin 5 → Fin d) (z : Fin d → Bool) :
    (∀ C ∈ parity5ClausesOddNeg vars, evalClause C z = true) ↔
      ∑ i : Fin 5, barZMod2 (boolToPmOne (z (vars i))) = 1 := by
  rw [parity5ClausesOddNeg_def]; exact parity5_sat_iff vars z 1 (Or.inr rfl)
theorem parity5ClausesEvenNeg_iff {d : ℕ} (vars : Fin 5 → Fin d) (z : Fin d → Bool) :
    (∀ C ∈ parity5ClausesEvenNeg vars, evalClause C z = true) ↔
      ∑ i : Fin 5, barZMod2 (boolToPmOne (z (vars i))) = 0 := by
  rw [parity5ClausesEvenNeg_def]; exact parity5_sat_iff vars z 0 (Or.inl rfl)

private lemma sum_barZMod2_parity5Vars_eq_one {n k : ℕ} (hn : Odd n)
    {a b c d : Fin n → ℤ} (h : IsGoodDefiningRows a b c d)
    (hb0 : b ⟨0, hn.pos⟩ = 1) (hc0 : c ⟨0, hn.pos⟩ = 1) (hd0 : d ⟨0, hn.pos⟩ = 1)
    (hk1 : 1 ≤ k) (hk2 : 2 * k < n) {z : Fin (4 * n) → Bool}
    (hz : decodeQuad z = (a, b, c, d)) :
    ∑ i : Fin 5, barZMod2 (boolToPmOne (z (parity5Vars k hk2 i))) = 1 := by
  rw [Fin.sum_univ_five, parity5Vars_def]; dsimp
  have hdec := congrArg (fun q ↦ (q.1 ⟨k, by omega⟩, q.1 ⟨2 * k, hk2⟩,
    q.2.1 ⟨k, by omega⟩, q.2.2.1 ⟨k, by omega⟩, q.2.2.2 ⟨k, by omega⟩)) hz
  simp only [decodeQuad_def, decodeSeq_apply, Prod.mk.injEq] at hdec
  rw [hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2.1, hdec.2.2.2.2]
  simpa [add_assoc] using h.barZMod2_sum_eq_one hn hb0 hc0 hd0 hk1 hk2
/-- Soundness of the repaired length-5 parity CNF `parity5ClausesOddNeg`. -/
theorem IsGoodDefiningRows.satisfies_parity5ClausesOddNeg {n k : ℕ} (hn : Odd n)
    {a b c d : Fin n → ℤ} (h : IsGoodDefiningRows a b c d) (hb0 : b ⟨0, hn.pos⟩ = 1)
    (hc0 : c ⟨0, hn.pos⟩ = 1) (hd0 : d ⟨0, hn.pos⟩ = 1) (hk1 : 1 ≤ k) (hk2 : 2 * k < n)
    {z : Fin (4 * n) → Bool} (hz : decodeQuad z = (a, b, c, d)) :
    ∀ C ∈ parity5ClausesOddNeg (parity5Vars k hk2), evalClause C z = true :=
  (parity5ClausesOddNeg_iff (parity5Vars k hk2) z).mpr
    (sum_barZMod2_parity5Vars_eq_one hn h hb0 hc0 hd0 hk1 hk2 hz)
/-- Universal disproof of the even-negated length-5 parity CNF description (`good.tex` lines
768–769): no normalized good quadruple satisfies `parity5ClausesEvenNeg` for `1 ≤ k`, `2 * k < n`.
-/
theorem IsGoodDefiningRows.not_satisfies_parity5ClausesEvenNeg {n k : ℕ} (hn : Odd n)
    {a b c d : Fin n → ℤ} (h : IsGoodDefiningRows a b c d) (hb0 : b ⟨0, hn.pos⟩ = 1)
    (hc0 : c ⟨0, hn.pos⟩ = 1) (hd0 : d ⟨0, hn.pos⟩ = 1) (hk1 : 1 ≤ k) (hk2 : 2 * k < n)
    {z : Fin (4 * n) → Bool} (hz : decodeQuad z = (a, b, c, d)) :
    ¬ ∀ C ∈ parity5ClausesEvenNeg (parity5Vars k hk2), evalClause C z = true := by
  rw [parity5ClausesEvenNeg_iff, sum_barZMod2_parity5Vars_eq_one hn h hb0 hc0 hd0 hk1 hk2 hz]
  decide

private lemma good3_isGood :
    IsGoodDefiningRows (![1, 1, -1] : Fin 3 → ℤ) ![1, -1, -1] ![1, -1, -1] ![1, 1, 1] := by
  have h12 : ∀ (i : ℕ) (hi : i < 3) (_hi1 : 1 ≤ i) (h2i : 2 * i < 3),
      (⟨i, hi⟩ : Fin 3) = 1 ∧ (⟨3 - i, by omega⟩ : Fin 3) = 2 :=
    fun i _ _ _ ↦ ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
  have hs : ∀ x : Fin 3 → ℤ, x 1 = x 2 → IsSymmSeq x := fun x hx ↦
    (isSymmSeq_iff_half (by decide : Odd 3)).mpr fun i h1 h2 h3 ↦ by
      obtain ⟨e1, e2⟩ := h12 i h1 h2 h3; rw [e1, e2, hx]
  rw [isGoodDefiningRows_iff_seqPAF]
  refine ⟨isPmOneSeq_iff.mpr (by decide), isPmOneSeq_iff.mpr (by decide),
    isPmOneSeq_iff.mpr (by decide), isPmOneSeq_iff.mpr (by decide),
    (isSkewSeq_iff_half (by decide : Odd 3)).mpr ⟨rfl, fun i h1 h2 h3 ↦ by
      obtain ⟨e1, e2⟩ := h12 i h1 h2 h3; rw [e1, e2]; decide⟩,
    hs _ rfl, hs _ rfl, hs _ rfl, fun k ↦ by fin_cases k <;> decide⟩
/-- Concrete `n = 3, k = 1` witness refuting `good.tex` lines 768–769 (`parity5ClausesEvenNeg`)
and confirming `parity5ClausesOddNeg` and `parity3Clauses`. -/
theorem erratum2_witness_order3 :
    ∃ z : Fin (4 * 3) → Bool,
      IsGoodDefiningRows (decodeQuad z).1 (decodeQuad z).2.1
        (decodeQuad z).2.2.1 (decodeQuad z).2.2.2 ∧
      IsNormalizedSearchQuadruple (by decide : Odd 3) (decodeQuad z).1 (decodeQuad z).2.1
        (decodeQuad z).2.2.1 (decodeQuad z).2.2.2 ∧
      (∀ C ∈ parity5ClausesOddNeg (parity5Vars (n := 3) 1 (by decide)), evalClause C z = true) ∧
      (∃ C ∈ parity5ClausesEvenNeg (parity5Vars (n := 3) 1 (by decide)), evalClause C z = false) ∧
      (∀ C ∈ parity3Clauses (varIdx 3 1 ⟨1, by decide⟩) (varIdx 3 2 ⟨1, by decide⟩)
        (varIdx 3 3 ⟨1, by decide⟩), evalClause C z = true) := by
  let z : Fin (4 * 3) → Bool := encodeQuad (![1, 1, -1], ![1, -1, -1], ![1, -1, -1], ![1, 1, 1])
  have hdec : decodeQuad z = (![1, 1, -1], ![1, -1, -1], ![1, -1, -1], ![1, 1, 1]) :=
    decodeQuad_encodeQuad good3_isGood.isPmOneSeq_first good3_isGood.isPmOneSeq_second
      good3_isGood.isPmOneSeq_third good3_isGood.isPmOneSeq_fourth
  have he5 := good3_isGood.not_satisfies_parity5ClausesEvenNeg (by decide : Odd 3)
    rfl rfl rfl (by decide : 1 ≤ 1) (by decide : 2 * 1 < 3) hdec
  push Not at he5; obtain ⟨C, hC, hne⟩ := he5
  refine ⟨z, by rw [hdec]; exact good3_isGood, ?_,
    good3_isGood.satisfies_parity5ClausesOddNeg (by decide : Odd 3) rfl rfl rfl
      (by decide : 1 ≤ 1) (by decide : 2 * 1 < 3) hdec, ⟨C, hC, Bool.eq_false_iff.mpr hne⟩,
    good3_isGood.satisfies_parity3Clauses (n := 3) (m := 1) (by decide : Odd 3) rfl rfl rfl rfl
      hdec⟩
  rw [hdec, isNormalizedSearchQuadruple_iff]
  exact ⟨good3_isGood.isPmOneSeq_first, good3_isGood.isPmOneSeq_second,
    good3_isGood.isPmOneSeq_third, good3_isGood.isPmOneSeq_fourth, good3_isGood.isSkewSeq_first,
    good3_isGood.isSymmSeq_second, good3_isGood.isSymmSeq_third, good3_isGood.isSymmSeq_fourth,
    rfl, rfl, rfl⟩

/-- Literal refutation of `good.tex` lines 768–769: it is false that every Boolean encoding of
normalized good defining rows of odd order `n` satisfies the 16 even-negated length-5 clauses
`parity5ClausesEvenNeg` for `1 ≤ k`, `2 * k < n`. -/
theorem not_forall_parity5ClausesEvenNeg :
    ¬ ∀ {n k : ℕ} (hn : Odd n) {a b c d : Fin n → ℤ},
      IsGoodDefiningRows a b c d →
      b ⟨0, hn.pos⟩ = 1 → c ⟨0, hn.pos⟩ = 1 → d ⟨0, hn.pos⟩ = 1 →
      1 ≤ k → (hk2 : 2 * k < n) →
      ∀ z : Fin (4 * n) → Bool, decodeQuad z = (a, b, c, d) →
        ∀ C ∈ parity5ClausesEvenNeg (parity5Vars k hk2), evalClause C z = true := by
  intro h
  rcases erratum2_witness_order3 with ⟨z, hgood, hnorm, _, ⟨C, hC, hfalse⟩, _⟩
  rw [isNormalizedSearchQuadruple_iff] at hnorm
  have htrue := h (by decide : Odd 3) hgood hnorm.2.2.2.2.2.2.2.2.1 hnorm.2.2.2.2.2.2.2.2.2.1
    hnorm.2.2.2.2.2.2.2.2.2.2 (by decide : 1 ≤ 1) (by decide : 2 * 1 < 3) z rfl C hC
  simp [hfalse] at htrue

end UncompressionAndParity
end Papers.arxiv_1811_05094

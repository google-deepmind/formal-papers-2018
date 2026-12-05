module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianluca Amato, Maximilian F. Hasler,
   Giuseppe Melfi, Maurizio Parton, "Primitive abundant and weird numbers with many prime
   factors", arXiv:1802.07178v2, https://arxiv.org/abs/1802.07178, DOI:
   https://doi.org/10.1016/j.jnt.2019.02.027. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.PrimitiveWeird
public import Papers.arxiv_1802_07178.Structure

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Verified Prime-Power Branch-and-Bound and Interval-DP Certificate

Pure-`ℕ` prime-power branch-and-bound, subset-sum interval DP, and gap-inversion certificate for
ruling out primitive weird numbers with non-squarefree odd part and small `Ω(m)`
(`arXiv:1802.07178v2`, Section 4.2, Theorem 4.7, and Section 5).

## Main declarations

- Odd prime-power counts: `oddSqCount`, `hasOddCube`, `instDecidableHasOddCube`.
- Interval DP & fast subset-sum checkers: `subsetIntervalsCap`, `gapsUpTo`, `inIntervals`,
  `subsetIntervalsCap_sound`, `exists_mem_of_not_in_gapsUpTo`, `hasSubFast`, `hasSubFast_sound`.
- Branch-and-bound tree & soundness: `boundP`, `okTarget`, `canFinish`, `allRange`, `allWhile`,
  `checkCoprimeLeaf`, `checkFinalPP`, `checkTreeSlice`, `checkTreeAux`, `checkTree`,
  `checkFinalPP_sound`, `checkTreeAux_final_sound`.

## Source correspondence

`main.tex` (`arXiv:1802.07178v2`, Section 4.2 & Section 5):
- Supporting decision procedures and soundness certificates for Theorem 4.7
  (`Papers.arxiv_1802_07178.OddSquarePatterns`).
-/

public section
namespace Papers.arxiv_1802_07178
open Finset Nat
open scoped ArithmeticFunction.Omega ArithmeticFunction.sigma

/-- Number of odd prime factors `p` dividing `n` with multiplicity `≥ 2`. -/
@[expose] def oddSqCount (n : ℕ) : ℕ :=
  (n.primeFactors.filter (fun p ↦ 2 < p ∧ 2 ≤ n.factorization p)).card
theorem oddSqCount_def :
    oddSqCount = fun n ↦ (n.primeFactors.filter (fun p ↦ 2 < p ∧ 2 ≤ n.factorization p)).card :=
  rfl
@[simp, grind =] theorem oddSqCount_apply (n : ℕ) :
    oddSqCount n = (n.primeFactors.filter (fun p ↦ 2 < p ∧ 2 ≤ n.factorization p)).card := rfl

/-- Proposition asserting that `n` has an odd prime factor `p` with multiplicity `≥ 3`. -/
@[expose] def hasOddCube (n : ℕ) : Prop := ∃ p ∈ n.primeFactors, 2 < p ∧ 3 ≤ n.factorization p
theorem hasOddCube_def :
    hasOddCube = fun n ↦ ∃ p ∈ n.primeFactors, 2 < p ∧ 3 ≤ n.factorization p := rfl
@[simp, grind =] theorem hasOddCube_iff {n : ℕ} :
    hasOddCube n ↔ ∃ p ∈ n.primeFactors, 2 < p ∧ 3 ≤ n.factorization p := Iff.rfl
/-- Scoped computable decidability of `hasOddCube`. -/
scoped instance instDecidableHasOddCube (n : ℕ) : Decidable (hasOddCube n) :=
  decidable_of_iff' _ hasOddCube_iff

/-- Odd trial-division loop for `isPrimeBool`. -/
@[expose] def isPrimeLoop (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if n < d * d then true else if n % d == 0 then false else isPrimeLoop n fuel (d + 2)
/-- Pure-`ℕ` odd trial-division primality test. -/
@[expose] def isPrimeBool (n : ℕ) : Bool :=
  if n < 2 then false else if n == 2 then true
  else if n % 2 == 0 then false else isPrimeLoop n n 3
/-- Pure-`ℕ` sum of divisors of `p ^ e` (`1 + p + ... + p ^ e`). -/
@[expose] def sigmaPrimePow (p : ℕ) : ℕ → ℕ | 0 => 1 | e + 1 => p * sigmaPrimePow p e + 1
@[simp] theorem sigmaPrimePow_zero (p : ℕ) : sigmaPrimePow p 0 = 1 := rfl
@[simp] theorem sigmaPrimePow_succ (p e : ℕ) :
    sigmaPrimePow p (e + 1) = p * sigmaPrimePow p e + 1 := rfl
/-- Ordered insertion into a sorted `List ℕ`. -/
@[expose] def insertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x] | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys
/-- Insertion sort on `List ℕ`. -/
@[expose] def sortNat : List ℕ → List ℕ | [] => [] | x :: xs => insertNat x (sortNat xs)
/-- Product `∏ (p, e) ∈ facs, p ^ e` of a prime-power list. -/
@[expose] def facsProd : List (ℕ × ℕ) → ℕ | [] => 1 | (p, e) :: rest => p ^ e * facsProd rest
@[simp] theorem facsProd_nil : facsProd [] = 1 := rfl
@[simp] theorem facsProd_cons (p e : ℕ) (rest : List (ℕ × ℕ)) :
    facsProd ((p, e) :: rest) = p ^ e * facsProd rest := rfl
/-- List of all divisors generated from a prime-power list `facs`. -/
@[expose] def divisorsOfFacs : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: rest => (List.range (e + 1)).flatMap fun i ↦ (divisorsOfFacs rest).map (· * p ^ i)

/-- Fuel-bounded merge of two interval lists sorted by left endpoint. -/
@[expose] def mergeSorted : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, _ => [] | _ + 1, [], ys => ys | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x.1 ≤ y.1 then x :: mergeSorted fuel xs (y :: ys)
    else y :: mergeSorted fuel (x :: xs) ys
/-- Single-pass coalescing of intervals starting from `(ca, cb)`. -/
@[expose] def coalesce (ca cb : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(ca, cb)]
  | (a, b) :: zs =>
    if cb + 1 < a then (ca, cb) :: coalesce a b zs else coalesce ca (max cb b) zs
/-- Merges and coalesces two sorted interval lists. -/
@[expose] def mergeIntervals : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], ys => ys | xs, [] => xs
  | x :: xs, y :: ys =>
    if x.1 ≤ y.1 then coalesce x.1 x.2 (mergeSorted (xs.length + ys.length + 1) xs (y :: ys))
    else coalesce y.1 y.2 (mergeSorted (xs.length + ys.length + 1) (x :: xs) ys)
/-- Shifts intervals by `d`, keeping those starting `≤ cap`. -/
@[expose] def shiftCap (cap d : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [] | (a, b) :: rest => if a + d ≤ cap then (a + d, b + d) :: shiftCap cap d rest else []
/-- Accumulator loop for `subsetIntervalsCap`. -/
@[expose] def subsetIntervalsAuxCap (cap : ℕ) : List (ℕ × ℕ) → List ℕ → List (ℕ × ℕ)
  | iv, [] => iv
  | iv, d :: ds =>
    if d ≤ cap then subsetIntervalsAuxCap cap (mergeIntervals iv (shiftCap cap d iv)) ds
    else subsetIntervalsAuxCap cap iv ds
/-- Subset-sum interval DP up to `cap` on divisor list `ds`. -/
@[expose] def subsetIntervalsCap (cap : ℕ) (ds : List ℕ) : List (ℕ × ℕ) :=
  subsetIntervalsAuxCap cap [(0, 0)] ds

/-- Strict gaps between adjacent intervals in `iv`. -/
@[expose] def gapsOf : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] | [_] => []
  | (_, b₁) :: (a₂, b₂) :: rest =>
    if b₁ + 1 < a₂ then (b₁ + 1, a₂ - 1) :: gapsOf ((a₂, b₂) :: rest)
    else gapsOf ((a₂, b₂) :: rest)
/-- Uncovered gaps up to `cap` between intervals in `iv`. -/
@[expose] def gapsUpTo (cap : ℕ) (iv : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  gapsOf iv ++ match iv.getLast? with
    | none => [(0, cap)] | some (_, b) => if b < cap then [(b + 1, cap)] else []
/-- Boolean membership test for `x` in an interval list `iv`. -/
@[expose] def inIntervals (iv : List (ℕ × ℕ)) (x : ℕ) : Bool :=
  iv.any fun ab ↦ ab.1 ≤ x && x ≤ ab.2
/-- Target odd-square/odd-cube pattern test at leaf depth. -/
@[expose] def okTarget (isSeven : Bool) (oddSq : ℕ) (oddCu : Bool) : Bool :=
  if isSeven then oddCu || (2 ≤ oddSq) else 1 ≤ oddSq
theorem okTarget_def (isSeven : Bool) (oddSq : ℕ) (oddCu : Bool) :
    okTarget isSeven oddSq oddCu = (if isSeven then oddCu || (2 ≤ oddSq) else 1 ≤ oddSq) := rfl
/-- Feasibility test for reaching the target odd-square/odd-cube pattern in `rem` factors. -/
@[expose] def canFinish (isSeven : Bool) (rem oddSq : ℕ) (oddCu : Bool) : Bool :=
  if isSeven then oddCu || (2 ≤ oddSq) || (oddSq == 1 && 2 ≤ rem) || (oddSq == 0 && 3 ≤ rem)
  else (1 ≤ oddSq) || (2 ≤ rem)
theorem canFinish_def (isSeven : Bool) (rem oddSq : ℕ) (oddCu : Bool) :
    canFinish isSeven rem oddSq oddCu =
      (if isSeven then oddCu || (2 ≤ oddSq) || (oddSq == 1 && 2 ≤ rem) || (oddSq == 0 && 3 ≤ rem)
      else (1 ≤ oddSq) || (2 ≤ rem)) := rfl
/-- Euler-product upper-bound test `2 * n * (p - 1) ^ rem < s * p ^ rem`. -/
@[expose] def boundP (rem n s p : ℕ) : Bool := 2 * n * (p - 1) ^ rem < s * p ^ rem
theorem boundP_def (rem n s p : ℕ) :
    boundP rem n s p = decide (2 * n * (p - 1) ^ rem < s * p ^ rem) := rfl

/-- Little-endian bit decomposition of `n`. -/
@[expose] def natToBits : ℕ → ℕ → List Bool
  | 0, _ => [] | fuel + 1, n => if n == 0 then [] else (n % 2 == 1) :: natToBits fuel (n / 2)
/-- Reconstructs `ℕ` from little-endian bits. -/
@[expose] def bitsToNat : List Bool → ℕ
  | [] => 0 | b :: bs => 2 * bitsToNat bs + (if b then 1 else 0)
/-- Kernel WHNF normalizer for 64-bit `ℕ` values (`forceNat n = n`). -/
@[expose] def forceNat (n : ℕ) : ℕ :=
  if n < 18446744073709551616 then bitsToNat (natToBits 64 n) else n

/-- Binary-tree range quantifier helper for `allRange`. -/
@[expose] def allRangeTree (body : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true | _, q, 1 => body q | 0, _, _ + 2 => false
  | fuel + 1, q, len =>
    allRangeTree body fuel q (len / 2) && allRangeTree body fuel (q + len / 2) (len - len / 2)
/-- Balanced binary-tree universal quantifier over `[q, q + len)`. -/
@[expose] def allRange (body : ℕ → Bool) (q len : ℕ) : Bool :=
  if len ≤ 1073741824 then allRangeTree body 30 q len else false
/-- Binary-tree guarded range quantifier helper for `allWhile`. -/
@[expose] def allWhileTree (cond body : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true | _, p, 1 => if !cond p then true else body p | 0, _, _ + 2 => false
  | fuel + 1, p, len => if !cond p then true else
    allWhileTree cond body fuel p (len / 2) &&
      allWhileTree cond body fuel (p + len / 2) (len - len / 2)
/-- Balanced binary-tree universal quantifier over `[p, p + fuel)` guarded by monotone `cond`. -/
@[expose] def allWhile (cond body : ℕ → Bool) (fuel p : ℕ) : Bool :=
  if fuel ≤ 1073741824 then allWhileTree cond body 30 p fuel else false
/-- Universal quantifier over exponents `1 ≤ e ≤ k`. -/
@[expose] def checkExps (body : ℕ → Bool) : ℕ → Bool
  | 0 => true | k + 1 => body (k + 1) && checkExps body k

/-- Fast bounded-skip greedy subset-sum pre-check on descending divisor lists. -/
@[expose] def hasSubFast : ℕ → List ℕ → ℕ → ℕ → Bool
  | _, _, _, 0 => true | _, [], _, _ + 1 => false
  | skips, d :: ds, rem, t =>
    if rem < t then false else if d ≤ t then
      if hasSubFast skips ds (rem - d) (t - d) then true
      else match skips with | 0 => false | s' + 1 => hasSubFast s' ds (rem - d) t
    else hasSubFast skips ds (rem - d) t

/-- Coprime leaf check (`rem = 1`): fast subset-sum check, bulk DP interval, and gap inversion. -/
@[expose] def checkCoprimeLeaf (facs : List (ℕ × ℕ)) (n s d lo hi : ℕ) : Bool :=
  if hi < lo + 1 then true else
    let divs := sortNat (divisorsOfFacs facs); let pdivs := divs.filter (· < n)
    let dsDesc := divs.reverse; let tot := dsDesc.sum
    let directOk := if hi - lo ≤ 200 then
      allRange (fun q ↦ if !isPrimeBool q then true else
        let delta := s - d * q
        hasSubFast 2 dsDesc tot delta ||
          pdivs.any fun t ↦ q * t ≤ delta && hasSubFast 2 dsDesc tot (delta - q * t))
        (lo + 1) (hi - lo) else false
    if directOk then true else
      let dmax := forceNat (s - d * (lo + 1)); let ivs := subsetIntervalsCap dmax divs
      ivs.any (fun ab ↦ ab.1 ≤ s - d * hi && dmax ≤ ab.2) ||
        (gapsUpTo dmax ivs).all fun g ↦ if s < g.1 then true else
          let qLo := max (lo + 1) (if g.2 < s then (s - g.2 + d - 1) / d else 0)
          let qHi := min hi ((s - g.1) / d)
          allRange (fun q ↦ if !isPrimeBool q then true else
            let delta := s - d * q
            inIntervals ivs delta ||
              pdivs.any fun t ↦ q * t ≤ delta && inIntervals ivs (delta - q * t))
            qLo (qHi + 1 - qLo)
/-- Single-candidate final prime-power check (`e = rem ≥ 2`, `pFin = s / d + 1`). -/
@[expose] def checkFinalPP (facs : List (ℕ × ℕ)) (n s d rem pFin : ℕ) : Bool :=
  let sPe := sigmaPrimePow pFin rem; let sPe1 := sigmaPrimePow pFin (rem - 1)
  let pe := pFin ^ rem
  if !(2 * n * pe < s * sPe && s * sPe1 < 2 * n * pFin ^ (rem - 1)) then true
  else if !facs.all (fun qa ↦
      let u := s / sigmaPrimePow qa.1 qa.2; (s - u) * sPe1 < (d + u) * pe) then true
  else
    let delta := forceNat (s * sPe - 2 * (n * pe))
    let pdivs := sortNat ((divisorsOfFacs ((pFin, rem) :: facs)).filter (· < n * pe))
    let dsDesc := pdivs.reverse
    hasSubFast 3 dsDesc dsDesc.sum delta || inIntervals (subsetIntervalsCap delta pdivs) delta
/-- Per-prime body of `checkTreeSlice`. -/
@[expose] def checkTreeSliceBody (checkRec : ℕ → ℕ → ℕ → ℕ → Bool → ℕ → List (ℕ × ℕ) → Bool)
    (isSeven : Bool) (n s rem oddSq : ℕ) (oddCu : Bool) (facs : List (ℕ × ℕ)) (p : ℕ) : Bool :=
  if !isPrimeBool p then true else
    let pf := forceNat p
    checkExps (fun e ↦
      let newSq := oddSq + (if 2 < pf && 2 ≤ e then 1 else 0)
      let newCu := oddCu || (2 < pf && 3 ≤ e)
      if !canFinish isSeven (rem - e) newSq newCu then true else
        let sp := sigmaPrimePow pf e; let pe := pf ^ e
        if !(s * sp < 2 * n * pe) then true else
          checkRec (forceNat (n * pe)) (forceNat (s * sp))
            (rem - e) newSq newCu pf ((pf, e) :: facs)) (rem - 1)
/-- Prime-range slice `[pLo, pLo + len)` of `checkTreeAux` for split certificates. -/
@[expose] def checkTreeSlice (checkRec : ℕ → ℕ → ℕ → ℕ → Bool → ℕ → List (ℕ × ℕ) → Bool)
    (isSeven : Bool) (n s rem oddSq : ℕ) (oddCu : Bool) (facs : List (ℕ × ℕ))
    (len pLo : ℕ) : Bool :=
  allWhile (boundP rem n s) (checkTreeSliceBody checkRec isSeven n s rem oddSq oddCu facs) len pLo
theorem checkTreeSlice_def (checkRec : ℕ → ℕ → ℕ → ℕ → Bool → ℕ → List (ℕ × ℕ) → Bool)
    (isSeven : Bool) (n s rem oddSq : ℕ) (oddCu : Bool) (facs : List (ℕ × ℕ)) (len pLo : ℕ) :
    checkTreeSlice checkRec isSeven n s rem oddSq oddCu facs len pLo = allWhile (boundP rem n s)
      (checkTreeSliceBody checkRec isSeven n s rem oddSq oddCu facs) len pLo := rfl
theorem checkTreeSliceBody_def (checkRec : ℕ → ℕ → ℕ → ℕ → Bool → ℕ → List (ℕ × ℕ) → Bool)
    (isSeven : Bool) (n s rem oddSq : ℕ) (oddCu : Bool) (facs : List (ℕ × ℕ)) (p : ℕ) :
    checkTreeSliceBody checkRec isSeven n s rem oddSq oddCu facs p =
      (if !isPrimeBool p then true else
        let pf := forceNat p
        checkExps (fun e ↦
          let newSq := oddSq + (if 2 < pf && 2 ≤ e then 1 else 0)
          let newCu := oddCu || (2 < pf && 3 ≤ e)
          if !canFinish isSeven (rem - e) newSq newCu then true else
            let sp := sigmaPrimePow pf e; let pe := pf ^ e
            if !(s * sp < 2 * n * pe) then true else
              checkRec (forceNat (n * pe)) (forceNat (s * sp))
                (rem - e) newSq newCu pf ((pf, e) :: facs)) (rem - 1)) := rfl

/-- Structural-fuel recursive prime-power branch-and-bound checker. -/
@[expose] def checkTreeAux : ℕ → Bool → ℕ → ℕ → ℕ → ℕ → Bool → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | fuelRem + 1, isSeven, n, s, rem, oddSq, oddCu, lastP, facs =>
    let d := 2 * n - s
    if rem == 0 then false else if rem == 1 then
      if !okTarget isSeven oddSq oddCu then true else
        let lo := forceNat (facs.foldl (fun acc qa ↦
          let u := s / sigmaPrimePow qa.1 qa.2; max acc ((s - u) / (d + u))) lastP)
        checkCoprimeLeaf facs n s d lo ((s - 1) / d)
    else
      let pFin := s / d + 1
      let finOk := if lastP < pFin && 2 < pFin && isPrimeBool pFin &&
          okTarget isSeven (oddSq + 1) (oddCu || (3 ≤ rem)) then
        checkFinalPP facs n s d rem pFin else true
      if !finOk then false
      else if !(canFinish isSeven (rem - 1) oddSq oddCu ||
          (isSeven && oddSq == 0 && 4 ≤ rem)) then true
      else
        let pStart := max lastP (s / d) + 1; let pMax := max 8 (3 * rem * s / d + 2)
        checkTreeSlice (checkTreeAux fuelRem isSeven) isSeven n s rem oddSq oddCu facs
          (pMax + 1 - pStart) pStart
theorem checkTreeAux_one (fuelRem : ℕ) (isSeven : Bool) (n s oddSq : ℕ) (oddCu : Bool)
    (lastP : ℕ) (facs : List (ℕ × ℕ)) :
    checkTreeAux (fuelRem + 1) isSeven n s 1 oddSq oddCu lastP facs =
      (if !okTarget isSeven oddSq oddCu then true else
        let d := 2 * n - s
        checkCoprimeLeaf facs n s d (forceNat (facs.foldl (fun acc qa ↦
          let u := s / sigmaPrimePow qa.1 qa.2; max acc ((s - u) / (d + u))) lastP))
          ((s - 1) / d)) := rfl
theorem checkTreeAux_of_two_le (fuelRem : ℕ) (isSeven : Bool) (n s rem oddSq : ℕ)
    (oddCu : Bool) (lastP : ℕ) (facs : List (ℕ × ℕ)) (hrem : 2 ≤ rem)
    (hfin : isPrimeBool (s / (2 * n - s) + 1) = false ∨ s / (2 * n - s) + 1 ≤ 2)
    (hcan : canFinish isSeven (rem - 1) oddSq oddCu = true) :
    checkTreeAux (fuelRem + 1) isSeven n s rem oddSq oddCu lastP facs =
      checkTreeSlice (checkTreeAux fuelRem isSeven) isSeven n s rem oddSq oddCu facs
        (max 8 (3 * rem * s / (2 * n - s) + 2) + 1 - (max lastP (s / (2 * n - s)) + 1))
        (max lastP (s / (2 * n - s)) + 1) := by
  dsimp [checkTreeAux]
  have hf : (lastP < s / (2 * n - s) + 1 && 2 < s / (2 * n - s) + 1 &&
      isPrimeBool (s / (2 * n - s) + 1) &&
      okTarget isSeven (oddSq + 1) (oddCu || decide (3 ≤ rem))) = false :=
    hfin.elim (fun hp ↦ by simp [hp]) (fun _ ↦ by simp [show ¬ 2 < s / (2 * n - s) + 1 by omega])
  simp only [beq_false_of_ne (show rem ≠ 0 by omega), beq_false_of_ne (show rem ≠ 1 by omega),
    hf, hcan, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.true_or]
/-- Extracting slice acceptance from `checkTreeAux` at depth `rem ≥ 2`. -/
theorem checkTreeSlice_of_checkTreeAux {fuelRem : ℕ} {isSeven : Bool} {n s rem oddSq : ℕ}
    {oddCu : Bool} {lastP : ℕ} {facs : List (ℕ × ℕ)} (hrem : 2 ≤ rem)
    (htree : checkTreeAux (fuelRem + 1) isSeven n s rem oddSq oddCu lastP facs = true)
    (hguard : (canFinish isSeven (rem - 1) oddSq oddCu ||
        (isSeven && oddSq == 0 && 4 ≤ rem)) = true) :
    checkTreeSlice (checkTreeAux fuelRem isSeven) isSeven n s rem oddSq oddCu facs
      (max 8 (3 * rem * s / (2 * n - s) + 2) + 1 - (max lastP (s / (2 * n - s)) + 1))
      (max lastP (s / (2 * n - s)) + 1) = true := by
  dsimp [checkTreeAux] at htree
  simp only [beq_false_of_ne (show rem ≠ 0 by omega), beq_false_of_ne (show rem ≠ 1 by omega),
    Bool.false_eq_true, ↓reduceIte] at htree
  revert htree
  cases (if lastP < s / (2 * n - s) + 1 && 2 < s / (2 * n - s) + 1 &&
      isPrimeBool (s / (2 * n - s) + 1) &&
      okTarget isSeven (oddSq + 1) (oddCu || decide (3 ≤ rem)) then
    checkFinalPP facs n s (2 * n - s) rem (s / (2 * n - s) + 1) else true) <;> simp [hguard]
/-- Top-level branch-and-bound certificate checker. -/
@[expose] def checkTree (isSeven : Bool) (n s rem oddSq : ℕ) (oddCu : Bool)
    (lastP : ℕ) (facs : List (ℕ × ℕ)) : Bool :=
  checkTreeAux rem isSeven n s rem oddSq oddCu lastP facs
theorem checkTree_def (isSeven : Bool) (n s rem oddSq : ℕ) (oddCu : Bool)
    (lastP : ℕ) (facs : List (ℕ × ℕ)) :
    checkTree isSeven n s rem oddSq oddCu lastP facs =
      checkTreeAux rem isSeven n s rem oddSq oddCu lastP facs := rfl
private theorem isPrimeLoop_iff {n : ℕ} (hn3 : 3 ≤ n) (hn_odd : n % 2 = 1) :
    ∀ fuel d : ℕ, 3 ≤ d → d % 2 = 1 → n < (d + 2 * fuel) ^ 2 →
      (isPrimeLoop n fuel d = true ↔ ∀ m : ℕ, d ≤ m → m % 2 = 1 → m * m ≤ n → ¬ m ∣ n)
  | 0, d, _, _, hbound => by
    have hlt : n < d * d := by simpa [sq] using hbound
    exact ⟨fun _ m hm _ _ _ ↦ by have := Nat.mul_le_mul hm hm; omega, fun _ ↦ rfl⟩
  | fuel + 1, d, _, hd_odd, hbound => by
    rw [isPrimeLoop]; split_ifs with hlt hdiv
    · exact ⟨fun _ m hm _ _ _ ↦ by have := Nat.mul_le_mul hm hm; omega, fun _ ↦ rfl⟩
    · simp only [false_iff, not_forall, Classical.not_not]
      exact ⟨d, le_rfl, hd_odd, Nat.le_of_not_lt hlt, Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdiv)⟩
    · have hndvd : ¬ d ∣ n := fun h ↦ by simp [Nat.mod_eq_zero_of_dvd h] at hdiv
      rw [isPrimeLoop_iff hn3 hn_odd fuel (d + 2) (by omega) (by omega)
        (by simpa [show d + 2 + 2 * fuel = d + 2 * (fuel + 1) by omega] using hbound)]
      exact ⟨fun ih m hm hmod hmsq hdvd ↦ (eq_or_lt_of_le hm).elim
        (fun h ↦ hndvd (h ▸ hdvd)) (fun _ ↦ ih m (by omega) hmod hmsq hdvd),
        fun h m hm hmod hmsq hdvd ↦ h m (by omega) hmod hmsq hdvd⟩

/-- `isPrimeBool n = true` iff `n.Prime`. -/
theorem isPrimeBool_eq_true_iff {n : ℕ} : isPrimeBool n = true ↔ n.Prime := by
  rw [isPrimeBool]; split_ifs with h2 heq2 heven
  · exact ⟨fun h ↦ by simp at h, fun hp ↦ absurd hp.two_le (by omega)⟩
  · have hn2 := beq_iff_eq.mp heq2; subst hn2; exact ⟨fun _ ↦ prime_two, fun _ ↦ rfl⟩
  · have hdvd2 := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp heven)
    exact ⟨fun h ↦ by simp at h, fun hp ↦ ((Nat.dvd_prime hp).mp hdvd2).elim
      (fun _ ↦ by omega) (fun h ↦ absurd h.symm (by simpa using heq2))⟩
  · have hmod0 : n % 2 ≠ 0 := by simpa using heven
    rw [isPrimeLoop_iff (by omega) (by omega) n 3 le_rfl rfl (by nlinarith)]
    refine ⟨fun h ↦ ?_, fun hp m hm3 _ hmsq hdvd ↦ ?_⟩
    · by_contra hnp
      have hm_pr := Nat.minFac_prime (n := n) (by omega); have hm_dvd := Nat.minFac_dvd n
      have hne2 : n.minFac ≠ 2 := fun h2 ↦ hmod0 (Nat.mod_eq_zero_of_dvd (h2 ▸ hm_dvd))
      exact h n.minFac (by have := hm_pr.two_le; omega)
        (hm_pr.eq_two_or_odd.elim (fun h2 ↦ absurd h2 hne2) id)
        (by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp) hm_dvd
    · have : m < n := by nlinarith
      rcases hp.eq_one_or_self_of_dvd m hdvd with rfl | rfl <;> omega

theorem sigmaPrimePow_eq {p e : ℕ} (hp : p.Prime) : sigmaPrimePow p e = σ 1 (p ^ e) := by
  induction e with
  | zero => simp [sigmaPrimePow]
  | succ k ih => rw [sigmaPrimePow, ih, ArithmeticFunction.sigma_prime_pow_succ hp k, pow_one]
private theorem insertNat_perm (x : ℕ) (l : List ℕ) : (insertNat x l).Perm (x :: l) := by
  induction l with
  | nil => simp [insertNat]
  | cons y ys ih => rw [insertNat]; split_ifs; exacts [.refl _, (ih.cons y).trans (.swap x y ys)]
theorem sortNat_perm (l : List ℕ) : (sortNat l).Perm l := by
  induction l with
  | nil => simp [sortNat]
  | cons x xs ih => exact (insertNat_perm x (sortNat xs)).trans (ih.cons x)
theorem facsProd_pos : ∀ facs : List (ℕ × ℕ), (∀ pe ∈ facs, pe.1.Prime) → 0 < facsProd facs
  | [], _ => Nat.one_pos
  | (p, e) :: rest, h => mul_pos (pow_pos (h (p, e) (by simp)).pos e)
      (facsProd_pos rest fun pe hpe ↦ h pe (by simp [hpe]))
theorem prime_coprime_facsProd {p : ℕ} (hp : p.Prime) :
    ∀ rest : List (ℕ × ℕ), (∀ pe ∈ rest, pe.1.Prime) → p ∉ rest.map Prod.fst →
      p.Coprime (facsProd rest)
  | [], _, _ => Nat.coprime_one_right p
  | (q, e) :: rest, hpr, hnot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    exact (((Nat.coprime_primes hp (hpr (q, e) (by simp))).mpr hnot.1).pow_right e).mul_right
      (prime_coprime_facsProd hp rest (fun pe hpe ↦ hpr pe (by simp [hpe])) hnot.2)
private theorem divisorsOfFacs_spec :
    ∀ facs : List (ℕ × ℕ), (∀ pe ∈ facs, pe.1.Prime) → (facs.map Prod.fst).Nodup →
      (divisorsOfFacs facs).Nodup ∧ (divisorsOfFacs facs).toFinset = (facsProd facs).divisors
  | [], _, _ => by simp [divisorsOfFacs, facsProd]
  | (p, e) :: rest, hpr, hnod => by
    simp only [List.map_cons, List.nodup_cons] at hnod
    have hp : p.Prime := hpr (p, e) List.mem_cons_self
    have hpr_r : ∀ pe ∈ rest, pe.1.Prime := fun pe hpe ↦ hpr pe (List.mem_cons_of_mem _ hpe)
    obtain ⟨hnod_ds, hfin_ds⟩ := divisorsOfFacs_spec rest hpr_r hnod.2
    have hm_pos := facsProd_pos rest hpr_r
    have hcop : p.Coprime (facsProd rest) := prime_coprime_facsProd hp rest hpr_r hnod.1
    have hds_dvd : ∀ d ∈ divisorsOfFacs rest, d ∣ facsProd rest := fun d hd ↦
      (Nat.mem_divisors.mp (hfin_ds ▸ List.mem_toFinset.mpr hd)).1
    refine ⟨?_, ?_⟩
    · rw [divisorsOfFacs, List.nodup_flatMap]
      refine ⟨fun i _ ↦ hnod_ds.map (mul_left_injective₀ (pow_ne_zero i hp.ne_zero)),
        List.nodup_range.imp_of_mem fun {i j} _ _ hij x hxi hxj ↦ ?_⟩
      rcases List.mem_map.mp hxi with ⟨d₁, hd₁, rfl⟩
      rcases List.mem_map.mp hxj with ⟨d₂, hd₂, heq⟩
      have h0 : ∀ d ∈ divisorsOfFacs rest, d ≠ 0 ∧ d.factorization p = 0 := fun d hd ↦
        ⟨(Nat.pos_of_mem_divisors (hfin_ds ▸ List.mem_toFinset.mpr hd)).ne',
          Finsupp.notMem_support_iff.mp (support_factorization d ▸
            hp.notMem_primeFactors_of_coprime (hcop.coprime_dvd_right (hds_dvd d hd)))⟩
      have hfac := congr_arg (fun z ↦ z.factorization p) heq
      simp only [factorization_mul (h0 d₁ hd₁).1 (pow_ne_zero i hp.ne_zero),
        factorization_mul (h0 d₂ hd₂).1 (pow_ne_zero j hp.ne_zero), Finsupp.add_apply,
        hp.factorization_pow, Finsupp.single_eq_same, (h0 d₁ hd₁).2, (h0 d₂ hd₂).2,
        zero_add] at hfac
      exact hij hfac.symm
    · ext x; rw [List.mem_toFinset, Nat.mem_divisors, divisorsOfFacs, List.mem_flatMap, facsProd]
      have hprod_ne := mul_ne_zero (pow_ne_zero e hp.ne_zero) hm_pos.ne'
      refine ⟨?_, fun ⟨hxdvd, _⟩ ↦ ?_⟩
      · rintro ⟨i, hi, hx⟩; rw [List.mem_range] at hi; rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
        exact ⟨mul_comm (p ^ e) _ ▸
          mul_dvd_mul (hds_dvd d hd) (pow_dvd_pow p (by omega)), hprod_ne⟩
      · have hx0 := ne_zero_of_dvd_ne_zero hprod_ne hxdvd; set i := x.factorization p
        have hfp : (facsProd rest).factorization p = 0 := Finsupp.notMem_support_iff.mp
          (support_factorization _ ▸ hp.notMem_primeFactors_of_coprime hcop)
        have hi_le : i ≤ e := by
          have hle := (Nat.factorization_le_iff_dvd hx0 hprod_ne).mpr hxdvd p
          rwa [factorization_mul (pow_ne_zero e hp.ne_zero) hm_pos.ne', Finsupp.add_apply,
            hp.factorization_pow, Finsupp.single_eq_same, hfp, add_zero] at hle
        set d := x / p ^ i
        have hxd : x = d * p ^ i := (Nat.div_mul_cancel (ordProj_dvd x p)).symm
        have hd_cop : d.Coprime (p ^ e) := ((hp.coprime_iff_not_dvd.mpr fun hpd ↦ by
          have hpi1 : p ^ (i + 1) ∣ x := by
            rw [hxd, _root_.pow_succ, mul_comm d (p ^ i)]; exact mul_dvd_mul_left (p ^ i) hpd
          have := (hp.pow_dvd_iff_le_factorization hx0).mp hpi1; omega).symm).pow_right e
        exact ⟨i, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨d, List.mem_toFinset.mp
          (hfin_ds ▸ Nat.mem_divisors.mpr
            ⟨hd_cop.dvd_of_dvd_mul_left ((dvd_mul_right d (p ^ i)).trans (hxd ▸ hxdvd)),
              hm_pos.ne'⟩), hxd.symm⟩⟩
theorem divisorsOfFacs_nodup {facs : List (ℕ × ℕ)} (hpr : ∀ pe ∈ facs, pe.1.Prime)
    (hnod : (facs.map Prod.fst).Nodup) : (divisorsOfFacs facs).Nodup :=
  (divisorsOfFacs_spec facs hpr hnod).1
theorem divisorsOfFacs_toFinset {facs : List (ℕ × ℕ)} (hpr : ∀ pe ∈ facs, pe.1.Prime)
    (hnod : (facs.map Prod.fst).Nodup) :
    (divisorsOfFacs facs).toFinset = (facsProd facs).divisors :=
  (divisorsOfFacs_spec facs hpr hnod).2
private def Cov (A : Finset ℕ) (iv : List (ℕ × ℕ)) : Prop :=
  ∀ ab ∈ iv, ∀ x : ℕ, ab.1 ≤ x → x ≤ ab.2 → Nat.SubsetSum A x
private theorem cov_mono {A B : Finset ℕ} (hAB : A ⊆ B) {iv : List (ℕ × ℕ)} (h : Cov A iv) :
    Cov B iv := fun ab hab x h1 h2 ↦ Nat.subsetSum_mono hAB (h ab hab x h1 h2)
private theorem mergeSorted_cov {C : Finset ℕ} :
    ∀ (fuel : ℕ) {xs ys : List (ℕ × ℕ)}, Cov C xs → Cov C ys → Cov C (mergeSorted fuel xs ys)
  | 0, _, _, _, _ => fun _ hp ↦ by simp [mergeSorted] at hp
  | _ + 1, [], _, _, hys => hys
  | _ + 1, _ :: _, [], hxs, _ => hxs
  | fuel + 1, x' :: xs, y' :: ys, hxs, hys => by
    rw [mergeSorted]; split_ifs
    · intro p hp z h1 h2; rcases List.mem_cons.mp hp with rfl | hp'
      · exact hxs p List.mem_cons_self z h1 h2
      · exact mergeSorted_cov fuel (fun q hq ↦ hxs q (.tail _ hq)) hys p hp' z h1 h2
    · intro p hp z h1 h2; rcases List.mem_cons.mp hp with rfl | hp'
      · exact hys p List.mem_cons_self z h1 h2
      · exact mergeSorted_cov fuel hxs (fun q hq ↦ hys q (.tail _ hq)) p hp' z h1 h2
private theorem coalesce_spec {C : Finset ℕ} :
    ∀ (ca cb : ℕ) (zs : List (ℕ × ℕ)),
      (∀ x : ℕ, ca ≤ x → x ≤ cb → Nat.SubsetSum C x) → Cov C zs →
      Cov C (coalesce ca cb zs) ∧
        ∃ h : coalesce ca cb zs ≠ [], ((coalesce ca cb zs).head h).1 = ca
  | ca, cb, [], hc, _ => ⟨fun p hp x h1 h2 ↦ by
      simp only [coalesce, List.mem_singleton] at hp; subst hp; exact hc x h1 h2,
    List.cons_ne_nil _ _, rfl⟩
  | ca, cb, (a, b) :: zs, hc, hzs => by
    rw [coalesce]; split_ifs with hlt
    · obtain ⟨hcov, _, _⟩ := coalesce_spec a b zs
        (fun y h1 h2 ↦ hzs (a, b) List.mem_cons_self y h1 h2) fun q hq ↦ hzs q (.tail _ hq)
      exact ⟨fun p hp x h1 h2 ↦ (List.mem_cons.mp hp).elim
        (fun e ↦ by subst e; exact hc x h1 h2) (fun hp' ↦ hcov p hp' x h1 h2),
        List.cons_ne_nil _ _, rfl⟩
    · exact coalesce_spec ca (max cb b) zs
        (fun x h1 h2 ↦ if hcb : x ≤ cb then hc x h1 hcb
          else hzs (a, b) List.mem_cons_self x (by omega) (by omega))
        fun q hq ↦ hzs q (.tail _ hq)
private theorem mergeIntervals_spec {C : Finset ℕ} {xs ys : List (ℕ × ℕ)} (hxs : Cov C xs)
    (hys : Cov C ys) (hxs_ne : xs ≠ []) (hx0 : (xs.head hxs_ne).1 = 0) :
    Cov C (mergeIntervals xs ys) ∧ ∃ h : mergeIntervals xs ys ≠ [],
      ((mergeIntervals xs ys).head h).1 = 0 := by
  rcases xs with _ | ⟨p₁, xs'⟩; · exact absurd rfl hxs_ne
  rcases ys with _ | ⟨p₂, ys'⟩; · exact ⟨hxs, hxs_ne, hx0⟩
  rw [mergeIntervals]; simp only [List.head_cons] at hx0; split_ifs with hle
  · have h := coalesce_spec p₁.1 p₁.2
      (mergeSorted (xs'.length + ys'.length + 1) xs' (p₂ :: ys'))
      (fun y h1 h2 ↦ hxs p₁ List.mem_cons_self y h1 h2)
      (mergeSorted_cov _ (fun q hq ↦ hxs q (.tail _ hq)) hys)
    exact ⟨h.1, h.2.1, h.2.2.trans hx0⟩
  · have h := coalesce_spec p₂.1 p₂.2
      (mergeSorted (xs'.length + ys'.length + 1) (p₁ :: xs') ys')
      (fun y h1 h2 ↦ hys p₂ List.mem_cons_self y h1 h2)
      (mergeSorted_cov _ hxs fun q hq ↦ hys q (.tail _ hq))
    exact ⟨h.1, h.2.1, by rw [h.2.2]; omega⟩
private theorem shiftCap_cov {A : Finset ℕ} {cap d : ℕ} (hd : d ∉ A) :
    ∀ {iv : List (ℕ × ℕ)}, Cov A iv → Cov (insert d A) (shiftCap cap d iv)
  | [], _ => fun _ hp ↦ by simp [shiftCap] at hp
  | (a, b) :: rest, hcov => by
    rw [shiftCap]; split_ifs
    · intro p hp x hx1 hx2; rcases List.mem_cons.mp hp with rfl | hp'
      · obtain ⟨S, hS, hsum⟩ :=
          Nat.subsetSum_iff.mp (hcov (a, b) List.mem_cons_self (x - d) (by omega) (by omega))
        exact Nat.subsetSum_iff.mpr ⟨insert d S, Finset.insert_subset_insert d hS,
          by rw [Finset.sum_insert (fun h ↦ hd (hS h)), hsum]; omega⟩
      · exact shiftCap_cov hd (fun q hq ↦ hcov q (.tail _ hq)) p hp' x hx1 hx2
    · intro _ hp; simp at hp
private theorem subsetIntervalsAuxCap_spec (cap : ℕ) :
    ∀ (ds : List ℕ) (A : Finset ℕ) (iv : List (ℕ × ℕ)),
      ds.Nodup → Disjoint A ds.toFinset → Cov A iv → ∀ hne : iv ≠ [], (iv.head hne).1 = 0 →
      Cov (A ∪ ds.toFinset) (subsetIntervalsAuxCap cap iv ds) ∧
        ∃ h : subsetIntervalsAuxCap cap iv ds ≠ [],
          ((subsetIntervalsAuxCap cap iv ds).head h).1 = 0
  | [], _, iv, _, _, hcov, hne, h0 => by simpa [subsetIntervalsAuxCap] using ⟨hcov, hne, h0⟩
  | d :: ds, A, iv, hnod, hdisj, hcov, hne, h0 => by
    rw [List.nodup_cons] at hnod
    have hd_notA : d ∉ A := fun h ↦ Finset.disjoint_left.mp hdisj h (by simp)
    have hdisj' : Disjoint (insert d A) ds.toFinset := Finset.disjoint_insert_left.mpr
      ⟨by simpa using hnod.1, Disjoint.mono_right (fun x hx ↦ by simp [hx]) hdisj⟩
    have hunion : insert d A ∪ ds.toFinset = A ∪ (d :: ds).toFinset := by
      ext x; simp [Finset.mem_insert]
    rw [subsetIntervalsAuxCap]; split_ifs
    · obtain ⟨h1, hne1, h01⟩ := mergeIntervals_spec (cov_mono (Finset.subset_insert d A) hcov)
        (shiftCap_cov (cap := cap) hd_notA hcov) hne h0
      exact hunion ▸ subsetIntervalsAuxCap_spec cap ds (insert d A)
        (mergeIntervals iv (shiftCap cap d iv)) hnod.2 hdisj' h1 hne1 h01
    · exact hunion ▸ subsetIntervalsAuxCap_spec cap ds (insert d A) iv hnod.2 hdisj'
        (cov_mono (Finset.subset_insert d A) hcov) hne h0
private theorem subsetIntervalsCap_spec {cap : ℕ} {ds : List ℕ} (hnod : ds.Nodup) :
    Cov ds.toFinset (subsetIntervalsCap cap ds) ∧
      ∃ h : subsetIntervalsCap cap ds ≠ [], ((subsetIntervalsCap cap ds).head h).1 = 0 := by
  have h0 : Cov ∅ [(0, 0)] := fun ab hab x h1 h2 ↦ by
    simp only [List.mem_singleton] at hab; rw [hab] at h1 h2
    exact (show x = 0 by omega) ▸ Nat.subsetSum_zero ∅
  simpa [subsetIntervalsCap] using subsetIntervalsAuxCap_spec cap ds ∅ [(0, 0)] hnod
    (Finset.disjoint_empty_left _) h0 (List.cons_ne_nil _ _) rfl
/-- Every element in any interval output by `subsetIntervalsCap cap ds` is a subset sum of
`ds.toFinset` when `ds.Nodup`. -/
theorem subsetIntervalsCap_sound {cap : ℕ} {ds : List ℕ} (hnod : ds.Nodup) {ab : ℕ × ℕ}
    (hab : ab ∈ subsetIntervalsCap cap ds) {x : ℕ} (h1 : ab.1 ≤ x) (h2 : x ≤ ab.2) :
    Nat.SubsetSum ds.toFinset x := (subsetIntervalsCap_spec hnod).1 ab hab x h1 h2
theorem subsetIntervalsCap_ne_nil {cap : ℕ} {ds : List ℕ} (hnod : ds.Nodup) :
    subsetIntervalsCap cap ds ≠ [] := (subsetIntervalsCap_spec hnod).2.choose
theorem subsetIntervalsCap_head_fst {cap : ℕ} {ds : List ℕ} (hnod : ds.Nodup) :
    ((subsetIntervalsCap cap ds).head (subsetIntervalsCap_ne_nil hnod)).1 = 0 :=
  (subsetIntervalsCap_spec hnod).2.choose_spec
private theorem inIntervals_of_not_in_gaps :
    ∀ (iv : List (ℕ × ℕ)) (hne : iv ≠ []) (x : ℕ),
      (iv.head hne).1 ≤ x → x ≤ (iv.getLast hne).2 →
      (∀ g ∈ gapsOf iv, ¬ (g.1 ≤ x ∧ x ≤ g.2)) → ∃ ab ∈ iv, ab.1 ≤ x ∧ x ≤ ab.2
  | [], hne, _, _, _, _ => absurd rfl hne
  | [ab], _, x, hhead, hlast, _ => ⟨ab, List.mem_singleton.mpr rfl, hhead, hlast⟩
  | (a₁, b₁) :: (a₂, b₂) :: rest, _, x, hhead, hlast, hnogap => by
    by_cases hx1 : x ≤ b₁; · exact ⟨(a₁, b₁), List.mem_cons_self, hhead, hx1⟩
    have hhead2 : a₂ ≤ x := by
      by_cases hgap : b₁ + 1 < a₂
      · have := hnogap (b₁ + 1, a₂ - 1) (by rw [gapsOf]; simp [hgap]); omega
      · omega
    obtain ⟨ab, hab, hx⟩ := inIntervals_of_not_in_gaps ((a₂, b₂) :: rest) (List.cons_ne_nil _ _)
      x hhead2 (by rwa [← List.getLast_cons (List.cons_ne_nil (a₂, b₂) rest)])
      fun g hg ↦ hnogap g (by rw [gapsOf]; split_ifs <;> simp [hg])
    exact ⟨ab, .tail _ hab, hx⟩
/-- If `x ≤ cap` avoids every gap in `gapsUpTo cap iv`, then `x` lies in some interval of `iv`. -/
theorem exists_mem_of_not_in_gapsUpTo {cap : ℕ} {iv : List (ℕ × ℕ)} (hne : iv ≠ [])
    {x : ℕ} (h0 : (iv.head hne).1 ≤ x) (hx : x ≤ cap)
    (hnogap : ∀ g ∈ gapsUpTo cap iv, ¬ (g.1 ≤ x ∧ x ≤ g.2)) : ∃ ab ∈ iv, ab.1 ≤ x ∧ x ≤ ab.2 :=
  if hx_last : x ≤ (iv.getLast hne).2 then
    inIntervals_of_not_in_gaps iv hne x h0 hx_last fun g hg ↦ hnogap g (by simp [gapsUpTo, hg])
  else absurd ⟨by omega, hx⟩ (hnogap ((iv.getLast hne).2 + 1, cap) (by
    simp [gapsUpTo, List.getLast?_eq_some_getLast hne, show (iv.getLast hne).2 < cap by omega]))
theorem inIntervals_iff {iv : List (ℕ × ℕ)} {x : ℕ} :
    inIntervals iv x = true ↔ ∃ ab ∈ iv, ab.1 ≤ x ∧ x ≤ ab.2 := by simp [inIntervals]
private theorem bitsToNat_natToBits : ∀ (k n : ℕ), n < 2 ^ k → bitsToNat (natToBits k n) = n
  | 0, n, hn => by rw [_root_.pow_zero] at hn; simp [natToBits, bitsToNat, show n = 0 by omega]
  | k + 1, n, hn => by
    rw [natToBits]; by_cases h0 : n = 0; · subst h0; simp [bitsToNat]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by simpa using h) h0), bitsToNat,
      bitsToNat_natToBits k (n / 2) (by rw [_root_.pow_succ'] at hn; omega)]
    split_ifs with hbit <;> simp at hbit <;> omega
theorem forceNat_eq (n : ℕ) : forceNat n = n := by
  rw [forceNat]; split_ifs with h
  exacts [bitsToNat_natToBits 64 n (by norm_num at h ⊢; exact h), rfl]
private theorem allRangeTree_visit {body : ℕ → Bool} :
    ∀ (fuel q len x : ℕ), len ≤ 2 ^ fuel → allRangeTree body fuel q len = true →
      q ≤ x → x < q + len → body x = true
  | _, _, 0, _, _, _, _, _ => by omega
  | _, q, 1, x, _, h, hx1, _ => by rw [show x = q by omega]; simpa [allRangeTree] using h
  | 0, _, _ + 2, _, hle, _, _, _ => by norm_num at hle
  | fuel + 1, q, len + 2, x, hle, h, hx1, hx2 => by
    dsimp [allRangeTree] at h; rw [Bool.and_eq_true] at h
    by_cases hx : x < q + (len + 2) / 2
    · exact allRangeTree_visit fuel q _ x (by rw [_root_.pow_succ'] at hle; omega) h.1 hx1 hx
    · exact allRangeTree_visit fuel (q + (len + 2) / 2) _ x
        (by rw [_root_.pow_succ'] at hle; omega) h.2 (by omega) (by omega)
theorem allRange_visit {body : ℕ → Bool} {q len x : ℕ} (h : allRange body q len = true)
    (hx1 : q ≤ x) (hx2 : x < q + len) : body x = true := by
  rw [allRange] at h; split_ifs at h with hle
  exact allRangeTree_visit 30 q len x (by norm_num at hle ⊢; exact hle) h hx1 hx2
theorem checkExps_eq_true_iff {body : ℕ → Bool} :
    ∀ k : ℕ, checkExps body k = true ↔ ∀ e : ℕ, 1 ≤ e → e ≤ k → body e = true
  | 0 => by simp [checkExps]; omega
  | k + 1 => by
    rw [checkExps, Bool.and_eq_true, checkExps_eq_true_iff k]
    exact ⟨fun ⟨hk1, hr⟩ e he1 he2 ↦
        (eq_or_lt_of_le he2).elim (· ▸ hk1) (fun _ ↦ hr e he1 (by omega)),
      fun h ↦ ⟨h (k + 1) (by omega) le_rfl, fun e h1 _ ↦ h e h1 (by omega)⟩⟩
private theorem allWhileTree_visit {cond body : ℕ → Bool} :
    ∀ (fuel p len q : ℕ), len ≤ 2 ^ fuel → allWhileTree cond body fuel p len = true →
      p ≤ q → q < p + len → (∀ r : ℕ, p ≤ r → r ≤ q → cond r = true) → body q = true
  | _, _, 0, _, _, _, _, _, _ => by omega
  | _, p, 1, q, _, h, hpq, _, hcond => by
    have hqp : q = p := by omega
    rw [hqp] at hcond ⊢; simpa [allWhileTree, hcond p le_rfl le_rfl] using h
  | 0, _, _ + 2, _, hle, _, _, _, _ => by norm_num at hle
  | fuel + 1, p, len + 2, q, hle, h, hpq, hbound, hcond => by
    dsimp [allWhileTree] at h
    simp only [hcond p le_rfl hpq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true] at h
    by_cases hq : q < p + (len + 2) / 2
    · exact allWhileTree_visit fuel p _ q
        (by rw [_root_.pow_succ'] at hle; omega) h.1 hpq hq hcond
    · exact allWhileTree_visit fuel (p + (len + 2) / 2) _ q
        (by rw [_root_.pow_succ'] at hle; omega) h.2 (by omega) (by omega)
        fun r hr1 hr2 ↦ hcond r (by omega) hr2
theorem allWhile_visit {cond body : ℕ → Bool} (fuel p q : ℕ)
    (h : allWhile cond body fuel p = true) (hpq : p ≤ q) (hbound : q < p + fuel)
    (hcond : ∀ r : ℕ, p ≤ r → r ≤ q → cond r = true) : body q = true := by
  rw [allWhile] at h; split_ifs at h with hle
  exact allWhileTree_visit 30 p fuel q (by norm_num at hle ⊢; exact hle) h hpq hbound hcond
private theorem allWhileTree_of_forall {cond body : ℕ → Bool} :
    ∀ (fuel p len : ℕ), len ≤ 2 ^ fuel →
      (∀ q : ℕ, p ≤ q → q < p + len → cond q = true → body q = true) →
      allWhileTree cond body fuel p len = true
  | _, _, 0, _, _ => by simp [allWhileTree]
  | _, p, 1, _, hall => by
    simp only [allWhileTree]; cases hc : cond p; exacts [rfl, hall p le_rfl (by omega) hc]
  | 0, _, _ + 2, hle, _ => by norm_num at hle
  | fuel + 1, p, len + 2, hle, hall => by
    dsimp [allWhileTree]; cases hc : cond p; · rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
    exact ⟨allWhileTree_of_forall fuel p _ (by rw [_root_.pow_succ'] at hle; omega)
        (fun q hq1 _ ↦ hall q hq1 (by omega)),
      allWhileTree_of_forall fuel (p + (len + 2) / 2) _ (by rw [_root_.pow_succ'] at hle; omega)
        (fun q _ _ ↦ hall q (by omega) (by omega))⟩
theorem allWhile_of_forall {cond body : ℕ → Bool} {fuel p : ℕ} (hle : fuel ≤ 1073741824)
    (hall : ∀ q : ℕ, p ≤ q → q < p + fuel → cond q = true → body q = true) :
    allWhile cond body fuel p = true := by
  rw [allWhile, ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
  exact allWhileTree_of_forall 30 p fuel (by norm_num at hle ⊢; exact hle) hall
/-- Soundness of `hasSubFast skips ds rem t = true`. -/
theorem hasSubFast_sound :
    ∀ (skips : ℕ) (ds : List ℕ) (rem t : ℕ),
      ds.Nodup → hasSubFast skips ds rem t = true → Nat.SubsetSum ds.toFinset t
  | _, ds, _, 0, _, _ => Nat.subsetSum_zero ds.toFinset
  | _, [], _, _ + 1, _, h => by simp [hasSubFast] at h
  | skips, d :: ds, rem, t + 1, hnod, h => by
    rw [List.nodup_cons] at hnod
    have hsub : ds.toFinset ⊆ (d :: ds).toFinset := by
      rw [List.toFinset_cons]; exact Finset.subset_insert _ _
    dsimp [hasSubFast] at h; split_ifs at h with hrem hd htake
    · obtain ⟨S, hS, hsum⟩ := Nat.subsetSum_iff.mp
        (hasSubFast_sound skips ds (rem - d) (t + 1 - d) hnod.2 htake)
      exact Nat.subsetSum_iff.mpr ⟨insert d S, Finset.insert_subset_iff.mpr ⟨by simp,
        hS.trans hsub⟩,
        by rw [Finset.sum_insert (fun hm ↦ hnod.1 (List.mem_toFinset.mp (hS hm))), hsum]; omega⟩
    · cases skips with
      | zero => simp at h
      | succ s' =>
        exact Nat.subsetSum_mono hsub (hasSubFast_sound s' ds (rem - d) (t + 1) hnod.2 h)
    · exact Nat.subsetSum_mono hsub (hasSubFast_sound skips ds (rem - d) (t + 1) hnod.2 h)
theorem perm_toFinset {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) : l₁.toFinset = l₂.toFinset := by
  ext x; simp [h.mem_iff]
theorem facs_mem_factorization :
    ∀ L : List (ℕ × ℕ), (∀ pe ∈ L, pe.1.Prime) → (L.map Prod.fst).Nodup →
      (∀ pe ∈ L, 1 ≤ pe.2) → ∀ qa ∈ L,
        qa.1 ∈ (facsProd L).primeFactors ∧ (facsProd L).factorization qa.1 = qa.2
  | [], _, _, _, _, hqa => by simp at hqa
  | hd :: tl, hLpr, hLnod, hLexp, qa, hqa => by
    simp only [List.map_cons, List.nodup_cons] at hLnod
    have hhd_pr := hLpr hd List.mem_cons_self; have hhd_exp := hLexp hd List.mem_cons_self
    have htl_pr : ∀ pe ∈ tl, pe.1.Prime := fun pe hpe ↦ hLpr pe (.tail _ hpe)
    have htl_pos := facsProd_pos tl htl_pr
    have hcop_hd := prime_coprime_facsProd hhd_pr tl htl_pr hLnod.1
    rw [show hd :: tl = (hd.1, hd.2) :: tl from rfl, facsProd_cons]
    rcases List.mem_cons.mp hqa with rfl | hqa_tl
    · refine ⟨Nat.mem_primeFactors.mpr ⟨hhd_pr,
        (dvd_pow_self qa.1 (by omega)).trans (dvd_mul_right _ _),
        mul_ne_zero (pow_ne_zero _ hhd_pr.ne_zero) htl_pos.ne'⟩, ?_⟩
      rw [Nat.factorization_mul (pow_ne_zero _ hhd_pr.ne_zero) htl_pos.ne', Finsupp.add_apply,
        hhd_pr.factorization_pow, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp
          (support_factorization _ ▸ hhd_pr.notMem_primeFactors_of_coprime hcop_hd), add_zero]
    · obtain ⟨hmem_tl, hfac_tl⟩ := facs_mem_factorization tl htl_pr hLnod.2
        (fun pe hpe ↦ hLexp pe (.tail _ hpe)) qa hqa_tl
      refine ⟨Nat.mem_primeFactors.mpr ⟨hLpr qa hqa,
        (dvd_of_mem_primeFactors hmem_tl).trans (dvd_mul_left _ _),
        mul_ne_zero (pow_ne_zero _ hhd_pr.ne_zero) htl_pos.ne'⟩, ?_⟩
      rw [Nat.factorization_mul (pow_ne_zero _ hhd_pr.ne_zero) htl_pos.ne', Finsupp.add_apply,
        hhd_pr.factorization_pow, Finsupp.single_eq_of_ne
          (fun heq ↦ hLnod.1 (by rw [← heq]; exact List.mem_map.mpr ⟨qa, hqa_tl, rfl⟩)),
        zero_add, hfac_tl]

/-- Soundness of the single-exponent final prime-power check `checkFinalPP`. -/
theorem checkFinalPP_sound {facs : List (ℕ × ℕ)} {n s d rem pFin : ℕ}
    (hpr : ∀ pe ∈ facs, pe.1.Prime) (hnod : (facs.map Prod.fst).Nodup)
    (hexp : ∀ pe ∈ facs, 1 ≤ pe.2) (hn : facsProd facs = n) (hs : σ 1 n = s)
    (hd : 2 * n - s = d) (hm_def : n.Deficient) (hrem : 2 ≤ rem) (hp : pFin.Prime)
    (hnotmem : pFin ∉ facs.map Prod.fst) (hpa : PrimitiveAbundant (n * pFin ^ rem))
    (hfin : checkFinalPP facs n s d rem pFin = true) : ¬ (n * pFin ^ rem).Weird := by
  have hs_lt := hs ▸ deficient_iff_sigma_one_lt_two_mul.mp hm_def
  have hcop : n.Coprime pFin := hn ▸ (prime_coprime_facsProd hp facs hpr hnotmem).symm
  have hsPe := sigmaPrimePow_eq (e := rem) hp; have hsPe1 := sigmaPrimePow_eq (e := rem - 1) hp
  have hσ_tot : σ 1 (n * pFin ^ rem) = s * sigmaPrimePow pFin rem := by
    rw [(hcop.pow_right rem).sigma_one_mul, hs, hsPe]
  have hab := hpa.abundant
  have hab_lt : 2 * n * pFin ^ rem < s * sigmaPrimePow pFin rem := by
    have := abundant_iff_two_mul_lt_sigma_one.mp hab; rw [hσ_tot] at this; linarith
  have hdef_lt : s * sigmaPrimePow pFin (rem - 1) < 2 * n * pFin ^ (rem - 1) := by
    have hlt_pow : pFin ^ (rem - 1) < pFin ^ rem := Nat.pow_lt_pow_right hp.one_lt (by omega)
    have h := deficient_iff_sigma_one_lt_two_mul.mp (hpa.deficient_of_mem_properDivisors
      (Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left n (pow_dvd_pow pFin (by omega)),
        Nat.mul_lt_mul_of_pos_left hlt_pow hm_def.pos⟩))
    rw [(hcop.pow_right (rem - 1)).sigma_one_mul, hs, ← hsPe1] at h; linarith
  have hall_qa : facs.all (fun qa ↦
      let u := s / sigmaPrimePow qa.1 qa.2
      decide ((s - u) * sigmaPrimePow pFin (rem - 1) < (d + u) * pFin ^ rem)) = true := by
    rw [List.all_eq_true]; intro qa hqa
    obtain ⟨hq_mem, hq_fac⟩ := hn ▸ facs_mem_factorization facs hpr hnod hexp qa hqa
    have hq_pr := hpr qa hqa
    have hc_lt := (deficient_mul_prime_pow_iff
      (deficient_div_of_dvd hm_def (dvd_of_mem_primeFactors hq_mem) hq_pr.pos)
      (show 1 ≤ rem by omega) hp
      (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd (dvd_of_mem_primeFactors hq_mem)))).mp (by
      rw [Nat.div_mul_right_comm (dvd_of_mem_primeFactors hq_mem)]
      exact (primitiveAbundant_iff_forall_prime_dvd_deficient.mp hpa).2 qa.1 hq_pr
        ((dvd_of_mem_primeFactors hq_mem).trans (dvd_mul_right n _)))
    rw [center_div_prime_eq_int_form hq_mem, hq_fac, hs, ← sigmaPrimePow_eq hq_pr, ← hsPe1,
      show deficiency n = (d : ℤ) by rw [deficiency_def, hs]; omega] at hc_lt
    have : 0 < d := by omega
    rw [div_lt_div_iff₀ (by positivity) (hsPe1 ▸ Nat.cast_pos.mpr
      (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)))] at hc_lt
    rw [decide_eq_true_eq]
    have hnat_mul : (s - s / sigmaPrimePow qa.1 qa.2) * sigmaPrimePow pFin (rem - 1) <
        pFin ^ rem * (d + s / sigmaPrimePow qa.1 qa.2) := by exact_mod_cast hc_lt
    linarith
  rw [checkFinalPP] at hfin
  simp only [show (2 * n * pFin ^ rem < s * sigmaPrimePow pFin rem &&
      s * sigmaPrimePow pFin (rem - 1) < 2 * n * pFin ^ (rem - 1)) = true by
    simp [hab_lt, hdef_lt], hall_qa, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bool.or_eq_true] at hfin
  rw [Nat.abundant_weird_iff_not_subsetSum_abundance hab, not_not, hσ_tot]
  set N := n * pFin ^ rem; set facs' := (pFin, rem) :: facs
  have hpr' : ∀ pe ∈ facs', pe.1.Prime :=
    fun pe hpe ↦ (List.mem_cons.mp hpe).elim (· ▸ hp) (hpr pe)
  have hnod' : (facs'.map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hnotmem, hnod⟩
  set pdivs := sortNat ((divisorsOfFacs facs').filter (· < N))
  have hpdivs_nod : pdivs.Nodup :=
    (sortNat_perm _).nodup_iff.mpr ((divisorsOfFacs_nodup hpr' hnod').filter (· < N))
  have hpdivs_fin : pdivs.toFinset = N.properDivisors := by
    rw [perm_toFinset (sortNat_perm _)]; ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Nat.mem_properDivisors]
    rw [show (x ∈ divisorsOfFacs facs') ↔ x ∈ N.divisors by
      rw [← List.mem_toFinset, divisorsOfFacs_toFinset hpr' hnod', facsProd_cons, hn, mul_comm],
      Nat.mem_divisors]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by omega⟩, h2⟩⟩
  rw [← forceNat_eq (s * sigmaPrimePow pFin rem - 2 * N)]
  rcases hfin with hfast | hiv
  · exact (perm_toFinset (List.reverse_perm pdivs) ▸ hpdivs_fin.symm) ▸
      hasSubFast_sound 3 _ _ _ (List.nodup_reverse.mpr hpdivs_nod) hfast
  · rcases inIntervals_iff.mp hiv with ⟨ab, hab_mem, h1, h2⟩
    exact hpdivs_fin ▸ subsetIntervalsCap_sound hpdivs_nod hab_mem h1 h2

/-- Soundness of the terminal prime-power step in `checkTreeAux` (`e = rem ≥ 2`). -/
theorem checkTreeAux_final_sound {fuelRem : ℕ} {isSeven : Bool} {facs : List (ℕ × ℕ)}
    {n s rem oddSq : ℕ} {oddCu : Bool} {lastP p : ℕ}
    (hpr : ∀ pe ∈ facs, pe.1.Prime) (hnod : (facs.map Prod.fst).Nodup)
    (hexp : ∀ pe ∈ facs, 1 ≤ pe.2) (hn : facsProd facs = n) (hs : σ 1 n = s)
    (hm_def : n.Deficient) (hrem : 2 ≤ rem) (hp : p.Prime) (hp_gt : lastP < p) (hp_gt2 : 2 < p)
    (hp_eq : s / (2 * n - s) + 1 = p) (hnotmem : p ∉ facs.map Prod.fst)
    (hpa : PrimitiveAbundant (n * p ^ rem))
    (hok : okTarget isSeven (oddSq + 1) (oddCu || decide (3 ≤ rem)) = true)
    (htree : checkTreeAux (fuelRem + 1) isSeven n s rem oddSq oddCu lastP facs = true) :
    ¬ (n * p ^ rem).Weird := by
  dsimp [checkTreeAux] at htree
  simp only [beq_false_of_ne (show rem ≠ 0 by omega), beq_false_of_ne (show rem ≠ 1 by omega),
    Bool.false_eq_true, ↓reduceIte, hp_eq] at htree
  simp only [show (lastP < p && 2 < p && isPrimeBool p &&
      okTarget isSeven (oddSq + 1) (oddCu || decide (3 ≤ rem))) = true by
    simp [hp_gt, hp_gt2, isPrimeBool_eq_true_iff.mpr hp, hok], ↓reduceIte] at htree
  exact checkFinalPP_sound hpr hnod hexp hn hs rfl hm_def hrem hp hnotmem hpa
    (by revert htree; cases checkFinalPP facs n s (2 * n - s) rem p <;> simp)
end Papers.arxiv_1802_07178

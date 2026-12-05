module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Brázdil, Krishnendu Chatterjee,
   Antonín Kučera, Petr Novotný, Dominik Velan, Florian Zuleger, "Efficient Algorithms for
   Asymptotic Bounds on Termination Time in VASS", arXiv:1804.10985,
   https://arxiv.org/abs/1804.10985. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Papers.arxiv_1804_10985.KhachiyanMath
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.PolyTime.Int.DotProduct

/-!
# Rounded Khachiyan Ellipsoid Algorithm: Polynomial-Time Complexity (`LPFeasibility ∈ P`)

Certifies that the fixed-point rounded Khachiyan ellipsoid decider `ellipsoidDecide` from
`Papers.arxiv_1804_10985.KhachiyanMath` runs in deterministic polynomial time on multi-tape
Turing machines (`Turing.MultiTapeTM.ComputableInPolyTime`), proving unconditionally under standard
Lean axioms that `Cslib.Complexity.LPFeasibility ∈ Cslib.Complexity.P LPFeasibility.encSystem`.

## Main definitions

* `Papers.arxiv_1804_10985.encEllipsoidParams`: binary encoding of `EllipsoidParams`.
* `Papers.arxiv_1804_10985.encEllipsoidState`: binary encoding of `EllipsoidState`.

## Main results

* `Papers.arxiv_1804_10985.computableInPolyTime_ellipsoidDecide`:
  `ComputableInPolyTime ellipsoidDecide LPFeasibility.encSystem encBool`.
* `Papers.arxiv_1804_10985.lpFeasibility_mem_P`:
  `LPFeasibility ∈ Cslib.Complexity.P LPFeasibility.encSystem`.
-/

public section

namespace Papers.arxiv_1804_10985

open Cslib.Complexity Cslib.Complexity.LPFeasibility Turing.MultiTapeTM
open ComputableInPolyTime Mathlib.Tactic.Matrix

/-! ### Encodings of Ellipsoid Parameters and State -/

/-- Binary encoding of `EllipsoidParams`. -/
enc_structure encEllipsoidParams : EllipsoidParams where
  sys : LPFeasibility.encSystem, dim : encUnary, prec : encNat, qPow : encNat

/-- Binary encoding of `EllipsoidState`. -/
enc_structure encEllipsoidState : EllipsoidState where
  halted : encBool, feasible : encBool, shape : (encList (encList encIntBin)),
    center : (encList encIntBin)

/-! ### Polynomial-Time Primitives for Unary Sums, Signed Division, and Parameters -/

private theorem listDotProduct_polyTime {α : Type} {input : α ↪ List Bool} {n : α → ℕ}
    {l w : α → List ℤ} (hn : ComputableInPolyTime n input encUnary)
    (hl : ComputableInPolyTime l input (encList encIntBin))
    (hw : ComputableInPolyTime w input (encList encIntBin)) :
    ComputableInPolyTime (fun a => ListMatrix.dotProduct (n a) (l a) (w a)) input encIntBin :=
  listDotProduct.comp (hn.prod (hl.prod hw))

attribute [local fun_prop] listDotProduct_polyTime

private theorem unary_list_sum :
    ComputableInPolyTime List.sum (encList encUnary) encUnary := by
  have hq := fst (encPair (encList encUnary) encUnary) encUnary
  have h := foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encUnary) (par := fun l : List ℕ => l) (list := fun l => l)
    (step := fun _ s a => s + a) id' id' (const 0)
    (unary_add.comp (hq.snd'.prod (snd _ _)))
    (growth := fun l => (encList encUnary l).length) .self
    (fun l s a ha => by
      have hmem := length_le_encList_of_mem encUnary ha
      simp only [encUnary_apply, List.length_replicate] at hmem ⊢
      omega)
  simpa only [← List.sum_eq_foldl_nat] using h

private theorem unary_list_sum' {α : Type} {input : α ↪ List Bool} {l : α → List ℕ}
    (hl : ComputableInPolyTime l input (encList encUnary)) :
    ComputableInPolyTime (fun a => (l a).sum) input encUnary :=
  unary_list_sum.comp hl

attribute [local fun_prop] unary_list_sum'

private theorem computableInPolyTime_intDivNat :
    ComputableInPolyTime (fun p : ℤ × ℕ => intDivNat p.1 p.2)
      (encPair encIntBin encNat) encIntBin := by
  have h := intBin_signMagnitude'
    (intBin_isNeg.comp (fst encIntBin encNat))
    (binary_div' (intBin_natAbs.comp (fst encIntBin encNat)) (snd encIntBin encNat))
  refine h.of_enc_eq fun ⟨z, d⟩ => congrArg encIntBin ?_
  simp only [intDivNat_eq, Function.comp_apply, decide_eq_true_eq]

private theorem intDivNat_polyTime {α : Type} {input : α ↪ List Bool} {z : α → ℤ} {d : α → ℕ}
    (hz : ComputableInPolyTime z input encIntBin)
    (hd : ComputableInPolyTime d input encNat) :
    ComputableInPolyTime (fun a => intDivNat (z a) (d a)) input encIntBin :=
  (hz.prod hd).trans computableInPolyTime_intDivNat

attribute [local fun_prop] intDivNat_polyTime

private theorem computableInPolyTime_lpDim :
    ComputableInPolyTime lpDim LPFeasibility.encSystem encUnary := by
  have hstep : ComputableInPolyTime (fun p : ℕ × LinearInequality => max p.1 p.2.coeffs.length)
      (encPair encUnary encLinearInequality) encUnary := by fun_prop
  have hfold := (foldl_spec (encIn := LPFeasibility.encSystem) (encA := encLinearInequality)
    (encB := encUnary) (encL := LPFeasibility.encSystem)
    (list := id) (init := fun _ => 0) (step := fun acc c => max acc c.coeffs.length)
    id' (const 0) hstep
    (fun C _ acc => acc ≤ (LPFeasibility.encSystem C).length)
    (fun _ => Nat.zero_le _)
    (fun C consumed acc c hpref hacc => by
      have hcMem : c ∈ C := hpref.subset (by simp)
      have hlen : c.coeffs.length ≤ (LPFeasibility.encSystem C).length :=
        (length_le_length_encList encIntBin c.coeffs).trans
          ((encLinearInequality_coeffs_length_le c).trans
            (length_le_encList_of_mem encLinearInequality hcMem))
      exact max_le hacc hlen)
    (size := fun C => (LPFeasibility.encSystem C).length) PolyBounded.self
    (fun _ _ _ _ hacc => by simpa only [encUnary_apply, List.length_replicate] using hacc)).1
  exact hfold.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_lpBitSize :
    ComputableInPolyTime lpBitSize LPFeasibility.encSystem encUnary := by
  have hrow : ComputableInPolyTime
      (fun c : LinearInequality =>
        c.bound.natAbs.size + (c.coeffs.map fun z => z.natAbs.size + 1).sum + 1)
      encLinearInequality encUnary := by
    have h1 : ComputableInPolyTime (fun c : LinearInequality => c.bound.natAbs.size)
        encLinearInequality encUnary := by fun_prop
    have h2 : ComputableInPolyTime
        (fun c : LinearInequality => (c.coeffs.map fun z => z.natAbs.size + 1).sum)
        encLinearInequality encUnary := by
      refine unary_list_sum' ?_
      refine mapWithInput (f := fun (_ : LinearInequality) (z : ℤ) => z.natAbs.size + 1)
        (encLinearInequality_coeffs_polyTime id') ?_
      exact unary_add' (binary_size.comp (intBin_natAbs.comp (snd encLinearInequality encIntBin)))
        (const 1)
    exact unary_add' (unary_add' h1 h2) (const 1)
  have hmap : ComputableInPolyTime
      (fun C : List LinearInequality =>
        C.map fun c =>
          c.bound.natAbs.size + (c.coeffs.map fun z => z.natAbs.size + 1).sum + 1)
      LPFeasibility.encSystem (encList encUnary) :=
    mapWithInput id' (hrow.comp (snd _ _))
  exact unary_add' (unary_list_sum' hmap) (const 1)

attribute [local fun_prop] computableInPolyTime_lpDim computableInPolyTime_lpBitSize

private theorem computableInPolyTime_lpE :
    ComputableInPolyTime (fun C => lpE (lpBitSize C)) LPFeasibility.encSystem encUnary := by
  simp only [lpE_eq]; fun_prop

private theorem computableInPolyTime_lpQExp :
    ComputableInPolyTime (fun C => lpQExp (lpBitSize C)) LPFeasibility.encSystem encUnary := by
  simp only [lpQExp_eq, lpE_eq]; fun_prop

private theorem computableInPolyTime_lpRExp :
    ComputableInPolyTime (fun C => lpRExp (lpBitSize C)) LPFeasibility.encSystem encUnary := by
  simp only [lpRExp_eq, lpE_eq]; fun_prop

private theorem computableInPolyTime_lpSmallRExp :
    ComputableInPolyTime (fun C => lpSmallRExp (lpBitSize C)) LPFeasibility.encSystem encUnary := by
  simp only [lpSmallRExp_eq, lpQExp_eq, lpE_eq]; fun_prop

private theorem computableInPolyTime_lpSteps :
    ComputableInPolyTime (fun C => lpSteps (lpDim C) (lpBitSize C))
      LPFeasibility.encSystem encUnary := by
  simp only [lpSteps_eq, lpRExp_eq, lpSmallRExp_eq, lpQExp_eq, lpE_eq]; fun_prop

private theorem computableInPolyTime_lpPrec :
    ComputableInPolyTime (fun C => lpPrec (lpDim C) (lpBitSize C))
      LPFeasibility.encSystem encUnary := by
  simp only [lpPrec_eq, lpSteps_eq, lpRExp_eq, lpSmallRExp_eq, lpQExp_eq, lpE_eq]; fun_prop

/-! ### Polynomial-Time Initialization and Single Ellipsoid Step -/

private theorem computableInPolyTime_ellipsoidInit :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => ellipsoidInit p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encNat encNat)) encEllipsoidState := by
  have hshape : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ =>
        (List.range p.1).map fun i =>
          (List.range p.1).map fun j => if i = j then ((p.2.1 * p.2.2 : ℕ) : ℤ) else 0)
      (encPair encUnary (encPair encNat encNat)) (encList (encList encIntBin)) := by
    refine mapWithInput (by fun_prop) ?_
    refine mapWithInput (by fun_prop) ?_
    have hcond : ComputableInPolyTime
        (fun q : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => q.1.2 == q.2)
        (encPair (encPair (encPair encUnary (encPair encNat encNat)) encUnary) encUnary) encBool :=
      unary_beq (by fun_prop) (by fun_prop)
    have hval : ComputableInPolyTime
        (fun q : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => ((q.1.1.2.1 * q.1.1.2.2 : ℕ) : ℤ))
        (encPair (encPair (encPair encUnary (encPair encNat encNat)) encUnary) encUnary)
        encIntBin := by
      exact intBin_natCast.comp (binary_mul' (by fun_prop) (by fun_prop))
    refine (hcond.ite' hval (const 0)).of_enc_eq fun q => congrArg encIntBin ?_
    simp only [beq_iff_eq]
  have hcenter : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ => List.replicate p.1 (0 : ℤ))
      (encPair encUnary (encPair encNat encNat)) (encList encIntBin) := by fun_prop
  exact encEllipsoidState_mk_polyTime (const false) (const false) hshape hcenter

private theorem computableInPolyTime_ellipsoidStep :
    ComputableInPolyTime (fun p : EllipsoidParams × EllipsoidState => ellipsoidStep p.1 p.2)
      (encPair encEllipsoidParams encEllipsoidState) encEllipsoidState := by
  let encPS := encPair encEllipsoidParams encEllipsoidState
  let encPSR := encPair encPS encLinearInequality
  -- Separator query `findViol p`.
  let findViol : EllipsoidParams × EllipsoidState → Option LinearInequality := fun p =>
    p.1.sys.find? fun c =>
      decide ((p.1.qPow : ℤ) * (p.1.prec : ℤ) * c.bound + (p.1.prec : ℤ) <
        (p.1.qPow : ℤ) * ListMatrix.dotProduct p.1.dim c.coeffs p.2.center)
  have hFind : ComputableInPolyTime findViol encPS (encOption encLinearInequality) := by
    refine findWithInput (by fun_prop) ?_
    have hQ : ComputableInPolyTime (fun q : (EllipsoidParams × EllipsoidState) × LinearInequality =>
        (q.1.1.qPow : ℤ)) encPSR encIntBin := intBin_natCast.comp (by fun_prop)
    have hP : ComputableInPolyTime (fun q : (EllipsoidParams × EllipsoidState) × LinearInequality =>
        (q.1.1.prec : ℤ)) encPSR encIntBin := intBin_natCast.comp (by fun_prop)
    have hB : ComputableInPolyTime (fun q : (EllipsoidParams × EllipsoidState) × LinearInequality =>
        q.2.bound) encPSR encIntBin := by fun_prop
    have hDot : ComputableInPolyTime
        (fun q : (EllipsoidParams × EllipsoidState) × LinearInequality =>
          ListMatrix.dotProduct q.1.1.dim q.2.coeffs q.1.2.center) encPSR encIntBin := by fun_prop
    exact intBin_lt' (intBin_add' (intBin_mul' (intBin_mul' hQ hP) hB) hP) (intBin_mul' hQ hDot)
  -- `none` branch: `{ s with halted := true, feasible := true }`.
  have hNone : ComputableInPolyTime
      (fun p : EllipsoidParams × EllipsoidState => { p.2 with halted := true, feasible := true })
      encPS encEllipsoidState := by
    exact encEllipsoidState_mk_polyTime (const true) (const true) (by fun_prop) (by fun_prop)
  -- `some row` branch: compute `u`, `sInt`, `rNat`, `newCenter`, `newShape`.
  let uFn : (EllipsoidParams × EllipsoidState) × LinearInequality → List ℤ := fun q =>
    (List.range q.1.1.dim).map fun i =>
      ListMatrix.dotProduct q.1.1.dim (q.1.2.shape.getD i []) q.2.coeffs
  have hU : ComputableInPolyTime uFn encPSR (encList encIntBin) := by
    refine mapWithInput (by fun_prop) ?_
    refine listDotProduct_polyTime (by fun_prop) ?_ (by fun_prop)
    exact listGetDWithInput (by fun_prop) (by fun_prop) []
  let sIntFn : (EllipsoidParams × EllipsoidState) × LinearInequality → ℤ := fun q =>
    ListMatrix.dotProduct q.1.1.dim q.2.coeffs (uFn q)
  have hSInt : ComputableInPolyTime sIntFn encPSR encIntBin :=
    listDotProduct_polyTime (by fun_prop) (by fun_prop) hU
  let rNatFn : (EllipsoidParams × EllipsoidState) × LinearInequality → ℕ := fun q =>
    Nat.sqrt (q.1.1.prec * (sIntFn q).toNat)
  have hRNat : ComputableInPolyTime rNatFn encPSR encNat :=
    binary_sqrt' (binary_mul' (by fun_prop) (intBin_toNat.comp hSInt))
  let cDenFn : (EllipsoidParams × EllipsoidState) × LinearInequality → ℕ := fun q =>
    (q.1.1.dim + 1) * rNatFn q
  have hCDen : ComputableInPolyTime cDenFn encPSR encNat :=
    binary_mul' (unary_to_binary.comp (unary_add' (by fun_prop) (const 1))) hRNat
  let newCenterFn : (EllipsoidParams × EllipsoidState) × LinearInequality → List ℤ := fun q =>
    (List.range q.1.1.dim).map fun i =>
      q.1.2.center.getD i 0 - intDivNat ((q.1.1.prec : ℤ) * (uFn q).getD i 0) (cDenFn q)
  have hNewCenter : ComputableInPolyTime newCenterFn encPSR (encList encIntBin) := by
    refine mapWithInput (by fun_prop) ?_
    have hci : ComputableInPolyTime
        (fun w : ((EllipsoidParams × EllipsoidState) × LinearInequality) × ℕ =>
          w.1.1.2.center.getD w.2 0) (encPair encPSR encUnary) encIntBin :=
      listGetDWithInput (by fun_prop) (by fun_prop) 0
    have hP : ComputableInPolyTime
        (fun w : ((EllipsoidParams × EllipsoidState) × LinearInequality) × ℕ =>
          (w.1.1.1.prec : ℤ)) (encPair encPSR encUnary) encIntBin :=
      intBin_natCast.comp (by fun_prop)
    have hui : ComputableInPolyTime
        (fun w : ((EllipsoidParams × EllipsoidState) × LinearInequality) × ℕ =>
          (uFn w.1).getD w.2 0) (encPair encPSR encUnary) encIntBin :=
      listGetDWithInput (hU.comp (fst encPSR encUnary)) (by fun_prop) 0
    have hcd : ComputableInPolyTime
        (fun w : ((EllipsoidParams × EllipsoidState) × LinearInequality) × ℕ => cDenFn w.1)
        (encPair encPSR encUnary) encNat :=
      hCDen.comp (fst encPSR encUnary)
    exact intBin_sub' hci (intDivNat_polyTime (intBin_mul' hP hui) hcd)
  let newShapeDim1 : (EllipsoidParams × EllipsoidState) × LinearInequality → List (List ℤ) :=
    fun q => [[intDivNat (9 * (q.1.2.shape.getD 0 []).getD 0 0) 32]]
  have hShape1 : ComputableInPolyTime newShapeDim1 encPSR (encList (encList encIntBin)) := by
    have h00 : ComputableInPolyTime
        (fun q : (EllipsoidParams × EllipsoidState) × LinearInequality =>
          (q.1.2.shape.getD 0 []).getD 0 0) encPSR encIntBin :=
      listGetDWithInput (listGetDWithInput (by fun_prop) (const 0) []) (const 0) 0
    have hent : ComputableInPolyTime
        (fun q : (EllipsoidParams × EllipsoidState) × LinearInequality =>
          intDivNat (9 * (q.1.2.shape.getD 0 []).getD 0 0) 32) encPSR encIntBin :=
      intDivNat_polyTime (intBin_mul' (const 9) h00) (const 32)
    have hrow1 : ComputableInPolyTime
        (fun q : (EllipsoidParams × EllipsoidState) × LinearInequality =>
          [intDivNat (9 * (q.1.2.shape.getD 0 []).getD 0 0) 32]) encPSR (encList encIntBin) :=
      (hent.prod (const [])).trans (cons encIntBin)
    exact (hrow1.prod (const [])).trans (cons (encList encIntBin))
  let aDenFn : (EllipsoidParams × EllipsoidState) × LinearInequality → ℕ := fun q =>
    4 * q.1.1.dim * (q.1.1.dim + 1) * (q.1.1.dim + 1) *
      (q.1.1.dim * q.1.1.dim - 1) * (sIntFn q).toNat
  have hADen : ComputableInPolyTime aDenFn encPSR encNat := by
    have hpref : ComputableInPolyTime
        (fun q : (EllipsoidParams × EllipsoidState) × LinearInequality =>
          4 * q.1.1.dim * (q.1.1.dim + 1) * (q.1.1.dim + 1) * (q.1.1.dim * q.1.1.dim - 1))
        encPSR encUnary := by fun_prop
    exact binary_mul' (unary_to_binary.comp hpref) (intBin_toNat.comp hSInt)
  let newShapeGe2 : (EllipsoidParams × EllipsoidState) × LinearInequality → List (List ℤ) :=
    fun q =>
      let nZ : ℤ := (q.1.1.dim : ℤ)
      let dilNum : ℤ := 4 * nZ * (nZ + 1) + 1
      (List.range q.1.1.dim).map fun i =>
        (List.range q.1.1.dim).map fun j =>
          intDivNat
            (dilNum * nZ * nZ *
              ((nZ + 1) * sIntFn q * (q.1.2.shape.getD i []).getD j 0 -
                2 * (uFn q).getD i 0 * (uFn q).getD j 0))
            (aDenFn q)
  have hShapeGe2 : ComputableInPolyTime newShapeGe2 encPSR (encList (encList encIntBin)) := by
    refine mapWithInput (by fun_prop) ?_
    refine mapWithInput (by fun_prop) ?_
    let encW := encPair (encPair encPSR encUnary) encUnary
    have hQ : ComputableInPolyTime
        (fun w : (((EllipsoidParams × EllipsoidState) × LinearInequality) × ℕ) × ℕ => w.1.1)
        encW encPSR := (fst encPSR encUnary).comp (fst _ _)
    have hNZ : ComputableInPolyTime
        (fun w : (((EllipsoidParams × EllipsoidState) × LinearInequality) × ℕ) × ℕ =>
          (w.1.1.1.1.dim : ℤ)) encW encIntBin := intBin_natCast_unary.comp (by fun_prop)
    have hDil : ComputableInPolyTime
        (fun w : (((EllipsoidParams × EllipsoidState) × LinearInequality) × ℕ) × ℕ =>
          4 * (w.1.1.1.1.dim : ℤ) * ((w.1.1.1.1.dim : ℤ) + 1) + 1) encW encIntBin :=
      intBin_add' (intBin_mul' (intBin_mul' (const 4) hNZ) (intBin_add' hNZ (const 1))) (const 1)
    have hSI : ComputableInPolyTime
        (fun w : (((EllipsoidParams × EllipsoidState) × LinearInequality) × ℕ) × ℕ => sIntFn w.1.1)
        encW encIntBin := hSInt.comp hQ
    have hAij : ComputableInPolyTime
        (fun w : (((EllipsoidParams × EllipsoidState) × LinearInequality) × ℕ) × ℕ =>
          (w.1.1.1.2.shape.getD w.1.2 []).getD w.2 0) encW encIntBin :=
      listGetDWithInput (listGetDWithInput (by fun_prop) (by fun_prop) []) (by fun_prop) 0
    have hUi : ComputableInPolyTime
        (fun w : (((EllipsoidParams × EllipsoidState) × LinearInequality) × ℕ) × ℕ =>
          (uFn w.1.1).getD w.1.2 0) encW encIntBin :=
      listGetDWithInput (hU.comp hQ) (by fun_prop) 0
    have hUj : ComputableInPolyTime
        (fun w : (((EllipsoidParams × EllipsoidState) × LinearInequality) × ℕ) × ℕ =>
          (uFn w.1.1).getD w.2 0) encW encIntBin :=
      listGetDWithInput (hU.comp hQ) (by fun_prop) 0
    have hNum : ComputableInPolyTime
        (fun w : (((EllipsoidParams × EllipsoidState) × LinearInequality) × ℕ) × ℕ =>
          (4 * (w.1.1.1.1.dim : ℤ) * ((w.1.1.1.1.dim : ℤ) + 1) + 1) *
            (w.1.1.1.1.dim : ℤ) * (w.1.1.1.1.dim : ℤ) *
            (((w.1.1.1.1.dim : ℤ) + 1) * sIntFn w.1.1 *
                (w.1.1.1.2.shape.getD w.1.2 []).getD w.2 0 -
              2 * (uFn w.1.1).getD w.1.2 0 * (uFn w.1.1).getD w.2 0))
        encW encIntBin :=
      intBin_mul' (intBin_mul' (intBin_mul' hDil hNZ) hNZ)
        (intBin_sub' (intBin_mul' (intBin_mul' (intBin_add' hNZ (const 1)) hSI) hAij)
          (intBin_mul' (intBin_mul' (const 2) hUi) hUj))
    exact intDivNat_polyTime hNum (hADen.comp hQ)
  have hNewShape : ComputableInPolyTime
      (fun q : (EllipsoidParams × EllipsoidState) × LinearInequality =>
        if q.1.1.dim == 1 then newShapeDim1 q else newShapeGe2 q)
      encPSR (encList (encList encIntBin)) :=
    (unary_beq (by fun_prop) (const 1)).ite' hShape1 hShapeGe2
  have hUpdateState : ComputableInPolyTime
      (fun q : (EllipsoidParams × EllipsoidState) × LinearInequality =>
        EllipsoidState.mk false false
          (if q.1.1.dim == 1 then newShapeDim1 q else newShapeGe2 q) (newCenterFn q))
      encPSR encEllipsoidState :=
    encEllipsoidState_mk_polyTime (const false) (const false) hNewShape hNewCenter
  have hFalseState : ComputableInPolyTime
      (fun q : (EllipsoidParams × EllipsoidState) × LinearInequality =>
        { q.1.2 with halted := true, feasible := false })
      encPSR encEllipsoidState :=
    encEllipsoidState_mk_polyTime (const true) (const false) (by fun_prop) (by fun_prop)
  have hSome : ComputableInPolyTime
      (fun q : (EllipsoidParams × EllipsoidState) × LinearInequality =>
        if decide (sIntFn q ≤ 0) then { q.1.2 with halted := true, feasible := false }
        else if decide (rNatFn q ≤ 0) then { q.1.2 with halted := true, feasible := false }
        else EllipsoidState.mk false false
          (if q.1.1.dim == 1 then newShapeDim1 q else newShapeGe2 q) (newCenterFn q))
      encPSR encEllipsoidState :=
    (intBin_le' hSInt (const 0)).ite' hFalseState
      ((binary_le' hRNat (const 0)).ite' hFalseState hUpdateState)
  have hBody : ComputableInPolyTime
      (fun p : EllipsoidParams × EllipsoidState =>
        if p.2.halted then p.2
        else (findViol p).elim { p.2 with halted := true, feasible := true }
          fun row =>
            if decide (sIntFn (p, row) ≤ 0) then { p.2 with halted := true, feasible := false }
            else if decide (rNatFn (p, row) ≤ 0) then { p.2 with halted := true, feasible := false }
            else EllipsoidState.mk false false
              (if p.1.dim == 1 then newShapeDim1 (p, row) else newShapeGe2 (p, row))
              (newCenterFn (p, row)))
      encPS encEllipsoidState :=
    (encEllipsoidState_halted_polyTime (snd _ _)).ite' (snd _ _)
      (optionElimWithInput hFind hNone hSome)
  refine hBody.of_enc_eq fun ⟨par, s⟩ => congrArg encEllipsoidState ?_
  rw [ellipsoidStep_eq]
  by_cases hH : s.halted = true
  · simp [hH]
  · simp only [hH, Bool.false_eq_true, ↓reduceIte]
    change (match findViol (par, s) with | none => _ | some _ => _) = _
    cases hf : findViol (par, s) with
    | none => rfl
    | some row =>
      simp only [Option.elim_some, decide_eq_true_eq, Nat.le_zero, beq_iff_eq]
      rfl

/-! ### Polynomial-Time Run, Decider, and `LPFeasibility ∈ P` -/

private theorem length_encIntBin_le_of_abs_le {z : ℤ} {E : ℕ}
    (hz : |z| ≤ ((2 ^ E : ℕ) : ℤ)) : (encIntBin z).length ≤ E + 2 := by
  rw [length_encIntBin]
  have h1 : z.natAbs ≤ 2 ^ E := by
    rw [Int.abs_eq_natAbs] at hz
    exact_mod_cast hz
  have h2 : z.natAbs.size ≤ E + 1 :=
    Nat.size_le.mpr (h1.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  omega

private theorem ellipsoidLoop_dim0_empty {C : List LinearInequality}
    (P Qpow R2 i : ℕ) :
    let st := (ellipsoidStep ⟨C, 0, P, Qpow⟩)^[i] (ellipsoidInit 0 P R2)
    st.shape = [] ∧ st.center = [] := by
  induction i with
  | zero => simp [ellipsoidInit_shape, ellipsoidInit_center]
  | succ i ih =>
    dsimp only
    rw [Function.iterate_succ_apply']
    set st := (ellipsoidStep ⟨C, 0, P, Qpow⟩)^[i] (ellipsoidInit 0 P R2)
    rcases ih with ⟨hs, hc⟩
    rw [ellipsoidStep_eq]
    by_cases hH : st.halted = true
    · simp only [hH, ↓reduceIte]; exact ⟨hs, hc⟩
    · simp only [Bool.eq_false_iff.mpr hH, Bool.false_eq_true, ↓reduceIte]
      cases C.find? _ with
      | none => exact ⟨hs, hc⟩
      | some row =>
        have hdot0 : ListMatrix.dotProduct 0 row.coeffs [] = 0 := by
          rw [ListMatrix.dotProduct_eq_sum_map_range]; simp
        simp only [List.range_zero, List.map_nil, hdot0, le_refl, ↓reduceIte]
        exact ⟨hs, hc⟩

private theorem computableInPolyTime_ellipsoidRun :
    ComputableInPolyTime ellipsoidRun LPFeasibility.encSystem encEllipsoidState := by
  let parFn : List LinearInequality → EllipsoidParams := fun C =>
    ⟨C, lpDim C, 2 ^ lpPrec (lpDim C) (lpBitSize C), 2 ^ lpQExp (lpBitSize C)⟩
  let countFn : List LinearInequality → ℕ := fun C => lpSteps (lpDim C) (lpBitSize C) + 1
  let initFn : List LinearInequality → EllipsoidState := fun C =>
    ellipsoidInit (lpDim C) (2 ^ lpPrec (lpDim C) (lpBitSize C)) (2 ^ (2 * lpRExp (lpBitSize C)))
  have hPar : ComputableInPolyTime parFn LPFeasibility.encSystem encEllipsoidParams :=
    encEllipsoidParams_mk_polyTime id' computableInPolyTime_lpDim
      (binary_two_pow.comp computableInPolyTime_lpPrec)
      (binary_two_pow.comp computableInPolyTime_lpQExp)
  have hCount : ComputableInPolyTime countFn LPFeasibility.encSystem encUnary :=
    unary_add' computableInPolyTime_lpSteps (const 1)
  have hInit : ComputableInPolyTime initFn LPFeasibility.encSystem encEllipsoidState :=
    (computableInPolyTime_lpDim.prod
      ((binary_two_pow.comp computableInPolyTime_lpPrec).prod
        (binary_two_pow.comp (unary_mul' (const 2) computableInPolyTime_lpRExp)))).trans
      computableInPolyTime_ellipsoidInit
  -- Polynomial bound on intermediate state bit-lengths.
  let expBound : List LinearInequality → ℕ := fun C =>
    lpPrec (lpDim C) (lpBitSize C) + 2 * (lpSteps (lpDim C) (lpBitSize C) + 1) +
      2 * lpRExp (lpBitSize C) + 3
  let rowBound : List LinearInequality → ℕ := fun C =>
    lpBitSize C * (2 * (expBound C + 2) + 1)
  let stateBound : List LinearInequality → ℕ := fun C =>
    2 * lpBitSize C * (2 * rowBound C + 1) + rowBound C + 30
  have hExpPoly : PolyBounded (fun C => (LPFeasibility.encSystem C).length) expBound :=
    (((computableInPolyTime_lpPrec.polyBounded.add
      ((PolyBounded.const 2).mul hCount.polyBounded)).add
      ((PolyBounded.const 2).mul computableInPolyTime_lpRExp.polyBounded)).add (.const 3))
  have hRowPoly : PolyBounded (fun C => (LPFeasibility.encSystem C).length) rowBound :=
    computableInPolyTime_lpBitSize.polyBounded.mul
      (((PolyBounded.const 2).mul (hExpPoly.add (.const 2))).add (.const 1))
  have hStatePoly : PolyBounded (fun C => (LPFeasibility.encSystem C).length) stateBound :=
    ((((PolyBounded.const 2).mul computableInPolyTime_lpBitSize.polyBounded).mul
      (((PolyBounded.const 2).mul hRowPoly).add (.const 1))).add hRowPoly).add (.const 30)
  have hIter := iterateWith hPar hCount hInit computableInPolyTime_ellipsoidStep
    (bound := stateBound) hStatePoly (fun C i hi => by
      set st := (ellipsoidStep (parFn C))^[i] (initFn C)
      have hlenPair : (encEllipsoidState st).length =
          2 * (encBool st.halted).length + 1 +
            (2 * (encBool st.feasible).length + 1 +
              (2 * (encList (encList encIntBin) st.shape).length + 1 +
                (encList encIntBin st.center).length)) := by
        simp [encEllipsoidState_apply, encEllipsoidStateFields]
        omega
      have hboolLen : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> rfl
      by_cases h0 : lpDim C = 0
      · have hemp : st.shape = [] ∧ st.center = [] := by
          have hparEq : parFn C = ⟨C, 0, 2 ^ lpPrec (lpDim C) (lpBitSize C),
              2 ^ lpQExp (lpBitSize C)⟩ := by simp [parFn, h0]
          have hinitEq : initFn C = ellipsoidInit 0 (2 ^ lpPrec (lpDim C) (lpBitSize C))
              (2 ^ (2 * lpRExp (lpBitSize C))) := by simp [initFn, h0]
          rw [show st = (ellipsoidStep (parFn C))^[i] (initFn C) from rfl, hparEq, hinitEq]
          exact ellipsoidLoop_dim0_empty _ _ _ i
        rw [hlenPair, hboolLen, hboolLen, hemp.1, hemp.2]
        simp only [encList_nil, List.length_nil]
        dsimp [stateBound]
        omega
      · have hn : 1 ≤ lpDim C := Nat.pos_of_ne_zero h0
        have hShapeEnc : (encList (encList encIntBin) st.shape).length ≤
            lpBitSize C * (2 * rowBound C + 1) ∧
            (encList encIntBin st.center).length ≤ rowBound C := by
          obtain ⟨hShapeLen, hRowLen, hCenterLen, hShapeBnd, hCenterBnd⟩ :=
            ellipsoidLoop_state_bounds C hn hi
          have hdimLe : lpDim C ≤ lpBitSize C := lpDim_le_lpBitSize C
          have hMatExp : 2 ^ lpPrec (lpDim C) (lpBitSize C) *
              4 ^ (lpSteps (lpDim C) (lpBitSize C) + 1) *
              2 ^ (2 * lpRExp (lpBitSize C)) ≤ 2 ^ expBound C := by
            have h4 : 4 ^ (lpSteps (lpDim C) (lpBitSize C) + 1) =
                2 ^ (2 * (lpSteps (lpDim C) (lpBitSize C) + 1)) := by
              rw [pow_mul]; norm_num
            rw [h4, ← pow_add, ← pow_add]
            exact Nat.pow_le_pow_right (by norm_num) (by dsimp [expBound]; omega)
          have hVecExp : 2 ^ lpPrec (lpDim C) (lpBitSize C) *
              2 ^ (lpSteps (lpDim C) (lpBitSize C) + 1) *
              (2 ^ lpRExp (lpBitSize C) + 1) ≤ 2 ^ expBound C := by
            have h1 : 2 ^ lpRExp (lpBitSize C) + 1 ≤ 2 ^ (lpRExp (lpBitSize C) + 1) := by
              have := Nat.one_le_two_pow (n := lpRExp (lpBitSize C))
              rw [pow_succ]; omega
            calc 2 ^ lpPrec (lpDim C) (lpBitSize C) *
                  2 ^ (lpSteps (lpDim C) (lpBitSize C) + 1) * (2 ^ lpRExp (lpBitSize C) + 1)
                ≤ 2 ^ lpPrec (lpDim C) (lpBitSize C) *
                  2 ^ (lpSteps (lpDim C) (lpBitSize C) + 1) * 2 ^ (lpRExp (lpBitSize C) + 1) :=
                  Nat.mul_le_mul_left _ h1
              _ = 2 ^ (lpPrec (lpDim C) (lpBitSize C) +
                    (lpSteps (lpDim C) (lpBitSize C) + 1) + (lpRExp (lpBitSize C) + 1)) := by
                  rw [← pow_add, ← pow_add]
              _ ≤ 2 ^ expBound C :=
                  Nat.pow_le_pow_right (by norm_num) (by dsimp [expBound]; omega)
          have hRowEnc : ∀ row ∈ st.shape, (encList encIntBin row).length ≤ rowBound C :=
            fun row hr => by
              have h1 := length_encList_le encIntBin row (b := expBound C + 2) fun z hz =>
                length_encIntBin_le_of_abs_le
                  ((hShapeBnd row hr z hz).trans (Int.ofNat_le.mpr hMatExp))
              rw [hRowLen row hr] at h1
              exact h1.trans (Nat.mul_le_mul_right _ hdimLe)
          refine ⟨?_, ?_⟩
          · have h1 := length_encList_le (encList encIntBin) st.shape (b := rowBound C) hRowEnc
            rw [hShapeLen] at h1
            exact h1.trans (Nat.mul_le_mul_right _ hdimLe)
          · have h1 := length_encList_le encIntBin st.center (b := expBound C + 2) fun z hz =>
              length_encIntBin_le_of_abs_le ((hCenterBnd z hz).trans (Int.ofNat_le.mpr hVecExp))
            rw [hCenterLen] at h1
            exact h1.trans (Nat.mul_le_mul_right _ hdimLe)
        rw [hlenPair, hboolLen, hboolLen]
        have hS1 := hShapeEnc.1
        have hC1 := hShapeEnc.2
        have hMul2 : 2 * (lpBitSize C * (2 * rowBound C + 1)) =
            2 * lpBitSize C * (2 * rowBound C + 1) := by ring
        dsimp only [stateBound]
        omega)
  exact hIter.of_enc_eq fun C => congrArg encEllipsoidState rfl

/-- The rounded Khachiyan LP feasibility decider runs in deterministic polynomial time. -/
theorem computableInPolyTime_ellipsoidDecide :
    ComputableInPolyTime ellipsoidDecide LPFeasibility.encSystem encBool := by
  have hdim0 : ComputableInPolyTime (fun C => lpDim C == 0) LPFeasibility.encSystem encBool :=
    unary_beq computableInPolyTime_lpDim (const 0)
  have hall0 : ComputableInPolyTime
      (fun C : List LinearInequality => C.all fun c => decide (0 ≤ c.bound))
      LPFeasibility.encSystem encBool := by
    refine allWithInput id' ?_
    exact intBin_le' (const 0) (by fun_prop)
  have hrun : ComputableInPolyTime (fun C => (ellipsoidRun C).feasible)
      LPFeasibility.encSystem encBool :=
    encEllipsoidState_feasible_polyTime computableInPolyTime_ellipsoidRun
  refine (hdim0.ite' hall0 hrun).of_enc_eq fun C => congrArg encBool ?_
  simp only [ellipsoidDecide_eq, beq_iff_eq]

/-- **Rational linear-programming feasibility is in `P`** (Khachiyan's ellipsoid theorem), proved
unconditionally under standard Lean axioms. -/
theorem lpFeasibility_mem_P : LPFeasibility ∈ Cslib.Complexity.P LPFeasibility.encSystem :=
  ⟨ellipsoidDecide, computableInPolyTime_ellipsoidDecide,
    fun C => (ellipsoidDecide_eq_true_iff C).symm⟩

end Papers.arxiv_1804_10985

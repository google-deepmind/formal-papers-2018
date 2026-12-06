module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torin Greenwood, Christine E. Heitsch,
   "Deconvolving RNA Base Pairing Signals", arXiv:1801.03055 (v2),
   https://arxiv.org/abs/1801.03055, DOI: https://doi.org/10.1007/s11538-020-00804-0. Original
   paper copyright (c) 2018-2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

/-!
# Pure Fixed-Point Interval Evaluator for Sükösd SHAPE Fisher Information

Zero-dependency (`Init`-only) fixed-point interval arithmetic (`10^14` scaling), adaptive-squaring
`exp`/`log` rational evaluators, second-order Taylor/ODE mesh integrator `step2`, strict WHNF
forcing helper `iterStrict`, and explicit chunk checkpoint states `stChunk0` through `stChunk6`
spanning `[-19/1000, 200]`.
-/

public section

namespace Papers.arxiv_1801_03055

section FixedPointNumericCore

/-- Fixed-point scaling factor $S = 10^{14}$. -/
@[expose] def ivScale : Int := 100000000000000

/-- Floor integer division matching `Int.ediv` for positive divisors. -/
@[expose] def floorDiv (a b : Int) : Int := a / b

/-- Ceiling integer division for positive divisors. -/
@[expose] def ceilDiv (a b : Int) : Int := -((-a) / b)

/-- Closed fixed-point interval $[lo / S, hi / S]$ with $S = 10^{14}$. -/
structure Iv where
  /-- Lower endpoint scaled by `ivScale`. -/
  lo : Int
  /-- Upper endpoint scaled by `ivScale`. -/
  hi : Int
  deriving DecidableEq, Repr

/-- Pure `Bool` integer `≤` comparison for fast kernel evaluation. -/
@[expose] def bleInt (a b : Int) : Bool :=
  match b - a with
  | .ofNat _ => true
  | .negSucc _ => false

/-- Pure `Bool` integer `<` comparison for fast kernel evaluation. -/
@[expose] def bltInt (a b : Int) : Bool := bleInt (a + 1) b

/-- Fast integer minimum via `bleInt`. -/
@[expose] def minInt (a b : Int) : Int := if bleInt a b then a else b

/-- Fast integer maximum via `bleInt`. -/
@[expose] def maxInt (a b : Int) : Int := if bleInt a b then b else a

/-- Exact rational enclosure `[⌊q S⌋, ⌈q S⌉]` for `q = num / den` with `den > 0`. -/
@[expose] def ivFromRat (num den : Int) : Iv :=
  ⟨floorDiv (num * ivScale) den, ceilDiv (num * ivScale) den⟩

/-- Interval addition. -/
@[expose] def ivAdd (a b : Iv) : Iv := ⟨a.lo + b.lo, a.hi + b.hi⟩

/-- Interval subtraction. -/
@[expose] def ivSub (a b : Iv) : Iv := ⟨a.lo - b.hi, a.hi - b.lo⟩

/-- Interval negation. -/
@[expose] def ivNeg (a : Iv) : Iv := ⟨-a.hi, -a.lo⟩

/-- Interval hull (union) of two closed intervals. -/
@[expose] def ivUnion (a b : Iv) : Iv :=
  ⟨minInt a.lo b.lo, maxInt a.hi b.hi⟩

/-- Interval intersection returning `none` if empty. -/
@[expose] def ivInter (a b : Iv) : Option Iv :=
  let lo := maxInt a.lo b.lo
  let hi := minInt a.hi b.hi
  if bleInt lo hi then some ⟨lo, hi⟩ else none

/-- Fast interval multiplication when both operands are nonnegative. -/
@[expose] def ivMulNN (a b : Iv) : Iv :=
  ⟨floorDiv (a.lo * b.lo) ivScale, ceilDiv (a.hi * b.hi) ivScale⟩

/-- Fast interval multiplication by a nonnegative scaled singleton `c / S`. -/
@[expose] def ivMulC (c : Int) (a : Iv) : Iv :=
  ⟨floorDiv (c * a.lo) ivScale, ceilDiv (c * a.hi) ivScale⟩

/-- General interval multiplication with outward fixed-point rounding. -/
@[expose] def ivMul (a b : Iv) : Iv :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨floorDiv (minInt (minInt p1 p2) (minInt p3 p4)) ivScale,
    ceilDiv (maxInt (maxInt p1 p2) (maxInt p3 p4)) ivScale⟩

/-- Interval division by a strictly positive interval (`0 < b.lo` and `b.lo ≤ b.hi`). -/
@[expose] def ivDivPos (a b : Iv) : Option Iv :=
  if bltInt 0 b.lo && bleInt b.lo b.hi then
    let p1 := floorDiv (a.lo * ivScale) b.lo
    let p2 := floorDiv (a.lo * ivScale) b.hi
    let q1 := ceilDiv (a.hi * ivScale) b.lo
    let q2 := ceilDiv (a.hi * ivScale) b.hi
    some ⟨minInt p1 p2, maxInt q1 q2⟩
  else
    none

/-- Interval squaring with outward fixed-point rounding. -/
@[expose] def ivSq (a : Iv) : Iv :=
  if bleInt 0 a.lo then
    ⟨floorDiv (a.lo * a.lo) ivScale, ceilDiv (a.hi * a.hi) ivScale⟩
  else if bleInt a.hi 0 then
    ⟨floorDiv (a.hi * a.hi) ivScale, ceilDiv (a.lo * a.lo) ivScale⟩
  else
    ⟨0, ceilDiv (maxInt (a.lo * a.lo) (a.hi * a.hi)) ivScale⟩

/-- Interval absolute-value bound `max(|a.lo|, |a.hi|)`. -/
@[expose] def ivMaxAbs (a : Iv) : Int :=
  maxInt (Int.ofNat a.lo.natAbs) (Int.ofNat a.hi.natAbs)

/-- Fast Horner loop for $\sum_{m=0}^8 y^m / m!$ when `0 ≤ yLo ≤ yHi`. -/
@[expose] def expHornerPos (yLo yHi : Int) : Nat → Int → Int → Iv
  | 0, lo, hi => ⟨lo, hi⟩
  | k + 1, lo, hi =>
      let d := Int.ofNat (k + 1) * ivScale
      expHornerPos yLo yHi k (ivScale + floorDiv (yLo * lo) d) (ivScale + ceilDiv (yHi * hi) d)

/-- Fast Horner loop for $\sum_{m=0}^8 y^m / m!$ when `yLo ≤ yHi ≤ 0` and `0 ≤ lo ≤ hi`. -/
@[expose] def expHornerNeg (yLo yHi : Int) : Nat → Int → Int → Iv
  | 0, lo, hi => ⟨lo, hi⟩
  | k + 1, lo, hi =>
      let d := Int.ofNat (k + 1) * ivScale
      expHornerNeg yLo yHi k (ivScale + floorDiv (yLo * hi) d) (ivScale + ceilDiv (yHi * lo) d)

/-- Repeated squaring loop (`lo ≥ 0`). -/
@[expose] def sqIter : Nat → Int → Int → Iv
  | 0, lo, hi => ⟨lo, hi⟩
  | k + 1, lo, hi => sqIter k (floorDiv (lo * lo) ivScale) (ceilDiv (hi * hi) ivScale)

/-- Parameterized exponential evaluator using `2^k = pow2` scaling. -/
@[expose] def ivExpPtAux (num den : Int) (k pow2 : Nat) : Iv :=
  let y := ivFromRat num (Int.ofNat pow2 * den)
  let acc :=
    if bleInt 0 num then expHornerPos y.lo y.hi 8 ivScale ivScale
    else expHornerNeg y.lo y.hi 8 ivScale ivScale
  sqIter k (maxInt 0 (acc.lo - 3)) (acc.hi + 3)

/-- Adaptive certified interval enclosure of $\exp(\mathrm{num} / \mathrm{den})$ for
$|\mathrm{num} / \mathrm{den}| \le 32$. -/
@[expose] def ivExpPt (num den : Int) : Option Iv :=
  if bltInt 0 den then
    let ax := num.natAbs
    let ad := den.natAbs
    if Nat.ble (8 * ax) ad then some (ivExpPtAux num den 0 1)
    else if Nat.ble (8 * ax) (16 * ad) then some (ivExpPtAux num den 4 16)
    else if Nat.ble (8 * ax) (256 * ad) then some (ivExpPtAux num den 8 256)
    else none
  else
    none

/-- Certified interval enclosure of `Real.exp` over a narrow interval
(`0 ≤ x.hi - x.lo ≤ S / 2`). -/
@[expose] def ivExpFast (x : Iv) : Option Iv :=
  if bleInt x.lo x.hi && bleInt (2 * (x.hi - x.lo)) ivScale then
    match ivExpPt x.lo ivScale with
    | some e0 =>
        let delta := x.hi - x.lo
        some ⟨e0.lo, ceilDiv (e0.hi * (ivScale + 2 * delta)) ivScale⟩
    | none => none
  else
    none

/-- Precomputed interval enclosure `ivFromRat 1 (2 * j + 1)` for `j = 0..9` (`S = 10^14`). -/
@[expose] def ivRecipOdd (j : Nat) : Int × Int :=
  match j with
  | 0 => (100000000000000, 100000000000000)
  | 1 => (33333333333333, 33333333333334)
  | 2 => (20000000000000, 20000000000000)
  | 3 => (14285714285714, 14285714285715)
  | 4 => (11111111111111, 11111111111112)
  | 5 => (9090909090909, 9090909090910)
  | 6 => (7692307692307, 7692307692308)
  | 7 => (6666666666666, 6666666666667)
  | 8 => (5882352941176, 5882352941177)
  | _ => (5263157894736, 5263157894737)

/-- Fast Horner loop for $\sum_{j=0}^9 t^{2j}/(2j+1)$. -/
@[expose] def logHornerLoop (t2Lo t2Hi : Int) : Nat → Int → Int → Iv
  | 0, lo, hi => ⟨lo, hi⟩
  | j + 1, lo, hi =>
      let (rLo, rHi) := ivRecipOdd j
      logHornerLoop t2Lo t2Hi j
        (rLo + floorDiv (t2Lo * lo) ivScale)
        (rHi + ceilDiv (t2Hi * hi) ivScale)

/-- Certified interval enclosure of $\log((1 + t)/(1 - t))$ for $t = \mathrm{num}/\mathrm{den}$
with $|t| \le 1 / 5$. -/
@[expose] def ivLogAux (num den : Int) : Option Iv :=
  if bltInt 0 den && Nat.ble (5 * num.natAbs) den.natAbs then
    let t := ivFromRat num den
    let t2 := ivSq t
    let acc := logHornerLoop t2.lo t2.hi 9 5263157894736 5263157894737
    let val := ivMul t acc
    some ⟨2 * val.lo - 1, 2 * val.hi + 1⟩
  else
    none

/-- Precomputed fixed-point interval enclosure of $\log 2 = \log(3/2) + \log(4/3)$. -/
@[expose] def ivLog2Val : Iv := ⟨69314718055990, 69314718056000⟩

/-- Boolean check verifying `ivLog2Val` against `ivLogAux 1 5 + ivLogAux 1 7`. -/
@[expose] def ivLog2Check : Bool :=
  match ivLogAux 1 5, ivLogAux 1 7 with
  | some l1, some l2 => decide (ivAdd l1 l2 = ivLog2Val)
  | _, _ => false

/-- Kernel verification of `ivLog2Val`. -/
theorem ivLog2Check_eq_true : ivLog2Check = true := by decide +kernel

/-- Binary scaling loop reducing a positive rational into `[2/3, 4/3]`. -/
@[expose] def normRat2Loop : Nat → Int → Int → Int → (Int × Int × Int)
  | 0, k, num, den => (k, num, den)
  | n + 1, k, num, den =>
      if bltInt (3 * num) (2 * den) then normRat2Loop n (k - 1) (2 * num) den
      else if bltInt (4 * den) (3 * num) then normRat2Loop n (k + 1) num (2 * den)
      else (k, num, den)

/-- Certified interval enclosure of $\log(\mathrm{num}/\mathrm{den})$ for positive integers. -/
@[expose] def ivLogRat (num den : Int) : Option Iv :=
  if bltInt 0 num && bltInt 0 den then
    let (k, rNum, rDen) := normRat2Loop 25 0 num den
    if bleInt (2 * rDen) (3 * rNum) && bleInt (3 * rNum) (4 * rDen) then
      match ivLogAux (rNum - rDen) (rNum + rDen) with
      | some lr =>
          let l2 := ivLog2Val
          let klog : Iv :=
            if bleInt 0 k then ⟨k * l2.lo, k * l2.hi⟩ else ⟨k * l2.hi, k * l2.lo⟩
          some (ivAdd klog lr)
      | none => none
    else
      none
  else
    none

/-- Scaled Sükösd $\lambda = 1.46797$. -/
@[expose] def cLam : Int := 146797000000000

/-- Interval enclosure of $1 / \lambda$. -/
@[expose] def ivInvLam : Iv := ⟨68121283132489, 68121283132490⟩

/-- Interval enclosure of $1 / \xi$. -/
@[expose] def ivInvXi : Iv := ⟨131133610724631, 131133610724632⟩

/-- Exact scaled Sükösd $\xi + 1 = 1.762581$. -/
@[expose] def ivXiP1 : Iv := ⟨176258100000000, 176258100000000⟩

/-- Exact scaled Sükösd $\sigma = 0.0492536$. -/
@[expose] def cSig : Int := 4925360000000

/-- Interval enclosure of $1 / \sigma$. -/
@[expose] def ivInvSig : Iv := ⟨2030308444458882, 2030308444458883⟩

/-- Interval enclosure of Sükösd left endpoint $v_0 = \mu - \sigma / \xi$. -/
@[expose] def ivV0 : Iv := ⟨-2500232409187, -2500232409186⟩

/-- Exact vertex $u_* = (3\xi + 3) / 2 = 2.6438715$ in $S = 10^{14}$ fixed point. -/
@[expose] def ivUStar : Iv := ⟨264387150000000, 264387150000000⟩

/-- Exact minimum value $(\xi+1)(2\xi+1) - u_*^2$ of $u^2 - (3\xi+3)u + (\xi+1)(2\xi+1)$. -/
@[expose] def ivQMin : Iv := ⟨-253925394539025, -253925394539025⟩

/-- Exact rational numerator/denominator of $z(v) = 1 + \xi(v - \mu)/\sigma$ at `vNum / vDen`. -/
@[expose] def zRat (vNum vDen : Int) : Int × Int :=
  (492536000000 * vDen + 762581 * (10000000 * vNum - 395857 * vDen), 492536000000 * vDen)

/-- Pointwise certified tuple `(z, u, exp(-u), fp, dfp)` at `v = vNum / vDen`. -/
@[expose] def ivFpPt (vNum vDen : Int) : Option (Iv × Iv × Iv × Iv × Iv) :=
  let (zNum, zDen) := zRat vNum vDen
  if bltInt 0 zNum && bltInt 0 zDen then
    let zIv := ivFromRat zNum zDen
    match ivLogRat zNum zDen with
    | some lz =>
        let arg := ivNeg (ivMul ivInvXi lz)
        match ivExpFast arg with
        | some uIv =>
            match ivExpFast (ivNeg uIv) with
            | some euIv =>
                match ivDivPos uIv zIv with
                | some uz =>
                    let fpIv := ivMulNN ivInvSig (ivMulNN uz euIv)
                    match ivDivPos (ivSub uIv ivXiP1) (ivMulC cSig zIv) with
                    | some dfpDiv =>
                        some (zIv, uIv, euIv, fpIv, ivMul fpIv dfpDiv)
                    | none => none
                | none => none
            | none => none
        | none => none
    | none => none
  else
    none

/-- Mesh integrator state at grid point `a = aNum / aDen`. -/
structure MeshState where
  /-- Rational numerator of current grid point. -/
  aNum : Int
  /-- Positive rational denominator of current grid point. -/
  aDen : Int
  /-- Interval enclosure of `a`. -/
  aIv : Iv
  /-- Interval enclosure of `z(a)`. -/
  zA : Iv
  /-- Interval enclosure of `u(a)`. -/
  uA : Iv
  /-- Interval enclosure of `exp(-u(a))`. -/
  euA : Iv
  /-- Interval enclosure of `pairedShapePDF a`. -/
  fpA : Iv
  /-- Interval enclosure of `gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu a`. -/
  dfpA : Iv
  /-- Interval enclosure of `sukosdM0 a`. -/
  m0 : Iv
  /-- Interval enclosure of `sukosdD a`. -/
  d : Iv
  /-- Interval enclosure of `sukosdN a`. -/
  nA : Iv
  /-- Interval enclosure of `sukosdFisherIntegrand1D a`. -/
  iA : Iv
  /-- Scaled upper bound on cumulative integral $\int_{-19/1000}^{a} I_{1\mathrm{D}}(t)\,dt$. -/
  totHi : Int
  deriving DecidableEq, Repr

/-- WHNF forcing predicate on `Int` returning `true`. -/
@[expose] def forceInt (x : Int) : Bool :=
  match x with
  | .ofNat 0 => true
  | .ofNat _ => true
  | .negSucc _ => true

/-- WHNF forcing lemma for `forceInt`. -/
theorem forceInt_eq_true (x : Int) : forceInt x = true := by
  cases x with
  | ofNat n => cases n <;> rfl
  | negSucc _ => rfl

/-- WHNF forcing predicate on `Iv` returning `true`. -/
@[expose] def forceIv (x : Iv) : Bool :=
  forceInt x.lo && forceInt x.hi

/-- WHNF forcing lemma for `forceIv`. -/
theorem forceIv_eq_true (x : Iv) : forceIv x = true := by
  simp [forceIv, forceInt_eq_true]

/-- WHNF forcing predicate on `MeshState` returning `true`. -/
@[expose] def forceMeshState (st : MeshState) : Bool :=
  forceInt st.aNum && forceInt st.aDen && forceIv st.aIv && forceIv st.zA &&
    forceIv st.uA && forceIv st.euA && forceIv st.fpA && forceIv st.dfpA &&
    forceIv st.m0 && forceIv st.d && forceIv st.nA && forceIv st.iA && forceInt st.totHi

/-- WHNF forcing lemma for `forceMeshState`. -/
theorem forceMeshState_eq_true (st : MeshState) : forceMeshState st = true := by
  simp [forceMeshState, forceInt_eq_true, forceIv_eq_true]

/-- Monadic bounded iteration helper. -/
@[expose] def iterBlock {α : Type _} (f : α → Option α) : Nat → α → Option α
  | 0, x => some x
  | n + 1, x =>
      match f x with
      | some y => iterBlock f n y
      | none => none

/-- Strict WHNF-forcing iteration eliminating lazy kernel thunk accumulation. -/
@[expose] def iterStrict {α : Type _} (force : α → Bool) (f : α → Option α) :
    Nat → α → Option α
  | 0, x => if force x then some x else none
  | n + 1, x =>
      if force x then
        match f x with
        | some y => iterStrict force f n y
        | none => none
      else none

/-- Equivalence of `iterStrict` and `iterBlock` whenever `force` is identically `true`. -/
theorem iterStrict_eq_iter {α : Type _} (force : α → Bool) (hf : ∀ x, force x = true)
    (f : α → Option α) : ∀ (n : Nat) (x : α), iterStrict force f n x = iterBlock f n x
  | 0, x => by simp [iterStrict, iterBlock, hf x]
  | n + 1, x => by
      simp only [iterStrict, iterBlock, hf x, ↓reduceIte]
      cases hfx : f x with
      | none => rfl
      | some y => exact iterStrict_eq_iter force hf f n y

/-- Precomputed per-segment integration constants for step size `h = hNum / hDen`. -/
structure StepConsts where
  /-- Step numerator. -/
  hNum : Int
  /-- Positive step denominator. -/
  hDen : Int
  /-- Interval enclosure of `h`. -/
  hIv : Iv
  /-- Interval enclosure of `[0, h/2]`. -/
  hHalf : Iv
  /-- Interval enclosure of `exp(-λ h)`. -/
  e : Iv
  /-- Enclosure of $K_0(h) = \int_0^h e^{-\lambda(h-s)}\,ds$. -/
  k0 : Iv
  /-- Enclosure of $K_1(h) = \int_0^h s e^{-\lambda(h-s)}\,ds$. -/
  k1 : Iv
  /-- Enclosure of $K_2(h) = \int_0^h s^2 e^{-\lambda(h-s)}\,ds$. -/
  k2 : Iv
  /-- Enclosure of $K_2(h) / 2$. -/
  k2h : Iv
  /-- Enclosure of $K_3(h) / 2$. -/
  k3h : Iv
  deriving DecidableEq, Repr

/-- Computes verified enclosures of `exp(-λ h)` and `K_0, K_1, K_2, K_3` on `[0, h]`. -/
@[expose] def makeStepConsts (hNum hDen : Int) : Option StepConsts :=
  if bltInt 0 hNum && bltInt 0 hDen then
    let hIv := ivFromRat hNum hDen
    let hHalf : Iv := ⟨0, ceilDiv hIv.hi 2⟩
    match ivExpPt (-146797 * hNum) (100000 * hDen) with
    | none => none
    | some e =>
        let h2 := ivSq hIv
        let h3 := ivMulNN h2 hIv
        let h4 := ivMulNN h2 h2
        let k0Rec := ivMulNN ivInvLam (ivSub ⟨ivScale, ivScale⟩ e)
        let k0Box : Iv := ⟨floorDiv (e.lo * hIv.lo) ivScale, hIv.hi⟩
        match ivInter ⟨maxInt 0 k0Rec.lo, k0Rec.hi⟩ k0Box with
        | none => none
        | some k0 =>
            let k1Rec := ivMul ivInvLam (ivSub hIv k0)
            let k1Box : Iv := ⟨floorDiv (e.lo * h2.lo) (2 * ivScale), ceilDiv h2.hi 2⟩
            match ivInter ⟨maxInt 0 k1Rec.lo, k1Rec.hi⟩ k1Box with
            | none => none
            | some k1 =>
                let k2Rec := ivMul ivInvLam (ivSub h2 ⟨2 * k1.lo, 2 * k1.hi⟩)
                let k2Box : Iv := ⟨floorDiv (e.lo * h3.lo) (3 * ivScale), ceilDiv h3.hi 3⟩
                match ivInter ⟨maxInt 0 k2Rec.lo, k2Rec.hi⟩ k2Box with
                | none => none
                | some k2 =>
                    let k3Rec := ivMul ivInvLam (ivSub h3 ⟨3 * k2.lo, 3 * k2.hi⟩)
                    let k3Box : Iv :=
                      ⟨floorDiv (e.lo * h4.lo) (4 * ivScale), ceilDiv h4.hi 4⟩
                    match ivInter ⟨maxInt 0 k3Rec.lo, k3Rec.hi⟩ k3Box with
                    | none => none
                    | some k3 =>
                        let k2h : Iv := ⟨floorDiv k2.lo 2, ceilDiv k2.hi 2⟩
                        let k3h : Iv := ⟨floorDiv k3.lo 2, ceilDiv k3.hi 2⟩
                        some ⟨hNum, hDen, hIv, hHalf, e, k0, k1, k2, k2h, k3h⟩
  else
    none

/-- Second-order Taylor/ODE step advancing from `a = st.aNum / st.aDen` to `a + h`. -/
@[expose] def step2 (sc : StepConsts) (st : MeshState) : Option MeshState :=
  let bNum := st.aNum + sc.hNum
  let bDen := st.aDen
  let bIv := ivFromRat bNum bDen
  match ivFpPt bNum bDen with
  | none => none
  | some (zB, uB, euB, fpB, dfpB) =>
      let zBox : Iv := ⟨st.zA.lo, zB.hi⟩
      let uBox : Iv := ⟨uB.lo, st.uA.hi⟩
      let szBox := ivMulC cSig zBox
      if bltInt 0 st.zA.lo && bleInt st.zA.lo zB.hi &&
          bltInt 0 uB.lo && bleInt uB.lo st.uA.hi &&
          bleInt 0 st.euA.lo && bleInt st.euA.lo euB.hi &&
          bltInt 0 szBox.lo then
        let uzBox : Iv :=
          ⟨floorDiv (uB.lo * ivScale) zB.hi, ceilDiv (st.uA.hi * ivScale) st.zA.lo⟩
        let fpBox := ivMulNN ivInvSig (ivMulNN uzBox ⟨st.euA.lo, euB.hi⟩)
        match ivDivPos (ivSub uBox ivXiP1) szBox with
        | none => none
        | some dfpDiv =>
            let dfpBox := ivMul fpBox dfpDiv
            let qBox := ivAdd (ivSq (ivSub uBox ivUStar)) ivQMin
            match ivDivPos qBox (ivSq szBox) with
            | none => none
            | some ddfpDiv =>
                let ddfpBox := ivMul fpBox ddfpDiv
                let m2 := floorDiv (ddfpBox.lo + ddfpBox.hi) 2
                let r2 := maxInt (m2 - ddfpBox.lo) (ddfpBox.hi - m2)
                let m2Iv : Iv := ⟨m2, m2⟩
                let mMain := ivAdd (ivMulNN sc.e st.m0)
                  (ivAdd (ivMulNN st.fpA sc.k0)
                    (ivAdd (ivMul st.dfpA sc.k1) (ivMul m2Iv sc.k2h)))
                let errM := ceilDiv (r2 * sc.k2h.hi) ivScale
                let mNext : Iv := ⟨mMain.lo - errM, mMain.hi + errM⟩
                let c0 := ivSub (ivSub (ivMulC (2 * cLam) bIv) ⟨2 * ivScale, 2 * ivScale⟩)
                  (ivMulC (4 * cLam) st.aIv)
                let c0Abs := ivMaxAbs c0
                let dPrev := ivMul sc.e
                  (ivAdd st.d (ivMulNN (ivMulC (2 * cLam) sc.hIv) st.m0))
                let dTerm0 := ivMul st.fpA (ivSub (ivMul c0 sc.k0) (ivMulC (4 * cLam) sc.k1))
                let dTerm1 := ivMul st.dfpA (ivSub (ivMul c0 sc.k1) (ivMulC (4 * cLam) sc.k2))
                let dTerm2 := ivMul m2Iv (ivSub (ivMul c0 sc.k2h) (ivMulC (4 * cLam) sc.k3h))
                let errD := ceilDiv (r2 * (ceilDiv (c0Abs * sc.k2h.hi) ivScale +
                  ceilDiv (4 * cLam * sc.k3h.hi) ivScale)) ivScale
                let dMain := ivAdd dTerm0 (ivAdd dTerm1 dTerm2)
                let dNext : Iv := ⟨dPrev.lo + dMain.lo - errD, dPrev.hi + dMain.hi + errD⟩
                let nB := ivAdd (ivMul ⟨2 * bIv.lo, 2 * bIv.hi⟩ fpB) dNext
                match ivDivPos (ivSq nB) mNext with
                | none => none
                | some iBDiv =>
                    let iB := ivMulC cLam iBDiv
                    let m0Coarse := ivUnion st.m0
                      (ivAdd (ivMulNN sc.e st.m0) (ivMulNN sc.k0 fpBox))
                    let m0pCoarse := ivSub fpBox (ivMulC cLam m0Coarse)
                    let m0Hull := ivUnion
                      (ivAdd st.m0 (ivMul sc.hHalf m0pCoarse))
                      (ivSub mNext (ivMul sc.hHalf m0pCoarse))
                    match ivInter m0Coarse m0Hull with
                    | none => none
                    | some m0Ab =>
                        let m0pBox := ivSub fpBox (ivMulC cLam m0Ab)
                        let tBox : Iv := ⟨st.aIv.lo, bIv.hi⟩
                        let vfpBox := ivMul ⟨2 * tBox.lo, 2 * tBox.hi⟩ dfpBox
                        let gBox := ivAdd vfpBox (ivMulC (2 * cLam) m0Ab)
                        let nCoarse := ivUnion st.nA
                          (ivAdd (ivMul sc.e st.nA) (ivMul sc.k0 gBox))
                        let npCoarse := ivSub gBox (ivMulC cLam nCoarse)
                        let nHull := ivUnion
                          (ivAdd st.nA (ivMul sc.hHalf npCoarse))
                          (ivSub nB (ivMul sc.hHalf npCoarse))
                        match ivInter nCoarse nHull with
                        | none => none
                        | some nAb =>
                            let npBox := ivSub gBox (ivMulC cLam nAb)
                            match ivDivPos nAb m0Ab, ivDivPos (ivSq nAb) m0Ab with
                            | some rBox, some sqDiv =>
                                let ipBox := ivMulC cLam (ivMul rBox
                                  (ivSub ⟨2 * npBox.lo, 2 * npBox.hi⟩ (ivMul rBox m0pBox)))
                                let trapHi := ceilDiv (sc.hIv.hi * (st.iA.hi + iB.hi))
                                  (2 * ivScale) +
                                  ceilDiv ((ivSq sc.hIv).hi * (ipBox.hi - ipBox.lo)) (8 * ivScale)
                                let box0Hi := ceilDiv (sc.hIv.hi * (ivMulC cLam sqDiv).hi) ivScale
                                some ⟨bNum, bDen, bIv, zB, uB, euB, fpB, dfpB,
                                  mNext, dNext, nB, iB, st.totHi + minInt trapHi box0Hi⟩
                            | _, _ => none
      else
        none

/-- Runs `n` steps of size `hNum / hDen` with strict WHNF forcing, aligning denominators. -/
@[expose] def runSeg (hNum hDen : Int) (n : Nat) (st : MeshState) : Option MeshState :=
  match makeStepConsts hNum hDen with
  | none => none
  | some sc =>
      if bltInt 0 st.aDen then
        if st.aDen == hDen then
          iterStrict forceMeshState (step2 sc) n st
        else if (st.aNum * hDen) % st.aDen == 0 then
          let st0 := { st with aNum := (st.aNum * hDen) / st.aDen, aDen := hDen }
          iterStrict forceMeshState (step2 sc) n st0
        else none
      else none

/-- Initial certified mesh state at `v = -19 / 1000`. -/
@[expose] def initAtM19 : Option MeshState :=
  match ivFpPt (-20) 1000, ivExpPt (-146797) 100000000, ivFpPt (-19) 1000 with
  | some (_, _, _, fpM20, _), some eInit, some (zA, uA, euA, fpA, dfpA) =>
      let m0Lo := (ivMulNN (ivFromRat 1 1000) (ivMulNN eInit fpM20)).lo
      let aIv := ivFromRat (-19) 1000
      let m0Hi := (ivMulNN (ivSub aIv ivV0) fpA).hi
      let m0Box : Iv := ⟨m0Lo, m0Hi⟩
      let dCoeff : Iv := ⟨(ivFromRat (-201) 100).lo, (ivFromRat (-190) 100).hi⟩
      let dBox := ivMul dCoeff m0Box
      let nA := ivAdd (ivMul ⟨2 * aIv.lo, 2 * aIv.hi⟩ fpA) dBox
      match ivDivPos (ivSq nA) m0Box with
      | some iADiv =>
          let iA := ivMulC cLam iADiv
          some ⟨-19, 1000, aIv, zA, uA, euA, fpA, dfpA, m0Box, dBox, nA, iA, 0⟩
      | none => none
  | _, _, _ => none

/-- Exact initial state at `-19/1000`. -/
@[expose] def stChunk0 : MeshState :=
  ⟨-19, 1000, ⟨-1900000000000, -1900000000000⟩, ⟨9293246195811, 9293246195812⟩,
   ⟨2254650806248849, 2254650806301620⟩, ⟨16150, 16152⟩,
   ⟨79551119, 79561007⟩, ⟨361217249206, 361262147595⟩,
   ⟨269, 477551⟩, ⟨-959878, -511⟩,
   ⟨-3983197, -3023453⟩, ⟨0, 545713754647⟩, 0⟩

/-- Checkpoint state after Chunk 1 at `t = 100/500 = 0.2`. -/
@[expose] def stChunk1 : MeshState :=
  ⟨100, 500, ⟨20000000000000, 20000000000000⟩, ⟨348365393206384, 348365393206385⟩,
   ⟨19463006423007, 19463006423054⟩, ⟨82313911033822, 82313911034019⟩,
   ⟨93370606226529, 93370606227017⟩, ⟨-853236965912745, -853236965907928⟩,
   ⟨67133645648055, 67134315718962⟩, ⟨-119687543213093, -119685785429367⟩,
   ⟨-82339300722482, -82337542938560⟩, ⟨148241028507711, 148248837704604⟩, 15702188870594⟩

/-- Checkpoint state after Chunk 2 at `t = 144/80 = 1.8`. -/
@[expose] def stChunk2 : MeshState :=
  ⟨144, 80, ⟨180000000000000, 180000000000000⟩, ⟨2825604823420623, 2825604823420624⟩,
   ⟨1250561905307, 1250561905340⟩, ⟨98757225125704, 98757225125777⟩,
   ⟨887410721327, 887410721389⟩, ⟨-1115917336133, -1115917336054⟩,
   ⟨9132323167210, 9132514192749⟩, ⟨16357809644585, 16359202012043⟩,
   ⟨19552488241362, 19553880609044⟩, ⟨61451274021421, 61461312034729⟩, 82009628817118⟩

/-- Checkpoint state after Chunk 3 at `t = 200/50 = 4.0`. -/
@[expose] def stChunk3 : MeshState :=
  ⟨200, 50, ⟨400000000000000, 400000000000000⟩, ⟨6231809039965200, 6231809039965201⟩,
   ⟨443259123900, 443259123912⟩, ⟨99557721819430, 99557721819461⟩,
   ⟨143774053693, 143774053735⟩, ⟨-82353855102, -82353855077⟩,
   ⟨513532795823, 513540495967⟩, ⟨1635153418402, 1635259273546⟩,
   ⟨2785345847946, 2785451703426⟩, ⟨22176894979131, 22178913207794⟩, 198656600669892⟩

/-- Checkpoint state after Chunk 4 at `t = 200/20 = 10.0`. -/
@[expose] def stChunk4 : MeshState :=
  ⟨200, 20, ⟨1000000000000000, 1000000000000000⟩, ⟨15521456903268593, 15521456903268594⟩,
   ⟨133952593334, 133952593339⟩, ⟨99866137083098, 99866137083115⟩,
   ⟨17498423140, 17498423202⟩, ⟨-4031320780, -4031320765⟩,
   ⟨14473593268, 14473608326⟩, ⟨-379142826425, -379142357193⟩,
   ⟨-29174363625, -29173893153⟩, ⟨86323515626, 86326394598⟩, 213996584176898⟩

/-- Checkpoint state after Chunk 5 at `t = 130/2 = 65.0`. -/
@[expose] def stChunk5 : MeshState :=
  ⟨130, 2, ⟨6500000000000000, 6500000000000000⟩, ⟨100676562316883029, 100676562316883030⟩,
   ⟨11538559415, 11538559418⟩, ⟨99988462106245, 99988462106258⟩,
   ⟨232667155, 232667196⟩, ⟨-8269695, -8269692⟩,
   ⟨162472526, 162473066⟩, ⟨-30664286855, -30664185272⟩,
   ⟨-417556705, -417449792⟩, ⟨1573924712, 1575736984⟩, 214762703178614⟩

/-- Final checkpoint state after Chunk 6 at `t = 200/1 = 200.0`. -/
@[expose] def stChunk6 : MeshState :=
  ⟨200, 1, ⟨20000000000000000, 20000000000000000⟩, ⟨309693639241209373, 309693639241209374⟩,
   ⟨2643713848, 2643713850⟩, ⟨99997356321092, 99997356321103⟩,
   ⟨17331342, 17331383⟩, ⟨-200266, -200264⟩,
   ⟨11900317, 11900364⟩, ⟨-6963568553, -6963544620⟩,
   ⟨-31031753, -30991420⟩, ⟨111019544, 123355538⟩, 214825769905950⟩

/-- Explicit boolean equality check for `Iv` reducible across module boundaries. -/
@[expose] def eqIv (a b : Iv) : Bool :=
  (a.lo == b.lo) && (a.hi == b.hi)

/-- Soundness of `eqIv`. -/
theorem eqIv_eq {a b : Iv} (h : eqIv a b = true) : a = b := by
  rcases a with ⟨alo, ahi⟩
  rcases b with ⟨blo, bhi⟩
  simp only [eqIv, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1, h.2]

/-- Explicit boolean equality check for `MeshState` reducible across module boundaries. -/
@[expose] def eqMeshState (a b : MeshState) : Bool :=
  (a.aNum == b.aNum) && (a.aDen == b.aDen) && eqIv a.aIv b.aIv && eqIv a.zA b.zA &&
    eqIv a.uA b.uA && eqIv a.euA b.euA && eqIv a.fpA b.fpA && eqIv a.dfpA b.dfpA &&
    eqIv a.m0 b.m0 && eqIv a.d b.d && eqIv a.nA b.nA && eqIv a.iA b.iA &&
    (a.totHi == b.totHi)

/-- Soundness of `eqMeshState`. -/
theorem eqMeshState_eq {a b : MeshState} (h : eqMeshState a b = true) : a = b := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩
  rcases b with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩
  simp only [eqMeshState, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  rw [h1, h2, eqIv_eq h3, eqIv_eq h4, eqIv_eq h5, eqIv_eq h6, eqIv_eq h7, eqIv_eq h8,
    eqIv_eq h9, eqIv_eq h10, eqIv_eq h11, eqIv_eq h12, h13]

/-- Explicit boolean equality check for `Option MeshState` against a target `MeshState`. -/
@[expose] def eqOptMeshState (o : Option MeshState) (b : MeshState) : Bool :=
  match o with
  | none => false
  | some a => eqMeshState a b

/-- Soundness of `eqOptMeshState`. -/
theorem eqOptMeshState_eq {o : Option MeshState} {b : MeshState}
    (h : eqOptMeshState o b = true) : o = some b := by
  cases o with
  | none => contradiction
  | some a => exact congrArg some (eqMeshState_eq h)

/-- Kernel verification of initial state `initAtM19 = some stChunk0`. -/
theorem initAtM19_eq : initAtM19 = some stChunk0 := by decide +kernel

/-- Unfolding equation for `ivScale`. -/
theorem ivScale_def : ivScale = 100000000000000 := rfl

/-- Unfolding equation for `floorDiv`. -/
theorem floorDiv_def (a b : Int) : floorDiv a b = a / b := rfl

/-- Unfolding equation for `ceilDiv`. -/
theorem ceilDiv_def (a b : Int) : ceilDiv a b = -((-a) / b) := rfl

/-- Unfolding equation for `bleInt`. -/
theorem bleInt_def (a b : Int) :
    bleInt a b = match b - a with | .ofNat _ => true | .negSucc _ => false := rfl

/-- Unfolding equation for `bltInt`. -/
theorem bltInt_def (a b : Int) : bltInt a b = bleInt (a + 1) b := rfl

/-- Unfolding equation for `minInt`. -/
theorem minInt_def (a b : Int) : minInt a b = if bleInt a b then a else b := rfl

/-- Unfolding equation for `maxInt`. -/
theorem maxInt_def (a b : Int) : maxInt a b = if bleInt a b then b else a := rfl

/-- Unfolding equation for `ivFromRat`. -/
theorem ivFromRat_def (num den : Int) :
    ivFromRat num den = ⟨floorDiv (num * ivScale) den, ceilDiv (num * ivScale) den⟩ := rfl

/-- Unfolding equation for `ivAdd`. -/
theorem ivAdd_def (a b : Iv) : ivAdd a b = ⟨a.lo + b.lo, a.hi + b.hi⟩ := rfl

/-- Unfolding equation for `ivSub`. -/
theorem ivSub_def (a b : Iv) : ivSub a b = ⟨a.lo - b.hi, a.hi - b.lo⟩ := rfl

/-- Unfolding equation for `ivNeg`. -/
theorem ivNeg_def (a : Iv) : ivNeg a = ⟨-a.hi, -a.lo⟩ := rfl

/-- Unfolding equation for `ivUnion`. -/
theorem ivUnion_def (a b : Iv) : ivUnion a b = ⟨minInt a.lo b.lo, maxInt a.hi b.hi⟩ := rfl

/-- Unfolding equation for `ivInter`. -/
theorem ivInter_def (a b : Iv) :
    ivInter a b =
      let lo := maxInt a.lo b.lo
      let hi := minInt a.hi b.hi
      if bleInt lo hi then some ⟨lo, hi⟩ else none := rfl

/-- Unfolding equation for `ivMulNN`. -/
theorem ivMulNN_def (a b : Iv) :
    ivMulNN a b = ⟨floorDiv (a.lo * b.lo) ivScale, ceilDiv (a.hi * b.hi) ivScale⟩ := rfl

/-- Unfolding equation for `ivMulC`. -/
theorem ivMulC_def (c : Int) (a : Iv) :
    ivMulC c a = ⟨floorDiv (c * a.lo) ivScale, ceilDiv (c * a.hi) ivScale⟩ := rfl

/-- Unfolding equation for `ivMul`. -/
theorem ivMul_def (a b : Iv) :
    ivMul a b =
      let p1 := a.lo * b.lo
      let p2 := a.lo * b.hi
      let p3 := a.hi * b.lo
      let p4 := a.hi * b.hi
      ⟨floorDiv (minInt (minInt p1 p2) (minInt p3 p4)) ivScale,
        ceilDiv (maxInt (maxInt p1 p2) (maxInt p3 p4)) ivScale⟩ := rfl

/-- Unfolding equation for `ivDivPos`. -/
theorem ivDivPos_def (a b : Iv) :
    ivDivPos a b =
      if bltInt 0 b.lo && bleInt b.lo b.hi then
        let p1 := floorDiv (a.lo * ivScale) b.lo
        let p2 := floorDiv (a.lo * ivScale) b.hi
        let q1 := ceilDiv (a.hi * ivScale) b.lo
        let q2 := ceilDiv (a.hi * ivScale) b.hi
        some ⟨minInt p1 p2, maxInt q1 q2⟩
      else none := rfl

/-- Unfolding equation for `ivSq`. -/
theorem ivSq_def (a : Iv) :
    ivSq a =
      if bleInt 0 a.lo then ⟨floorDiv (a.lo * a.lo) ivScale, ceilDiv (a.hi * a.hi) ivScale⟩
      else if bleInt a.hi 0 then ⟨floorDiv (a.hi * a.hi) ivScale, ceilDiv (a.lo * a.lo) ivScale⟩
      else ⟨0, ceilDiv (maxInt (a.lo * a.lo) (a.hi * a.hi)) ivScale⟩ := rfl

/-- Unfolding equation for `ivMaxAbs`. -/
theorem ivMaxAbs_def (a : Iv) :
    ivMaxAbs a = maxInt (Int.ofNat a.lo.natAbs) (Int.ofNat a.hi.natAbs) := rfl

/-- Base equation for `expHornerPos`. -/
theorem expHornerPos_zero (yLo yHi lo hi : Int) :
    expHornerPos yLo yHi 0 lo hi = ⟨lo, hi⟩ := rfl

/-- Step equation for `expHornerPos`. -/
theorem expHornerPos_succ (yLo yHi : Int) (k : Nat) (lo hi : Int) :
    expHornerPos yLo yHi (k + 1) lo hi =
      let d := Int.ofNat (k + 1) * ivScale
      expHornerPos yLo yHi k (ivScale + floorDiv (yLo * lo) d)
        (ivScale + ceilDiv (yHi * hi) d) := rfl

/-- Base equation for `expHornerNeg`. -/
theorem expHornerNeg_zero (yLo yHi lo hi : Int) :
    expHornerNeg yLo yHi 0 lo hi = ⟨lo, hi⟩ := rfl

/-- Step equation for `expHornerNeg`. -/
theorem expHornerNeg_succ (yLo yHi : Int) (k : Nat) (lo hi : Int) :
    expHornerNeg yLo yHi (k + 1) lo hi =
      let d := Int.ofNat (k + 1) * ivScale
      expHornerNeg yLo yHi k (ivScale + floorDiv (yLo * hi) d)
        (ivScale + ceilDiv (yHi * lo) d) := rfl

/-- Base equation for `sqIter`. -/
theorem sqIter_zero (lo hi : Int) : sqIter 0 lo hi = ⟨lo, hi⟩ := rfl

/-- Step equation for `sqIter`. -/
theorem sqIter_succ (k : Nat) (lo hi : Int) :
    sqIter (k + 1) lo hi =
      sqIter k (floorDiv (lo * lo) ivScale) (ceilDiv (hi * hi) ivScale) := rfl

/-- Unfolding equation for `ivExpPtAux`. -/
theorem ivExpPtAux_def (num den : Int) (k pow2 : Nat) :
    ivExpPtAux num den k pow2 =
      let y := ivFromRat num (Int.ofNat pow2 * den)
      let acc :=
        if bleInt 0 num then expHornerPos y.lo y.hi 8 ivScale ivScale
        else expHornerNeg y.lo y.hi 8 ivScale ivScale
      sqIter k (maxInt 0 (acc.lo - 3)) (acc.hi + 3) := rfl

/-- Unfolding equation for `ivExpPt`. -/
theorem ivExpPt_def (num den : Int) :
    ivExpPt num den =
      if bltInt 0 den then
        let ax := num.natAbs
        let ad := den.natAbs
        if Nat.ble (8 * ax) ad then some (ivExpPtAux num den 0 1)
        else if Nat.ble (8 * ax) (16 * ad) then some (ivExpPtAux num den 4 16)
        else if Nat.ble (8 * ax) (256 * ad) then some (ivExpPtAux num den 8 256)
        else none
      else none := rfl

/-- Unfolding equation for `ivExpFast`. -/
theorem ivExpFast_def (x : Iv) :
    ivExpFast x =
      if bleInt x.lo x.hi && bleInt (2 * (x.hi - x.lo)) ivScale then
        match ivExpPt x.lo ivScale with
        | some e0 =>
            let delta := x.hi - x.lo
            some ⟨e0.lo, ceilDiv (e0.hi * (ivScale + 2 * delta)) ivScale⟩
        | none => none
      else none := rfl

/-- Unfolding equation for `ivRecipOdd`. -/
theorem ivRecipOdd_def (j : Nat) :
    ivRecipOdd j =
      match j with
      | 0 => (100000000000000, 100000000000000)
      | 1 => (33333333333333, 33333333333334)
      | 2 => (20000000000000, 20000000000000)
      | 3 => (14285714285714, 14285714285715)
      | 4 => (11111111111111, 11111111111112)
      | 5 => (9090909090909, 9090909090910)
      | 6 => (7692307692307, 7692307692308)
      | 7 => (6666666666666, 6666666666667)
      | 8 => (5882352941176, 5882352941177)
      | _ => (5263157894736, 5263157894737) := rfl

/-- Base equation for `logHornerLoop`. -/
theorem logHornerLoop_zero (t2Lo t2Hi lo hi : Int) :
    logHornerLoop t2Lo t2Hi 0 lo hi = ⟨lo, hi⟩ := rfl

/-- Step equation for `logHornerLoop`. -/
theorem logHornerLoop_succ (t2Lo t2Hi : Int) (j : Nat) (lo hi : Int) :
    logHornerLoop t2Lo t2Hi (j + 1) lo hi =
      let (rLo, rHi) := ivRecipOdd j
      logHornerLoop t2Lo t2Hi j
        (rLo + floorDiv (t2Lo * lo) ivScale)
        (rHi + ceilDiv (t2Hi * hi) ivScale) := rfl

/-- Unfolding equation for `ivLogAux`. -/
theorem ivLogAux_def (num den : Int) :
    ivLogAux num den =
      if bltInt 0 den && Nat.ble (5 * num.natAbs) den.natAbs then
        let t := ivFromRat num den
        let t2 := ivSq t
        let acc := logHornerLoop t2.lo t2.hi 9 5263157894736 5263157894737
        let val := ivMul t acc
        some ⟨2 * val.lo - 1, 2 * val.hi + 1⟩
      else none := rfl

/-- Unfolding equation for `ivLog2Val`. -/
theorem ivLog2Val_def : ivLog2Val = ⟨69314718055990, 69314718056000⟩ := rfl

/-- Unfolding equation for `ivLog2Check`. -/
theorem ivLog2Check_def :
    ivLog2Check =
      match ivLogAux 1 5, ivLogAux 1 7 with
      | some l1, some l2 => decide (ivAdd l1 l2 = ivLog2Val)
      | _, _ => false := rfl

/-- Base equation for `normRat2Loop`. -/
theorem normRat2Loop_zero (k num den : Int) :
    normRat2Loop 0 k num den = (k, num, den) := rfl

/-- Step equation for `normRat2Loop`. -/
theorem normRat2Loop_succ (n : Nat) (k num den : Int) :
    normRat2Loop (n + 1) k num den =
      if bltInt (3 * num) (2 * den) then normRat2Loop n (k - 1) (2 * num) den
      else if bltInt (4 * den) (3 * num) then normRat2Loop n (k + 1) num (2 * den)
      else (k, num, den) := rfl

/-- Unfolding equation for `ivLogRat`. -/
theorem ivLogRat_def (num den : Int) :
    ivLogRat num den =
      if bltInt 0 num && bltInt 0 den then
        let (k, rNum, rDen) := normRat2Loop 25 0 num den
        if bleInt (2 * rDen) (3 * rNum) && bleInt (3 * rNum) (4 * rDen) then
          match ivLogAux (rNum - rDen) (rNum + rDen) with
          | some lr =>
              let l2 := ivLog2Val
              let klog : Iv :=
                if bleInt 0 k then ⟨k * l2.lo, k * l2.hi⟩ else ⟨k * l2.hi, k * l2.lo⟩
              some (ivAdd klog lr)
          | none => none
        else none
      else none := rfl

/-- Unfolding equation for `cLam`. -/
theorem cLam_def : cLam = 146797000000000 := rfl

/-- Unfolding equation for `ivInvLam`. -/
theorem ivInvLam_def : ivInvLam = ⟨68121283132489, 68121283132490⟩ := rfl

/-- Unfolding equation for `ivInvXi`. -/
theorem ivInvXi_def : ivInvXi = ⟨131133610724631, 131133610724632⟩ := rfl

/-- Unfolding equation for `ivXiP1`. -/
theorem ivXiP1_def : ivXiP1 = ⟨176258100000000, 176258100000000⟩ := rfl

/-- Unfolding equation for `cSig`. -/
theorem cSig_def : cSig = 4925360000000 := rfl

/-- Unfolding equation for `ivInvSig`. -/
theorem ivInvSig_def : ivInvSig = ⟨2030308444458882, 2030308444458883⟩ := rfl

/-- Unfolding equation for `ivV0`. -/
theorem ivV0_def : ivV0 = ⟨-2500232409187, -2500232409186⟩ := rfl

/-- Unfolding equation for `ivUStar`. -/
theorem ivUStar_def : ivUStar = ⟨264387150000000, 264387150000000⟩ := rfl

/-- Unfolding equation for `ivQMin`. -/
theorem ivQMin_def : ivQMin = ⟨-253925394539025, -253925394539025⟩ := rfl

/-- Unfolding equation for `zRat`. -/
theorem zRat_def (vNum vDen : Int) :
    zRat vNum vDen =
      (492536000000 * vDen + 762581 * (10000000 * vNum - 395857 * vDen), 492536000000 * vDen) :=
  rfl

/-- Unfolding equation for `ivFpPt`. -/
theorem ivFpPt_def (vNum vDen : Int) :
    ivFpPt vNum vDen =
      let (zNum, zDen) := zRat vNum vDen
      if bltInt 0 zNum && bltInt 0 zDen then
        let zIv := ivFromRat zNum zDen
        match ivLogRat zNum zDen with
        | some lz =>
            let arg := ivNeg (ivMul ivInvXi lz)
            match ivExpFast arg with
            | some uIv =>
                match ivExpFast (ivNeg uIv) with
                | some euIv =>
                    match ivDivPos uIv zIv with
                    | some uz =>
                        let fpIv := ivMulNN ivInvSig (ivMulNN uz euIv)
                        match ivDivPos (ivSub uIv ivXiP1) (ivMulC cSig zIv) with
                        | some dfpDiv =>
                            some (zIv, uIv, euIv, fpIv, ivMul fpIv dfpDiv)
                        | none => none
                    | none => none
                | none => none
            | none => none
        | none => none
      else none := rfl

/-- Base equation for `iterBlock`. -/
theorem iterBlock_zero {α : Type _} (f : α → Option α) (x : α) :
    iterBlock f 0 x = some x := rfl

/-- Step equation for `iterBlock`. -/
theorem iterBlock_succ {α : Type _} (f : α → Option α) (n : Nat) (x : α) :
    iterBlock f (n + 1) x =
      match f x with
      | some y => iterBlock f n y
      | none => none := rfl

/-- Unfolding equation for `makeStepConsts`. -/
theorem makeStepConsts_def (hNum hDen : Int) :
    makeStepConsts hNum hDen =
      if bltInt 0 hNum && bltInt 0 hDen then
        let hIv := ivFromRat hNum hDen
        let hHalf : Iv := ⟨0, ceilDiv hIv.hi 2⟩
        match ivExpPt (-146797 * hNum) (100000 * hDen) with
        | none => none
        | some e =>
            let h2 := ivSq hIv
            let h3 := ivMulNN h2 hIv
            let h4 := ivMulNN h2 h2
            let k0Rec := ivMulNN ivInvLam (ivSub ⟨ivScale, ivScale⟩ e)
            let k0Box : Iv := ⟨floorDiv (e.lo * hIv.lo) ivScale, hIv.hi⟩
            match ivInter ⟨maxInt 0 k0Rec.lo, k0Rec.hi⟩ k0Box with
            | none => none
            | some k0 =>
                let k1Rec := ivMul ivInvLam (ivSub hIv k0)
                let k1Box : Iv := ⟨floorDiv (e.lo * h2.lo) (2 * ivScale), ceilDiv h2.hi 2⟩
                match ivInter ⟨maxInt 0 k1Rec.lo, k1Rec.hi⟩ k1Box with
                | none => none
                | some k1 =>
                    let k2Rec := ivMul ivInvLam (ivSub h2 ⟨2 * k1.lo, 2 * k1.hi⟩)
                    let k2Box : Iv := ⟨floorDiv (e.lo * h3.lo) (3 * ivScale), ceilDiv h3.hi 3⟩
                    match ivInter ⟨maxInt 0 k2Rec.lo, k2Rec.hi⟩ k2Box with
                    | none => none
                    | some k2 =>
                        let k3Rec := ivMul ivInvLam (ivSub h3 ⟨3 * k2.lo, 3 * k2.hi⟩)
                        let k3Box : Iv :=
                          ⟨floorDiv (e.lo * h4.lo) (4 * ivScale), ceilDiv h4.hi 4⟩
                        match ivInter ⟨maxInt 0 k3Rec.lo, k3Rec.hi⟩ k3Box with
                        | none => none
                        | some k3 =>
                            let k2h : Iv := ⟨floorDiv k2.lo 2, ceilDiv k2.hi 2⟩
                            let k3h : Iv := ⟨floorDiv k3.lo 2, ceilDiv k3.hi 2⟩
                            some ⟨hNum, hDen, hIv, hHalf, e, k0, k1, k2, k2h, k3h⟩
      else none := rfl

/-- Unfolding equation for `step2`. -/
theorem step2_def (sc : StepConsts) (st : MeshState) :
    step2 sc st =
      let bNum := st.aNum + sc.hNum
      let bDen := st.aDen
      let bIv := ivFromRat bNum bDen
      match ivFpPt bNum bDen with
      | none => none
      | some (zB, uB, euB, fpB, dfpB) =>
          let zBox : Iv := ⟨st.zA.lo, zB.hi⟩
          let uBox : Iv := ⟨uB.lo, st.uA.hi⟩
          let szBox := ivMulC cSig zBox
          if bltInt 0 st.zA.lo && bleInt st.zA.lo zB.hi &&
              bltInt 0 uB.lo && bleInt uB.lo st.uA.hi &&
              bleInt 0 st.euA.lo && bleInt st.euA.lo euB.hi &&
              bltInt 0 szBox.lo then
            let uzBox : Iv :=
              ⟨floorDiv (uB.lo * ivScale) zB.hi, ceilDiv (st.uA.hi * ivScale) st.zA.lo⟩
            let fpBox := ivMulNN ivInvSig (ivMulNN uzBox ⟨st.euA.lo, euB.hi⟩)
            match ivDivPos (ivSub uBox ivXiP1) szBox with
            | none => none
            | some dfpDiv =>
                let dfpBox := ivMul fpBox dfpDiv
                let qBox := ivAdd (ivSq (ivSub uBox ivUStar)) ivQMin
                match ivDivPos qBox (ivSq szBox) with
                | none => none
                | some ddfpDiv =>
                    let ddfpBox := ivMul fpBox ddfpDiv
                    let m2 := floorDiv (ddfpBox.lo + ddfpBox.hi) 2
                    let r2 := maxInt (m2 - ddfpBox.lo) (ddfpBox.hi - m2)
                    let m2Iv : Iv := ⟨m2, m2⟩
                    let mMain := ivAdd (ivMulNN sc.e st.m0)
                      (ivAdd (ivMulNN st.fpA sc.k0)
                        (ivAdd (ivMul st.dfpA sc.k1) (ivMul m2Iv sc.k2h)))
                    let errM := ceilDiv (r2 * sc.k2h.hi) ivScale
                    let mNext : Iv := ⟨mMain.lo - errM, mMain.hi + errM⟩
                    let c0 := ivSub (ivSub (ivMulC (2 * cLam) bIv) ⟨2 * ivScale, 2 * ivScale⟩)
                      (ivMulC (4 * cLam) st.aIv)
                    let c0Abs := ivMaxAbs c0
                    let dPrev := ivMul sc.e
                      (ivAdd st.d (ivMulNN (ivMulC (2 * cLam) sc.hIv) st.m0))
                    let dTerm0 := ivMul st.fpA (ivSub (ivMul c0 sc.k0) (ivMulC (4 * cLam) sc.k1))
                    let dTerm1 := ivMul st.dfpA (ivSub (ivMul c0 sc.k1) (ivMulC (4 * cLam) sc.k2))
                    let dTerm2 := ivMul m2Iv (ivSub (ivMul c0 sc.k2h) (ivMulC (4 * cLam) sc.k3h))
                    let errD := ceilDiv (r2 * (ceilDiv (c0Abs * sc.k2h.hi) ivScale +
                      ceilDiv (4 * cLam * sc.k3h.hi) ivScale)) ivScale
                    let dMain := ivAdd dTerm0 (ivAdd dTerm1 dTerm2)
                    let dNext : Iv := ⟨dPrev.lo + dMain.lo - errD, dPrev.hi + dMain.hi + errD⟩
                    let nB := ivAdd (ivMul ⟨2 * bIv.lo, 2 * bIv.hi⟩ fpB) dNext
                    match ivDivPos (ivSq nB) mNext with
                    | none => none
                    | some iBDiv =>
                        let iB := ivMulC cLam iBDiv
                        let m0Coarse := ivUnion st.m0
                          (ivAdd (ivMulNN sc.e st.m0) (ivMulNN sc.k0 fpBox))
                        let m0pCoarse := ivSub fpBox (ivMulC cLam m0Coarse)
                        let m0Hull := ivUnion
                          (ivAdd st.m0 (ivMul sc.hHalf m0pCoarse))
                          (ivSub mNext (ivMul sc.hHalf m0pCoarse))
                        match ivInter m0Coarse m0Hull with
                        | none => none
                        | some m0Ab =>
                            let m0pBox := ivSub fpBox (ivMulC cLam m0Ab)
                            let tBox : Iv := ⟨st.aIv.lo, bIv.hi⟩
                            let vfpBox := ivMul ⟨2 * tBox.lo, 2 * tBox.hi⟩ dfpBox
                            let gBox := ivAdd vfpBox (ivMulC (2 * cLam) m0Ab)
                            let nCoarse := ivUnion st.nA
                              (ivAdd (ivMul sc.e st.nA) (ivMul sc.k0 gBox))
                            let npCoarse := ivSub gBox (ivMulC cLam nCoarse)
                            let nHull := ivUnion
                              (ivAdd st.nA (ivMul sc.hHalf npCoarse))
                              (ivSub nB (ivMul sc.hHalf npCoarse))
                            match ivInter nCoarse nHull with
                            | none => none
                            | some nAb =>
                                let npBox := ivSub gBox (ivMulC cLam nAb)
                                match ivDivPos nAb m0Ab, ivDivPos (ivSq nAb) m0Ab with
                                | some rBox, some sqDiv =>
                                    let ipBox := ivMulC cLam (ivMul rBox
                                      (ivSub ⟨2 * npBox.lo, 2 * npBox.hi⟩ (ivMul rBox m0pBox)))
                                    let trapHi := ceilDiv (sc.hIv.hi * (st.iA.hi + iB.hi))
                                      (2 * ivScale) +
                                      ceilDiv ((ivSq sc.hIv).hi * (ipBox.hi - ipBox.lo))
                                        (8 * ivScale)
                                    let box0Hi := ceilDiv (sc.hIv.hi * (ivMulC cLam sqDiv).hi)
                                      ivScale
                                    some ⟨bNum, bDen, bIv, zB, uB, euB, fpB, dfpB,
                                      mNext, dNext, nB, iB, st.totHi + minInt trapHi box0Hi⟩
                                | _, _ => none
          else none := rfl

/-- Unfolding equation for `runSeg`. -/
theorem runSeg_def (hNum hDen : Int) (n : Nat) (st : MeshState) :
    runSeg hNum hDen n st =
      match makeStepConsts hNum hDen with
      | none => none
      | some sc =>
          if bltInt 0 st.aDen then
            if st.aDen == hDen then
              iterStrict forceMeshState (step2 sc) n st
            else if (st.aNum * hDen) % st.aDen == 0 then
              let st0 := { st with aNum := (st.aNum * hDen) / st.aDen, aDen := hDen }
              iterStrict forceMeshState (step2 sc) n st0
            else none
          else none := rfl

/-- Unfolding equation for `initAtM19`. -/
theorem initAtM19_def :
    initAtM19 =
      match ivFpPt (-20) 1000, ivExpPt (-146797) 100000000, ivFpPt (-19) 1000 with
      | some (_, _, _, fpM20, _), some eInit, some (zA, uA, euA, fpA, dfpA) =>
          let m0Lo := (ivMulNN (ivFromRat 1 1000) (ivMulNN eInit fpM20)).lo
          let aIv := ivFromRat (-19) 1000
          let m0Hi := (ivMulNN (ivSub aIv ivV0) fpA).hi
          let m0Box : Iv := ⟨m0Lo, m0Hi⟩
          let dCoeff : Iv := ⟨(ivFromRat (-201) 100).lo, (ivFromRat (-190) 100).hi⟩
          let dBox := ivMul dCoeff m0Box
          let nA := ivAdd (ivMul ⟨2 * aIv.lo, 2 * aIv.hi⟩ fpA) dBox
          match ivDivPos (ivSq nA) m0Box with
          | some iADiv =>
              let iA := ivMulC cLam iADiv
              some ⟨-19, 1000, aIv, zA, uA, euA, fpA, dfpA, m0Box, dBox, nA, iA, 0⟩
          | none => none
      | _, _, _ => none := rfl

/-- Unfolding equation for `stChunk6`. -/
theorem stChunk6_def :
    stChunk6 =
      ⟨200, 1, ⟨20000000000000000, 20000000000000000⟩, ⟨309693639241209373, 309693639241209374⟩,
       ⟨2643713848, 2643713850⟩, ⟨99997356321092, 99997356321103⟩,
       ⟨17331342, 17331383⟩, ⟨-200266, -200264⟩,
       ⟨11900317, 11900364⟩, ⟨-6963568553, -6963544620⟩,
       ⟨-31031753, -30991420⟩, ⟨111019544, 123355538⟩, 214825769905950⟩ := rfl

end FixedPointNumericCore

end Papers.arxiv_1801_03055

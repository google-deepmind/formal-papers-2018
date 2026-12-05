module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorraine A. K Ayad, Giulia Bernardini,
   Roberto Grossi, Costas S. Iliopoulos, Nadia Pisanti, Solon P. Pissis, Giovanna Rosone,
   "Longest Property-Preserved Common Factor", arXiv:1810.02099,
   https://arxiv.org/abs/1810.02099. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_02099.Palindromic
public import Papers.arxiv_1810_02099.WordRAM.Compress
public import Papers.arxiv_1810_02099.WordRAM.DC3
public import Papers.arxiv_1810_02099.WordRAM.PalDP
public import CslibFrontier.Computability.WordRAM.Realization.Program.Standard

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Word-RAM Algorithm for Theorem 3 (`LPALCF`, `main.tex:347-363`)

Assembles the full linear-time Word-RAM implementation `lpalcfProg` of algorithm `lPalcf` from
Section 4 of `arXiv:1810.02099`:

1. Manacher's algorithm (`manacherProg`) computes all maximal odd and even palindrome radii of
   `x` and `y`.
2. Polynomial-alphabet radix compression (`compressAlphabetProg`) maps `x ++ y` over
   `{1, …, (|x| + |y|) ^ c}` to dense positive ranks in `{1, …, |x| + |y|}`.
3. Kärkkäinen–Sanders DC3 (`dc3Prog`), Kasai (`kasaiProg`), and the monotone-stack LCP Cartesian
   tree (`lcpTreeProg`) build the suffix-array LCP tree of `T = x' ++ [s₁] ++ y' ++ [s₂]`.
4. The bottom-up pass `palDpLoop` computes per-node maximum odd/even right half lengths from `x`
   and `y` and maximizes `min d(u) (min maxRx(u) maxRy(u))`.

Lifted via `Realizes.exists_standard_basis_init_program_state_from_words` to a width-blind
standard-basis Word-RAM program (`Program .standard r`, `¬prog.ReadsWidth`) returning `lpalcf x y`
in `O((c + 1) * (|x| + |y| + 1))` steps (`O(|x| + |y|)` for any fixed exponent `c`).
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.Lean.SuffixArray Cslib.Algorithms.Lean.Palindrome
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ## Input encoding and stage pipeline -/

/-- Canonical flat Word-RAM input encoding `[c, |x|, |y|] ++ x ++ y` for Theorem 3 (`lPalcf`). -/
@[expose] def lpalcfInput (c : ℕ) (x y : List ℕ) : List ℕ :=
  [c, x.length, y.length] ++ x ++ y

private def lpalcfBuildTree (p : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog Unit := do
  let c := p.1.1
  let nx := p.1.2
  let ny := p.2.1
  let base := p.2.2
  let N := nx + ny
  let M := N + 2
  let m := N + 1
  manacherProg ⟨nx, 4, base⟩
  manacherProg ⟨ny, 4 + nx, base + 2 * M⟩
  compressAlphabetProg ⟨c + 1, N, 4, base + 4 * M, base + 16 * M⟩
  copyRange ((base + 4 * M, base + 5 * M), nx)
  Memory.write (base + 5 * M + nx) (N + 1)
  copyRange ((base + 4 * M + nx, base + 5 * M + nx + 1), ny)
  Memory.write (base + 5 * M + nx + 1 + ny) (N + 2)
  dc3Prog ⟨base + 5 * M, M, M + 1, base + 6 * M, base + 16 * M⟩
  kasaiProg ⟨M, base + 5 * M, base + 6 * M, base + 7 * M, base + 8 * M⟩
  let _ ← lcpTreeProg
    ⟨base + 8 * M + 1, m, base + 9 * M, base + 10 * M, base + 11 * M, base + 16 * M⟩
  pure ()

private def progOddLen (m : ℕ) : Memory.Prog ℕ :=
  if m = 0 then pure 0 else pure (2 * m - 1)

private theorem clientResult_progOddLen (m : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (progOddLen m) = 2 * m - 1 := by
  unfold progOddLen; split_ifs <;> simp only [clientResult_pure]; omega

private theorem clientState_progOddLen (m : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (progOddLen m) = s := by
  unfold progOddLen; split_ifs <;> exact clientState_pure _ _

private theorem memoryCost_progOddLen (m : ℕ) (s : Memory.State) :
    memoryCost (progOddLen m) s = 0 := by
  unfold progOddLen; split_ifs <;> exact memoryCost_pure _ _

private theorem validHistory_progOddLen (w m : ℕ) (s : Memory.State) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (progOddLen m)) := by
  unfold progOddLen; split_ifs <;> exact validHistory_pure _ _ _

private theorem progOddLen_realizes :
    Realizes .exact progOddLen (WordEncoding.encode (α := ℕ))
      (WordEncoding.encode (α := ℕ)) (fun w m _ => Fits w (2 * m)) (fun _ _ => 0) := by
  unfold progOddLen
  realize []
  all_goals first | exact h.of_le (by omega) | omega

/-- Linear-time Word-RAM implementation of algorithm `lPalcf` (`main.tex:338-363`).
Expects `d = (c, nx, ny)` and strings `x`, `y` at memory addresses `4 .. 4 + nx - 1` and
`4 + nx .. 4 + nx + ny - 1` (the `Memory.State.init (lpalcfInput c x y)` layout). -/
def lpalcfProg (d : ℕ × ℕ × ℕ) : Memory.Prog ℕ := do
  let c := d.1
  let nx := d.2.1
  let ny := d.2.2
  if nx = 0 then
    pure 0
  else if ny = 0 then
    pure 0
  else do
    let M := nx + ny + 2
    let base ← Memory.allocDirty (32 * M + 5)
    lpalcfBuildTree ((c, nx), (ny, base))
    let res ← palDpLoop (nx, ny, base)
    let oddLen ← progOddLen res.2.1
    progMax (oddLen, 2 * res.2.2)

private theorem lpalcf_state_mem_x {c : ℕ} {x y : List ℕ} {i : ℕ} (hi : i < x.length) :
    (Memory.State.init (lpalcfInput c x y)).mem (4 + i) = x[i] := by
  simp only [Memory.State.init, Data.init, lpalcfInput]
  have hne : 4 + i ≠ 0 := by omega
  simp only [hne, ↓reduceIte, show 4 + i - 1 = 3 + i by omega]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
  simp only [Option.getD_some, List.append_assoc]
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_cons, List.length_nil]
  have heq : (x ++ y)[3 + i - 3]'(by simp; omega) = (x ++ y)[i]'(by simp; omega) := by
    congr 1; omega
  rw [heq, List.getElem_append_left hi]

private theorem lpalcf_state_mem_y {c : ℕ} {x y : List ℕ} {j : ℕ} (hj : j < y.length) :
    (Memory.State.init (lpalcfInput c x y)).mem (4 + x.length + j) = y[j] := by
  simp only [Memory.State.init, Data.init, lpalcfInput]
  have hne : 4 + x.length + j ≠ 0 := by omega
  simp only [hne, ↓reduceIte, show 4 + x.length + j - 1 = 3 + (x.length + j) by omega]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
  simp only [Option.getD_some, List.append_assoc]
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_cons, List.length_nil]
  have heq : (x ++ y)[3 + (x.length + j) - 3]'(by simp; omega) =
      (x ++ y)[x.length + j]'(by simp; omega) := by congr 1; omega
  rw [heq, List.getElem_append_right (Nat.le_add_right x.length j)]
  congr 1; omega

private theorem lpalcf_state_mem_xy {c : ℕ} {x y : List ℕ} {t : ℕ}
    (ht : t < x.length + y.length) :
    (Memory.State.init (lpalcfInput c x y)).mem (4 + t) =
      (x ++ y)[t]'(by simp; omega) := by
  by_cases htx : t < x.length
  · rw [List.getElem_append_left htx]; exact lpalcf_state_mem_x htx
  · rw [List.getElem_append_right (by omega)]
    simpa [Nat.add_assoc, Nat.add_sub_of_le (show x.length ≤ t by omega)] using
      lpalcf_state_mem_y (c := c) (x := x) (y := y) (j := t - x.length) (by omega)

private theorem pow_lt_succ_pow_succ {N c : ℕ} (hN : 1 ≤ N) :
    N ^ c < (N + 1) ^ (c + 1) := by
  have h1 : N ^ c ≤ (N + 1) ^ c := Nat.pow_le_pow_left (by omega) c
  have h2 : 1 ≤ (N + 1) ^ c := Nat.one_le_pow _ _ (by omega)
  rw [Nat.pow_succ]
  nlinarith

/-! ## Shared 7-stage pipeline states and specification -/

private noncomputable abbrev lpS1 (nx base : ℕ) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState s (manacherProg ⟨nx, 4, base⟩)

private noncomputable abbrev lpS2 (nx ny base : ℕ) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (lpS1 nx base s)
    (manacherProg ⟨ny, 4 + nx, base + 2 * (nx + ny + 2)⟩)

private noncomputable abbrev lpS3 (c nx ny base : ℕ) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (lpS2 nx ny base s)
    (compressAlphabetProg ⟨c + 1, nx + ny, 4, base + 4 * (nx + ny + 2),
      base + 16 * (nx + ny + 2)⟩)

private noncomputable abbrev lpS4 (c nx ny base : ℕ) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (lpS3 c nx ny base s)
    (copyRange ((base + 4 * (nx + ny + 2), base + 5 * (nx + ny + 2)), nx))

private noncomputable abbrev lpS5 (c nx ny base : ℕ) (s : Memory.State) : Memory.State :=
  ⟨Function.update (lpS4 c nx ny base s).mem (base + 5 * (nx + ny + 2) + nx) (nx + ny + 1),
    (lpS4 c nx ny base s).frontier⟩

private noncomputable abbrev lpS6 (c nx ny base : ℕ) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (lpS5 c nx ny base s)
    (copyRange ((base + 4 * (nx + ny + 2) + nx, base + 5 * (nx + ny + 2) + nx + 1), ny))

private noncomputable abbrev lpS7 (c nx ny base : ℕ) (s : Memory.State) : Memory.State :=
  ⟨Function.update (lpS6 c nx ny base s).mem (base + 5 * (nx + ny + 2) + nx + 1 + ny)
    (nx + ny + 2), (lpS6 c nx ny base s).frontier⟩

private noncomputable abbrev lpS8 (c nx ny base : ℕ) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (lpS7 c nx ny base s)
    (dc3Prog ⟨base + 5 * (nx + ny + 2), nx + ny + 2, nx + ny + 3,
      base + 6 * (nx + ny + 2), base + 16 * (nx + ny + 2)⟩)

private noncomputable abbrev lpS9 (c nx ny base : ℕ) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (lpS8 c nx ny base s)
    (kasaiProg ⟨nx + ny + 2, base + 5 * (nx + ny + 2), base + 6 * (nx + ny + 2),
      base + 7 * (nx + ny + 2), base + 8 * (nx + ny + 2)⟩)

private noncomputable abbrev lpS10 (c nx ny base : ℕ) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (lpS9 c nx ny base s)
    (lcpTreeProg ⟨base + 8 * (nx + ny + 2) + 1, nx + ny + 1,
      base + 9 * (nx + ny + 2), base + 10 * (nx + ny + 2),
      base + 11 * (nx + ny + 2), base + 16 * (nx + ny + 2)⟩)

private noncomputable abbrev lpX' (c nx ny base : ℕ) (s : Memory.State) : List ℕ :=
  memList (lpS3 c nx ny base s).mem (base + 4 * (nx + ny + 2)) nx

private noncomputable abbrev lpY' (c nx ny base : ℕ) (s : Memory.State) : List ℕ :=
  memList (lpS3 c nx ny base s).mem (base + 4 * (nx + ny + 2) + nx) ny

private noncomputable abbrev lpSA (c nx ny base : ℕ) (s : Memory.State) : List ℕ :=
  memList (lpS8 c nx ny base s).mem (base + 6 * (nx + ny + 2)) (nx + ny + 2)

private theorem clientState_lpalcfBuildTree (c nx ny base : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (lpalcfBuildTree ((c, nx), (ny, base))) =
      lpS10 c nx ny base s := by
  unfold lpalcfBuildTree; dsimp only
  rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind,
    clientState_bind_write, clientState_bind, clientState_bind_write,
    clientState_bind, clientState_bind, clientState_bind, clientState_pure]

private structure LPalcfStagesSpec (c nx ny base : ℕ) (s : Memory.State) : Prop where
  hfr1 : (lpS1 nx base s).frontier = s.frontier
  hfr2 : (lpS2 nx ny base s).frontier = s.frontier
  hfr3 : (lpS3 c nx ny base s).frontier = s.frontier
  hfr4 : (lpS4 c nx ny base s).frontier = s.frontier
  hfr6 : (lpS6 c nx ny base s).frontier = s.frontier
  hfr8 : (lpS8 c nx ny base s).frontier = s.frontier
  hfr9 : (lpS9 c nx ny base s).frontier = s.frontier
  hfr10 : (lpS10 c nx ny base s).frontier = s.frontier
  hcv : CompressValid ⟨c + 1, nx + ny, 4, base + 4 * (nx + ny + 2), base + 16 * (nx + ny + 2)⟩
    (lpS2 nx ny base s).mem
  hdc3_v : DC3Valid ⟨base + 5 * (nx + ny + 2), nx + ny + 2, nx + ny + 3,
    base + 6 * (nx + ny + 2), base + 16 * (nx + ny + 2)⟩ (lpS7 c nx ny base s).mem
  hk_disj : KasaiDisj ⟨nx + ny + 2, base + 5 * (nx + ny + 2), base + 6 * (nx + ny + 2),
    base + 7 * (nx + ny + 2), base + 8 * (nx + ny + 2)⟩
  hlt_v : LCPTreeValid ⟨base + 8 * (nx + ny + 2) + 1, nx + ny + 1,
    base + 9 * (nx + ny + 2), base + 10 * (nx + ny + 2),
    base + 11 * (nx + ny + 2), base + 16 * (nx + ny + 2)⟩
  hx'l : (lpX' c nx ny base s).length = nx
  hy'l : (lpY' c nx ny base s).length = ny
  hsa : IsSuffixArray
    (lpX' c nx ny base s ++ [nx + ny + 1] ++ lpY' c nx ny base s ++ [nx + ny + 2])
    (lpSA c nx ny base s)
  hs8_T : ∀ t (ht : t < nx + ny + 2),
    (lpS8 c nx ny base s).mem (base + 5 * (nx + ny + 2) + t) =
      (lpX' c nx ny base s ++ [nx + ny + 1] ++ lpY' c nx ny base s ++ [nx + ny + 2])[t]'(by
        simp [lpX', lpY', memList_length]; omega)
  hs8_sa : ∀ r (hr : r < nx + ny + 2),
    (lpS8 c nx ny base s).mem (base + 6 * (nx + ny + 2) + r) =
      (lpSA c nx ny base s)[r]'(by rw [lpSA, memList_length]; exact hr)
  hchar_iff : ∀ (i : ℕ) (hi : i < nx) (j : ℕ) (hj : j < ny),
    (lpX' c nx ny base s)[i]'(by rw [lpX', memList_length]; exact hi) =
      (lpY' c nx ny base s)[j]'(by rw [lpY', memList_length]; exact hj) ↔
      (memList s.mem 4 nx)[i]! = (memList s.mem (4 + nx) ny)[j]!
  hs10_radX : ∀ k ≤ 2 * nx, (lpS10 c nx ny base s).mem (base + k) = radius (memList s.mem 4 nx) k
  hs10_radY : ∀ k ≤ 2 * ny,
    (lpS10 c nx ny base s).mem (base + 2 * (nx + ny + 2) + k) =
      radius (memList s.mem (4 + nx) ny) k
  hs10_sa : ∀ r (hr : r < nx + ny + 2),
    (lpS10 c nx ny base s).mem (base + 6 * (nx + ny + 2) + r) =
      (lpSA c nx ny base s)[r]'(by rw [lpSA, memList_length]; exact hr)
  hs10_lcp : ∀ k (hk : k < nx + ny + 1),
    (lpS10 c nx ny base s).mem (base + 8 * (nx + ny + 2) + 1 + k) =
      (lcpArray (lpX' c nx ny base s ++ [nx + ny + 1] ++ lpY' c nx ny base s ++ [nx + ny + 2])
        (lpSA c nx ny base s))[k + 1]'(by
          rw [length_lcpArray, lpSA, memList_length]; omega)
  hpop_lt : ∀ p < nx + ny + 1,
    (lpS10 c nx ny base s).mem (base + 11 * (nx + ny + 2) + p) < nx + ny + 1
  hpop_inj : ∀ p₁ < nx + ny + 1, ∀ p₂ < nx + ny + 1,
    (lpS10 c nx ny base s).mem (base + 11 * (nx + ny + 2) + p₁) =
      (lpS10 c nx ny base s).mem (base + 11 * (nx + ny + 2) + p₂) → p₁ = p₂
  hpop_surj : ∀ k < nx + ny + 1,
    ∃ p < nx + ny + 1, (lpS10 c nx ny base s).mem (base + 11 * (nx + ny + 2) + p) = k
  hlt_left : ∀ k < nx + ny + 1,
    let w := fun j => (lpS10 c nx ny base s).mem (base + 8 * (nx + ny + 2) + 1 + j)
    let lc := (lpS10 c nx ny base s).mem (base + 9 * (nx + ny + 2) + k)
    lc ≤ nx + ny + 1 ∧
    (lc = nx + ny + 1 → lcpTreeL w k = k) ∧
    (lc < nx + ny + 1 →
      (∃ p' < nx + ny + 1, (lpS10 c nx ny base s).mem (base + 11 * (nx + ny + 2) + p') = lc ∧
        ∀ p < nx + ny + 1, (lpS10 c nx ny base s).mem (base + 11 * (nx + ny + 2) + p) = k →
          p' < p) ∧
      lcpTreeL w k = lcpTreeL w lc ∧ lcpTreeR w (nx + ny + 1) lc + 1 = k)
  hlt_right : ∀ p < nx + ny + 1,
    let w := fun j => (lpS10 c nx ny base s).mem (base + 8 * (nx + ny + 2) + 1 + j)
    let k := (lpS10 c nx ny base s).mem (base + 11 * (nx + ny + 2) + p)
    let rc := (lpS10 c nx ny base s).mem (base + 10 * (nx + ny + 2) + k)
    rc ≤ nx + ny + 1 ∧
    (rc = nx + ny + 1 → lcpTreeR w (nx + ny + 1) k = k) ∧
    (rc < nx + ny + 1 →
      (∃ p' < p, (lpS10 c nx ny base s).mem (base + 11 * (nx + ny + 2) + p') = rc) ∧
      lcpTreeL w rc = k + 1 ∧ lcpTreeR w (nx + ny + 1) k = lcpTreeR w (nx + ny + 1) rc)
  hcost : memoryCost (lpalcfBuildTree ((c, nx), (ny, base))) s ≤
    (17 * c + 389) * (nx + ny + 1) + 750

private theorem buildLPalcfStages {c nx ny base : ℕ} {s : Memory.State}
    (hnx : 1 ≤ nx) (hny : 1 ≤ ny) (hbase : 4 + nx + ny ≤ base)
    (hbd : ∀ t < nx + ny, s.mem (4 + t) < (nx + ny + 1) ^ (c + 1)) :
    LPalcfStagesSpec c nx ny base s := by
  let N := nx + ny; let M := N + 2; let m := N + 1
  set x : List ℕ := memList s.mem 4 nx
  set y : List ℕ := memList s.mem (4 + nx) ny
  have hxl : x.length = nx := memList_length _ _ _
  have hyl : y.length = ny := memList_length _ _ _
  let aM1 : ManacherArgs := ⟨nx, 4, base⟩
  have hm1 := manacherProg_spec (a := aM1) (T := x) (s := s) (by dsimp [aM1]; omega) hxl
    (fun i hi => by dsimp [aM1]; exact (memList_getElem _ _ _ _).symm)
  let s1 := lpS1 nx base s
  have hs1_y : ∀ j (hj : j < ny), s1.mem (4 + nx + j) = y[j]'(by omega) := fun j hj => by
    rw [hm1.2.1 _ (by dsimp [aM1]; omega)]; exact (memList_getElem _ _ _ _).symm
  let aM2 : ManacherArgs := ⟨ny, 4 + nx, base + 2 * M⟩
  have hm2 := manacherProg_spec (a := aM2) (T := y) (s := s1)
    (by dsimp [aM2, M, N]; omega) hyl hs1_y
  let s2 := lpS2 nx ny base s
  have hs2_xy : ∀ t < N, s2.mem (4 + t) = s.mem (4 + t) := fun t ht => by
    rw [hm2.2.1 _ (by dsimp [aM2, M, N]; omega), hm1.2.1 _ (by dsimp [aM1]; omega)]
  have hs2_radX : ∀ k ≤ 2 * nx, s2.mem (base + k) = radius x k := fun k hk =>
    (hm2.2.1 _ (by dsimp [aM2, M, N]; omega)).trans (hm1.1 k hk)
  let aComp : CompressArgs := ⟨c + 1, N, 4, base + 4 * M, base + 16 * M⟩
  have hcv : CompressValid aComp s2.mem := by
    refine ⟨by dsimp [aComp, M, N]; omega, by dsimp [aComp, M, N]; omega,
      by dsimp [aComp, M, N]; omega, fun t ht => ?_⟩
    dsimp [aComp] at ht ⊢; rw [hs2_xy t ht]; exact hbd t ht
  have hcomp := compressAlphabetProg_spec hcv
  have hcomp_cost := memoryCost_compressAlphabetProg_le aComp s2
  let s3 := lpS3 c nx ny base s
  have hcp1 := copyRange_spec (src := base + 4 * M) (dst := base + 5 * M) (len := nx)
    (by omega) s3
  have hcp1_cost := memoryCost_copyRange_le (base + 4 * M) (base + 5 * M) nx s3
  let s4 := lpS4 c nx ny base s
  let s5 := lpS5 c nx ny base s
  have hcp2 := copyRange_spec (src := base + 4 * M + nx) (dst := base + 5 * M + nx + 1) (len := ny)
    (by omega) s5
  have hcp2_cost := memoryCost_copyRange_le (base + 4 * M + nx) (base + 5 * M + nx + 1) ny s5
  let s6 := lpS6 c nx ny base s
  let s7 := lpS7 c nx ny base s
  let x' := lpX' c nx ny base s
  let y' := lpY' c nx ny base s
  let T : List ℕ := x' ++ [N + 1] ++ y' ++ [N + 2]
  have hx'l : x'.length = nx := memList_length _ _ _
  have hy'l : y'.length = ny := memList_length _ _ _
  have hTlen : T.length = M := by simp [T, M, N, hx'l, hy'l]; omega
  have hs7_T : memList s7.mem (base + 5 * M) M = T := by
    apply List.ext_getElem?
    intro t
    by_cases ht : t < M
    · rw [List.getElem?_eq_getElem (by rw [memList_length]; exact ht), memList_getElem]
      by_cases h1 : t < nx
      · have hgetT : T[t]? = some (s3.mem (base + 4 * M + t)) := by
          simp only [T, List.append_assoc]
          rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega),
            memList_getElem]
        rw [hgetT]; congr 1; dsimp only [s7, lpS7]
        rw [Function.update_of_ne (by omega), hcp2.2 _ (by omega)]
        dsimp only [s5, lpS5]; rw [Function.update_of_ne (by omega), hcp1.1 t h1]
      · by_cases h2 : t = nx
        · subst t
          have hgetT : T[nx]? = some (N + 1) := by
            simp only [T, List.append_assoc, List.singleton_append]
            rw [List.getElem?_append_right (by omega), show nx - x'.length = 0 by omega,
              List.getElem?_cons_zero]
          rw [hgetT]; congr 1; dsimp only [s7, lpS7]
          rw [Function.update_of_ne (by omega), hcp2.2 _ (by omega)]
          dsimp only [s5, lpS5]; rw [Function.update_self]
        · by_cases h3 : t < nx + 1 + ny
          · have hgetT : T[t]? = some (s3.mem (base + 4 * M + nx + (t - (nx + 1)))) := by
              simp only [T, List.append_assoc, List.singleton_append]
              rw [List.getElem?_append_right (by omega),
                show t - x'.length = (t - (nx + 1)) + 1 by omega,
                List.getElem?_cons_succ, List.getElem?_append_left (by omega),
                List.getElem?_eq_getElem (by omega), memList_getElem]
            rw [hgetT]; congr 1; dsimp only [s7, lpS7]
            rw [Function.update_of_ne (by omega)]
            have hcp2_at := hcp2.1 (t - (nx + 1)) (by omega)
            rw [show base + 5 * M + nx + 1 + (t - (nx + 1)) = base + 5 * M + t by omega] at hcp2_at
            rw [hcp2_at]; dsimp only [s5, lpS5]
            rw [Function.update_of_ne (by omega), hcp1.2 _ (by omega)]
          · have ht_eq : t = nx + 1 + ny := by omega
            subst t
            have hgetT : T[nx + 1 + ny]? = some (N + 2) := by
              simp only [T, List.append_assoc, List.singleton_append]
              rw [List.getElem?_append_right (by omega),
                show nx + 1 + ny - x'.length = ny + 1 by omega,
                List.getElem?_cons_succ, List.getElem?_append_right (by omega),
                show ny - y'.length = 0 by omega, List.getElem?_cons_zero]
            rw [hgetT]; congr 1; dsimp only [s7, lpS7]
            rw [show base + 5 * M + (nx + 1 + ny) = base + 5 * M + nx + 1 + ny by omega,
              Function.update_self]
    · rw [List.getElem?_eq_none (by rw [memList_length]; omega),
        List.getElem?_eq_none (by omega)]
  have hs7_T_at : ∀ t (ht : t < M), s7.mem (base + 5 * M + t) = T[t]'(by omega) := fun t ht => by
    have := congrArg (·[t]?) hs7_T
    rw [List.getElem?_eq_getElem (by rw [memList_length]; exact ht),
      List.getElem?_eq_getElem (by omega), memList_getElem] at this
    exact Option.some.inj this
  have hs7_radX : ∀ k ≤ 2 * nx, s7.mem (base + k) = radius x k := fun k hk => by
    dsimp only [s7, lpS7]; rw [Function.update_of_ne (by omega), hcp2.2 _ (by omega)]
    dsimp only [s5, lpS5]; rw [Function.update_of_ne (by omega), hcp1.2 _ (by omega),
      hcomp.2.2.2.1 _ (by dsimp [aComp, M, N]; omega) (by dsimp [aComp, M, N]; omega),
      hs2_radX k hk]
  have hs7_radY : ∀ k ≤ 2 * ny, s7.mem (base + 2 * M + k) = radius y k := fun k hk => by
    dsimp only [s7, lpS7]; rw [Function.update_of_ne (by omega), hcp2.2 _ (by omega)]
    dsimp only [s5, lpS5]; rw [Function.update_of_ne (by omega), hcp1.2 _ (by omega),
      hcomp.2.2.2.1 _ (by dsimp [aComp, M, N]; omega) (by dsimp [aComp, M, N]; omega), hm2.1 k hk]
  let aDC3 : DC3Args := ⟨base + 5 * M, M, M + 1, base + 6 * M, base + 16 * M⟩
  have hs7_bd : ∀ t < M, 1 ≤ s7.mem (base + 5 * M + t) ∧ s7.mem (base + 5 * M + t) < M + 1 := by
    intro t ht
    by_cases h1 : t < nx
    · dsimp only [s7, lpS7]; rw [Function.update_of_ne (by omega), hcp2.2 _ (by omega)]
      dsimp only [s5, lpS5]; rw [Function.update_of_ne (by omega), hcp1.1 t h1]
      have h := hcomp.1 t (by dsimp [aComp, N]; omega)
      change 1 ≤ s3.mem (base + 4 * M + t) ∧ s3.mem (base + 4 * M + t) ≤ N at h
      omega
    · by_cases h2 : t = nx
      · subst t; dsimp only [s7, lpS7]; rw [Function.update_of_ne (by omega), hcp2.2 _ (by omega)]
        dsimp only [s5, lpS5]; rw [Function.update_self]; omega
      · by_cases h3 : t < nx + 1 + ny
        · dsimp only [s7, lpS7]; rw [Function.update_of_ne (by omega)]
          have hcp2_at := hcp2.1 (t - (nx + 1)) (by omega)
          rw [show base + 5 * M + nx + 1 + (t - (nx + 1)) = base + 5 * M + t by omega] at hcp2_at
          rw [hcp2_at]; dsimp only [s5, lpS5]
          rw [Function.update_of_ne (by omega), hcp1.2 _ (by omega)]
          have h := hcomp.1 (nx + (t - (nx + 1))) (by dsimp [aComp, N]; omega)
          change 1 ≤ s3.mem (base + 4 * M + (nx + (t - (nx + 1)))) ∧
            s3.mem (base + 4 * M + (nx + (t - (nx + 1)))) ≤ N at h
          rw [show base + 4 * M + (nx + (t - (nx + 1))) = base + 4 * M + nx + (t - (nx + 1)) by
            omega] at h
          omega
        · have ht_eq : t = nx + 1 + ny := by omega
          subst t; dsimp only [s7, lpS7]
          rw [show base + 5 * M + (nx + 1 + ny) = base + 5 * M + nx + 1 + ny by omega,
            Function.update_self]; omega
  have hdc3_v : DC3Valid aDC3 s7.mem :=
    ⟨fun t ht => (hs7_bd t ht).1, fun t ht => (hs7_bd t ht).2,
      by dsimp [aDC3, M, N]; omega, by dsimp [aDC3, M, N]; omega,
      by dsimp [aDC3, M, N]; omega⟩
  have hdc3 := dc3Prog_spec hdc3_v
  let s8 := lpS8 c nx ny base s
  let sa := lpSA c nx ny base s
  have hsa : IsSuffixArray T sa := by simpa only [aDC3, hs7_T] using hdc3.1
  have hsa_len : sa.length = M := memList_length _ _ _
  have hs8_T : ∀ t (ht : t < M), s8.mem (base + 5 * M + t) = T[t]'(by omega) := fun t ht =>
    (hdc3.2.1 _ (by dsimp [aDC3, M, N]; omega) (by dsimp [aDC3, M, N]; omega)).trans
      (hs7_T_at t ht)
  have hs8_sa : ∀ r (hr : r < M),
      s8.mem (base + 6 * M + r) = sa[r]'(by rw [hsa_len]; exact hr) :=
    fun r hr => (memList_getElem _ _ _ _).symm
  let aKas : KasaiArgs := ⟨M, base + 5 * M, base + 6 * M, base + 7 * M, base + 8 * M⟩
  have hk_disj : KasaiDisj aKas :=
    ⟨by dsimp [aKas, M, N]; omega, by dsimp [aKas, M, N]; omega, by dsimp [aKas, M, N]; omega,
     by dsimp [aKas, M, N]; omega, by dsimp [aKas, M, N]; omega⟩
  have hkas := kasaiProg_spec (a := aKas) hk_disj hTlen hsa hs8_T hs8_sa
  let s9 := lpS9 c nx ny base s
  let aLT : LCPTreeArgs :=
    ⟨base + 8 * M + 1, m, base + 9 * M, base + 10 * M, base + 11 * M, base + 16 * M⟩
  have hlt_v : LCPTreeValid aLT :=
    ⟨by dsimp [aLT, M, m, N]; omega, by dsimp [aLT, M, m, N]; omega,
     by dsimp [aLT, M, m, N]; omega, by dsimp [aLT, M, m, N]; omega,
     by dsimp [aLT, M, m, N]; omega, by dsimp [aLT, M, m, N]; omega,
     by dsimp [aLT, M, m, N]; omega, by dsimp [aLT, M, m, N]; omega,
     by dsimp [aLT, M, m, N]; omega, by dsimp [aLT, M, m, N]; omega⟩
  obtain ⟨_, _, hpop_lt, hpop_inj, hpop_surj, hlt_left, hlt_right, hlt_pres, hlt_fr, hlt_cost⟩ :=
    lcpTreeProg_spec (a := aLT) (s := s9) hlt_v
  let s10 := lpS10 c nx ny base s
  have hs10_w : ∀ j < m, s10.mem (base + 8 * M + 1 + j) = s9.mem (base + 8 * M + 1 + j) :=
    fun j hj => hlt_pres _ (by dsimp [aLT, M, m, N]; omega) (by dsimp [aLT, M, m, N]; omega)
      (by dsimp [aLT, M, m, N]; omega) (by dsimp [aLT, M, m, N]; omega)
  have hL_s10 : ∀ k < m,
      lcpTreeL (fun j => s10.mem (base + 8 * M + 1 + j)) k =
        lcpTreeL (fun j => s9.mem (base + 8 * M + 1 + j)) k := fun k hk =>
    lcpTreeL_eq_of_bounds (w := fun j => s10.mem (base + 8 * M + 1 + j))
      (lcpTreeL_le (fun j => s9.mem (base + 8 * M + 1 + j)) k)
      (fun j hj1 hj2 => by
        rw [hs10_w k hk, hs10_w j (by omega)]
        exact lcpTreeL_spec_lt (w := fun j => s9.mem (base + 8 * M + 1 + j)) hj1 hj2)
      (fun hpos => by
        rw [hs10_w k hk, hs10_w (lcpTreeL (fun j => s9.mem (base + 8 * M + 1 + j)) k - 1)
          (by have := lcpTreeL_le (fun j => s9.mem (base + 8 * M + 1 + j)) k; omega)]
        exact lcpTreeL_spec_pred (w := fun j => s9.mem (base + 8 * M + 1 + j)) hpos)
  have hR_s10 : ∀ k < m,
      lcpTreeR (fun j => s10.mem (base + 8 * M + 1 + j)) m k =
        lcpTreeR (fun j => s9.mem (base + 8 * M + 1 + j)) m k := fun k hk =>
    lcpTreeR_eq_of_bounds (w := fun j => s10.mem (base + 8 * M + 1 + j))
      (le_lcpTreeR (fun j => s9.mem (base + 8 * M + 1 + j)) m k)
      (lcpTreeR_lt (w := fun j => s9.mem (base + 8 * M + 1 + j)) hk)
      (fun j hj1 hj2 => by
        rw [hs10_w k hk, hs10_w j
          (by have := lcpTreeR_lt (w := fun j => s9.mem (base + 8 * M + 1 + j)) hk; omega)]
        exact lcpTreeR_spec_le (w := fun j => s9.mem (base + 8 * M + 1 + j)) hj1 hj2)
      (fun hsucc => by
        rw [hs10_w k hk, hs10_w _ hsucc]
        exact lcpTreeR_spec_succ (w := fun j => s9.mem (base + 8 * M + 1 + j)) hk hsucc)
  have hfr1 : s1.frontier = s.frontier := hm1.2.2.1
  have hfr2 : s2.frontier = s.frontier := hm2.2.2.1.trans hfr1
  have hfr3 : s3.frontier = s.frontier := hcomp.2.2.2.2.trans hfr2
  have hfr4 : s4.frontier = s.frontier := (frontier_copyRange _ _ _ s3).trans hfr3
  have hfr6 : s6.frontier = s.frontier := (frontier_copyRange _ _ _ s5).trans hfr4
  have hfr8 : s8.frontier = s.frontier := hdc3.2.2.1.trans hfr6
  have hfr9 : s9.frontier = s.frontier := hkas.2.2.2.1.trans hfr8
  have hfr10 : s10.frontier = s.frontier := hlt_fr.trans hfr9
  refine ⟨hfr1, hfr2, hfr3, hfr4, hfr6, hfr8, hfr9, hfr10,
    hcv, hdc3_v, hk_disj, hlt_v, hx'l, hy'l, hsa, hs8_T, hs8_sa,
    ?_, ?_, ?_, ?_, ?_, hpop_lt, hpop_inj, hpop_surj, ?_, ?_, ?_⟩
  · intro i hi j hj
    dsimp only [lpX', lpY']
    rw [memList_getElem, memList_getElem,
      show base + 4 * M + nx + j = base + 4 * M + (nx + j) by omega]
    have hce := hcomp.2.2.1 i (by dsimp [aComp, N]; omega) (nx + j) (by dsimp [aComp, N]; omega)
    dsimp [aComp] at hce
    rw [hce, hs2_xy i (by omega), hs2_xy (nx + j) (by omega)]
    have hx_i : x[i]! = s.mem (4 + i) := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        memList_getElem]
    have hy_j : y[j]! = s.mem (4 + (nx + j)) := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        memList_getElem, Nat.add_assoc]
    exact by rw [hx_i, hy_j]
  · intro k hk
    rw [hlt_pres _ (by dsimp [aLT, M, m, N]; omega) (by dsimp [aLT, M, m, N]; omega)
        (by dsimp [aLT, M, m, N]; omega) (by dsimp [aLT, M, m, N]; omega),
      hkas.2.2.1 _ (by dsimp [aKas, M, N]; omega) (by dsimp [aKas, M, N]; omega),
      hdc3.2.1 _ (by dsimp [aDC3, M, N]; omega) (by dsimp [aDC3, M, N]; omega),
      hs7_radX k hk]
  · intro k hk
    rw [hlt_pres _ (by dsimp [aLT, M, m, N]; omega) (by dsimp [aLT, M, m, N]; omega)
        (by dsimp [aLT, M, m, N]; omega) (by dsimp [aLT, M, m, N]; omega),
      hkas.2.2.1 _ (by dsimp [aKas, M, N]; omega) (by dsimp [aKas, M, N]; omega),
      hdc3.2.1 _ (by dsimp [aDC3, M, N]; omega) (by dsimp [aDC3, M, N]; omega),
      hs7_radY k hk]
  · intro r hr
    rw [hlt_pres _ (by dsimp [aLT, M, m, N]; omega) (by dsimp [aLT, M, m, N]; omega)
        (by dsimp [aLT, M, m, N]; omega) (by dsimp [aLT, M, m, N]; omega),
      hkas.2.2.1 _ (by dsimp [aKas, M, N]; omega) (by dsimp [aKas, M, N]; omega), hs8_sa r hr]
  · intro k hk
    rw [hs10_w k hk, show base + 8 * M + 1 + k = base + 8 * M + (k + 1) by omega]
    exact hkas.2.1 (k + 1) (by dsimp [aKas, M, m, N]; omega)
  · intro k hk
    obtain ⟨h1, h2, h3⟩ := hlt_left k hk
    refine ⟨h1, fun heq => (hL_s10 k hk).trans (h2 heq), fun hlt => ?_⟩
    obtain ⟨hp, hL, hR⟩ := h3 hlt
    exact ⟨hp, by rw [hL_s10 k hk, hL_s10 _ hlt]; exact hL,
      by rw [hR_s10 _ hlt]; exact hR⟩
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := hlt_right p hp
    have hk_lt := hpop_lt p hp
    refine ⟨h1, fun heq => (hR_s10 _ hk_lt).trans (h2 heq), fun hlt => ?_⟩
    obtain ⟨hp', hL, hR⟩ := h3 hlt
    exact ⟨hp', by rw [hL_s10 _ hlt]; exact hL,
      by rw [hR_s10 _ hk_lt, hR_s10 _ hlt]; exact hR⟩
  · unfold lpalcfBuildTree; dsimp only
    rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind',
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_pure]
    have hsum :
        memoryCost (manacherProg aM1) s +
          (memoryCost (manacherProg aM2) s1 +
            (memoryCost (compressAlphabetProg aComp) s2 +
              (memoryCost (copyRange ((base + 4 * M, base + 5 * M), nx)) s3 +
                (1 + (memoryCost (copyRange ((base + 4 * M + nx, base + 5 * M + nx + 1), ny)) s5 +
                  (1 + (memoryCost (dc3Prog aDC3) s7 +
                    (memoryCost (kasaiProg aKas) s8 +
                      (memoryCost (lcpTreeProg aLT) s9 + 0))))))))) ≤
        (15 * aM1.n + 1) + ((15 * aM2.n + 1) + ((17 * aComp.c + 6) * (aComp.n + 1) +
          (2 * nx + (1 + (2 * ny + (1 + ((300 * aDC3.n + 12 * aDC3.K + 17) +
            (14 * aKas.n + (10 * aLT.m + 0))))))))) :=
      Nat.add_le_add hm1.2.2.2 (Nat.add_le_add hm2.2.2.2 (Nat.add_le_add hcomp_cost
        (Nat.add_le_add hcp1_cost (Nat.add_le_add le_rfl (Nat.add_le_add hcp2_cost
          (Nat.add_le_add le_rfl (Nat.add_le_add hdc3.2.2.2 (Nat.add_le_add hkas.2.2.2.2
            (Nat.add_le_add hlt_cost le_rfl)))))))))
    refine le_trans hsum ?_
    dsimp only [aM1, aM2, aComp, aDC3, aKas, aLT, M, m, N]
    have hcomp_eq : (17 * (c + 1) + 6) * (nx + ny + 1) = (17 * c + 23) * (nx + ny + 1) := by ring
    have htot_eq : (17 * c + 389) * (nx + ny + 1) =
        (17 * c + 23) * (nx + ny + 1) + 366 * (nx + ny + 1) := by ring
    rw [hcomp_eq, htot_eq]; omega

private theorem lpalcfBuildTree_realizes :
    Realizes .exact lpalcfBuildTree (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w p s =>
        let c := p.1.1; let nx := p.1.2; let ny := p.2.1; let base := p.2.2
        let N := nx + ny; let M := N + 2
        1 ≤ nx ∧ 1 ≤ ny ∧ 4 + N ≤ base ∧
        (∀ t < N, s.mem (4 + t) < (N + 1) ^ (c + 1)) ∧
        Fits w (base + 32 * M + 5) ∧ Fits w (c + 2))
      (fun p _ => 13 * (p.1.2 + p.2.1) + p.1.1 + 24) := by
  unfold lpalcfBuildTree
  realize [manacherProg_realizes, compressAlphabetProg_realizes, copyRange_realizes,
    dc3Prog_realizes, kasaiProg_realizes, lcpTreeProg_realizes]
  all_goals
    obtain ⟨hnx, hny, hbase, hbd, hfit, hfc⟩ := h
    let c := d.1.1; let nx := d.1.2; let ny := d.2.1; let base := d.2.2
    let N := nx + ny; let M := N + 2
    have hdc3_ws : dc3WsSize (d.1.2 + d.2.1 + 2) (d.1.2 + d.2.1 + 2 + 1) =
        15 * (d.1.2 + d.2.1 + 2) + (d.1.2 + d.2.1 + 2 + 1) + 4 := rfl
    have hfit_sub : ∀ k, k ≤ base + 32 * M + 5 → Fits w k := fun k hk => hfit.of_le hk
    try first
      | exact hfit_sub _ (by omega)
      | exact hfc.of_le (by omega)
      | omega
  all_goals
    have st := buildLPalcfStages (c := c) (nx := nx) (ny := ny) (base := base) (s := s)
      hnx hny (by omega) hbd
    first
      | exact st.hcv
      | exact st.hdc3_v
      | exact st.hk_disj
      | exact ⟨lpX' c nx ny base s ++ [N + 1] ++ lpY' c nx ny base s ++ [N + 2],
          lpSA c nx ny base s, by simp [st.hx'l, st.hy'l]; omega, st.hsa, st.hs8_T, st.hs8_sa⟩
      | exact st.hlt_v

private theorem validHistory_lpalcfBuildTree {w c nx ny base : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hnx : 1 ≤ nx) (hny : 1 ≤ ny) (hbase : 4 + nx + ny ≤ base)
    (hfr : base + (32 * (nx + ny + 2) + 5) ≤ s.frontier)
    (hbd : ∀ t < nx + ny, s.mem (4 + t) < (nx + ny + 1) ^ (c + 1)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (lpalcfBuildTree ((c, nx), (ny, base)))) := by
  let N := nx + ny; let M := N + 2; let m := N + 1
  have hdc3_ws : dc3WsSize (nx + ny + 2) (nx + ny + 3) =
      15 * (nx + ny + 2) + (nx + ny + 3) + 4 := rfl
  have st := buildLPalcfStages (c := c) (nx := nx) (ny := ny) (base := base) (s := s)
    hnx hny hbase hbd
  have hfit : Fits w (base + 32 * M + 5) := hwf.frontier_fits.of_le (by omega)
  unfold lpalcfBuildTree; dsimp only
  have hv1 := validHistory_manacherProg (a := ⟨nx, 4, base⟩) hwf (by dsimp only; omega)
    (by dsimp only; omega)
  refine validHistory_bind_step hv1 ?_
  have hwf1 : Memory.WellFormed w (lpS1 nx base s) := wellFormed_clientState hwf hv1
  have hv2 := validHistory_manacherProg (a := ⟨ny, 4 + nx, base + 2 * M⟩) hwf1
    (by dsimp only; rw [st.hfr1]; omega) (by dsimp only; rw [st.hfr1]; omega)
  refine validHistory_bind_step hv2 ?_
  have hwf2 : Memory.WellFormed w (lpS2 nx ny base s) := wellFormed_clientState hwf1 hv2
  have hv3 := validHistory_compressAlphabetProg hwf2 st.hcv
    (by dsimp only; rw [st.hfr2]; omega) (by dsimp only; rw [st.hfr2]; omega)
    (by dsimp only; rw [st.hfr2]; omega)
  refine validHistory_bind_step hv3 ?_
  have hwf3 : Memory.WellFormed w (lpS3 c nx ny base s) := wellFormed_clientState hwf2 hv3
  have hv4 := validHistory_copyRange (src := base + 4 * M) (dst := base + 5 * M) (len := nx)
    hwf3 (by rw [st.hfr3]; omega) (by rw [st.hfr3]; omega)
  refine validHistory_bind_step hv4 ?_
  have hwf4 : Memory.WellFormed w (lpS4 c nx ny base s) := wellFormed_clientState hwf3 hv4
  refine validHistory_write_bind (by rw [st.hfr4]; omega) (hfit.of_le (by omega)) ?_
  have hwf5 : Memory.WellFormed w (lpS5 c nx ny base s) := by
    refine ⟨hwf4.frontier_fits, fun addr => ?_⟩
    simp only [Function.update_apply]
    split_ifs
    · exact hfit.of_le (by dsimp only [M, N]; omega)
    · exact hwf4.mem_fits addr
  have hfr5 : (lpS5 c nx ny base s).frontier = s.frontier := st.hfr4
  have hv5 := validHistory_copyRange (src := base + 4 * M + nx) (dst := base + 5 * M + nx + 1)
    (len := ny) hwf5 (by rw [hfr5]; omega) (by rw [hfr5]; omega)
  refine validHistory_bind_step hv5 ?_
  have hwf6 : Memory.WellFormed w (lpS6 c nx ny base s) := wellFormed_clientState hwf5 hv5
  refine validHistory_write_bind (by rw [st.hfr6]; omega) (hfit.of_le (by omega)) ?_
  have hwf7 : Memory.WellFormed w (lpS7 c nx ny base s) := by
    refine ⟨hwf6.frontier_fits, fun addr => ?_⟩
    simp only [Function.update_apply]
    split_ifs
    · exact hfit.of_le (by dsimp only [M, N]; omega)
    · exact hwf6.mem_fits addr
  have hfr7 : (lpS7 c nx ny base s).frontier = s.frontier := st.hfr6
  have hv6 := validHistory_dc3Prog hwf7 st.hdc3_v (by dsimp only; rw [hfr7]; omega)
    (by dsimp only; rw [hfr7]; omega) (by dsimp only; rw [hfr7]; omega)
  refine validHistory_bind_step hv6 ?_
  have hwf8 : Memory.WellFormed w (lpS8 c nx ny base s) := wellFormed_clientState hwf7 hv6
  have hv7 := validHistory_kasaiProg hwf8 st.hk_disj
    (T := lpX' c nx ny base s ++ [N + 1] ++ lpY' c nx ny base s ++ [N + 2])
    (sa := lpSA c nx ny base s)
    (by simp [st.hx'l, st.hy'l]; omega) st.hsa st.hs8_sa
    (by dsimp only; rw [st.hfr8]; omega) (by dsimp only; rw [st.hfr8]; omega)
    (by dsimp only; rw [st.hfr8]; omega) (by dsimp only; rw [st.hfr8]; omega)
  refine validHistory_bind_step hv7 ?_
  have hwf9 : Memory.WellFormed w (lpS9 c nx ny base s) := wellFormed_clientState hwf8 hv7
  have hv8 := validHistory_lcpTreeProg hwf9 st.hlt_v (by dsimp only; rw [st.hfr9]; omega)
    (by dsimp only; rw [st.hfr9]; omega) (by dsimp only; rw [st.hfr9]; omega)
    (by dsimp only; rw [st.hfr9]; omega) (by dsimp only; rw [st.hfr9]; omega)
  exact validHistory_bind_step hv8 (validHistory_pure _ _ _)

/-! ## Top-level specification, realization, admissibility, and Theorem 3 -/

/-- Full functional specification and linear cost bound of `lpalcfProg` on
`Memory.State.init (lpalcfInput c x y)`. -/
theorem lpalcfProg_spec {c : ℕ} {x y : List ℕ}
    (hx_bd : ∀ a ∈ x, 1 ≤ a ∧ a ≤ (x.length + y.length) ^ c)
    (hy_bd : ∀ a ∈ y, 1 ≤ a ∧ a ≤ (x.length + y.length) ^ c) :
    let s0 := Memory.State.init (lpalcfInput c x y)
    (Memory.spec 0).clientResult s0 (lpalcfProg (c, x.length, y.length)) = lpalcf x y ∧
    memoryCost (lpalcfProg (c, x.length, y.length)) s0 ≤
      (17 * c + 405) * (x.length + y.length + 1) + 751 := by
  intro s0
  unfold lpalcfProg; dsimp only
  by_cases hnx : x.length = 0
  · rw [ite_eq_left hnx, clientResult_pure, memoryCost_pure]
    have hx0 : x = [] := List.eq_nil_of_length_eq_zero hnx
    subst hx0
    refine ⟨?_, by omega⟩
    obtain ⟨w, hwlen, hwx, _, _⟩ := exists_lpalcf ([] : List ℕ) y
    have hle := hwx.length_le; simp only [List.length_nil] at hle; omega
  · rw [ite_eq_right hnx]
    by_cases hny : y.length = 0
    · rw [ite_eq_left hny, clientResult_pure, memoryCost_pure]
      have hy0 : y = [] := List.eq_nil_of_length_eq_zero hny
      subst hy0
      refine ⟨?_, by omega⟩
      obtain ⟨w, hwlen, _, hwy, _⟩ := exists_lpalcf x ([] : List ℕ)
      have hle := hwy.length_le; simp only [List.length_nil] at hle; omega
    · rw [ite_eq_right hny]
      let nx := x.length; let ny := y.length; let N := nx + ny; let M := N + 2
      have hfr0 : s0.frontier = 4 + N := by
        simp [s0, Memory.State.init, lpalcfInput, N, nx, ny]; omega
      let base := s0.frontier
      let sA : Memory.State := ⟨s0.mem, base + (32 * M + 5)⟩
      have hbd : ∀ t < N, sA.mem (4 + t) < (N + 1) ^ (c + 1) := fun t ht => by
        change s0.mem (4 + t) < _
        rw [lpalcf_state_mem_xy ht]
        rcases List.mem_append.mp (List.getElem_mem _) with hmx | hmy
        · exact lt_of_le_of_lt (hx_bd _ hmx).2 (pow_lt_succ_pow_succ (by omega))
        · exact lt_of_le_of_lt (hy_bd _ hmy).2 (pow_lt_succ_pow_succ (by omega))
      have st := buildLPalcfStages (c := c) (nx := nx) (ny := ny) (base := base) (s := sA)
        (by omega) (by omega) (by omega) hbd
      have hx_memList : memList sA.mem 4 nx = x :=
        List.ext_getElem (memList_length _ _ _) fun i hi _ => by
          rw [memList_getElem]; exact lpalcf_state_mem_x (by rw [memList_length] at hi; exact hi)
      have hy_memList : memList sA.mem (4 + nx) ny = y :=
        List.ext_getElem (memList_length _ _ _) fun j hj _ => by
          rw [memList_getElem]; exact lpalcf_state_mem_y (by rw [memList_length] at hj; exact hj)
      have hdp := palDpLoop_spec (s := lpS10 c nx ny base sA) (x := x) (y := y)
        (x' := lpX' c nx ny base sA) (y' := lpY' c nx ny base sA) (sa := lpSA c nx ny base sA)
        rfl rfl st.hx'l st.hy'l
        (by simpa only [hx_memList, hy_memList] using st.hchar_iff)
        st.hsa
        (by simpa only [hx_memList] using st.hs10_radX)
        (by simpa only [hy_memList] using st.hs10_radY)
        st.hs10_sa st.hs10_lcp st.hpop_lt st.hpop_inj st.hpop_surj st.hlt_left st.hlt_right
      refine ⟨?_, ?_⟩
      · rw [clientResult_bind, clientResult_allocDirty, clientState_allocDirty,
          clientResult_bind, clientState_lpalcfBuildTree,
          clientResult_bind, clientResult_bind, clientResult_progOddLen, clientState_progOddLen,
          clientResult_progMax, hdp.1, hdp.2.1,
          lpalcf_eq_max_odd_even, lpalcfOdd_eq_two_mul_maxCrossLcp_sub_one,
          lpalcfEven_eq_two_mul_maxCrossLcp]
      · rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty,
          clientState_allocDirty, memoryCost_bind', clientState_lpalcfBuildTree,
          memoryCost_bind', memoryCost_bind', memoryCost_progOddLen, clientState_progOddLen,
          memoryCost_progMax]
        have hc1 := st.hcost
        have hc2 := hdp.2.2
        have hsum : (17 * c + 405) * (N + 1) = (17 * c + 389) * (N + 1) + 16 * (N + 1) := by ring
        dsimp only [sA, base, M, N, nx, ny] at hsum hc1 hc2 ⊢
        omega

/-- Exact Word-RAM realization of `lpalcfProg` with linear local control work. -/
theorem lpalcfProg_realizes :
    Realizes .exact lpalcfProg (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let c := d.1; let nx := d.2.1; let ny := d.2.2
        let N := nx + ny; let M := N + 2
        1 ≤ nx → 1 ≤ ny →
          4 + N ≤ s.frontier ∧
          (∀ t < N, s.mem (4 + t) < (N + 1) ^ (c + 1)) ∧
          Fits w (s.frontier + (32 * M + 5)) ∧ Fits w (c + 2))
      (fun d _ => 14 * (d.2.1 + d.2.2) + d.1 + 25) := by
  unfold lpalcfProg
  realize [lpalcfBuildTree_realizes, palDpLoop_realizes, progOddLen_realizes, progMax_realizes]
  all_goals try first | (split_ifs <;> omega) | omega
  all_goals
    obtain ⟨hfr, hbd, hfit, hfc⟩ := h (by omega) (by omega)
    let c := d.1; let nx := d.2.1; let ny := d.2.2
    let N := nx + ny; let M := N + 2; let base := s.frontier
    let sA : Memory.State := ⟨s.mem, base + (32 * M + 5)⟩
    try rw [clientState_lpalcfBuildTree]
    try first
      | exact hfc.of_le (by omega)
      | exact hbd
      | omega
  all_goals
    have st := buildLPalcfStages (c := c) (nx := nx) (ny := ny) (base := base) (s := sA)
      (by omega) (by omega) (by omega) hbd
    have hradX_bd : ∀ i < nx, (lpS10 c nx ny base sA).mem (base + (2 * i + 1)) ≤ nx :=
      fun i hi => by
        rw [st.hs10_radX (2 * i + 1) (by omega)]
        have := add_radius_le_length (memList sA.mem 4 nx) (c := 2 * i + 1)
          (by rw [memList_length]; omega)
        rw [memList_length] at this; omega
    have hradY_bd : ∀ j < ny,
        (lpS10 c nx ny base sA).mem (base + 2 * M + (2 * j + 1)) ≤ ny := fun j hj => by
      rw [st.hs10_radY (2 * j + 1) (by omega)]
      have := add_radius_le_length (memList sA.mem (4 + nx) ny) (c := 2 * j + 1)
        (by rw [memList_length]; omega)
      rw [memList_length] at this; omega
    have hlcp_bd : ∀ k < N + 1, (lpS10 c nx ny base sA).mem (base + 8 * M + 1 + k) ≤ M :=
      fun k hk => by
        rw [st.hs10_lcp k hk]
        rw [getElem_lcpArray_of_pos _ _
          (by rw [length_lcpArray, st.hsa.length_eq]; simp [st.hx'l, st.hy'l]; omega)
          (Nat.succ_pos k)]
        exact le_trans (List.lcpLen_le_length_left _ _)
          (by rw [List.length_drop]; simp [st.hx'l, st.hy'l]; omega)
    have hdp_bd := palDpLoop_res_le (s := lpS10 c nx ny base sA) st.hpop_lt hlcp_bd
    first
      | exact st.hpop_lt
      | exact hradX_bd
      | exact hradY_bd
      | exact hfit.of_le (by dsimp only [c, nx, ny, N, M, base, sA] at hdp_bd ⊢; omega)

/-- Admissibility of `lpalcfProg` on `Memory.State.init (lpalcfInput c x y)`. -/
theorem validHistory_lpalcfProg {w c : ℕ} {x y : List ℕ}
    (hx_bd : ∀ a ∈ x, 1 ≤ a ∧ a ≤ (x.length + y.length) ^ c)
    (hy_bd : ∀ a ∈ y, 1 ≤ a ∧ a ≤ (x.length + y.length) ^ c)
    (hin : InputFits w (lpalcfInput c x y))
    (hfit : Fits w (33 * (x.length + y.length) + 74)) :
    let s0 := Memory.State.init (lpalcfInput c x y)
    (Memory.spec w).ValidHistory s0
      ((Memory.spec w).clientHistory s0 (lpalcfProg (c, x.length, y.length))) := by
  intro s0
  have hfr0 : s0.frontier = 4 + x.length + y.length := by
    simp [s0, Memory.State.init, lpalcfInput]; omega
  have hwf0 : Memory.WellFormed w s0 :=
    Memory.wellFormed_init hin (hfit.of_le (by simp [lpalcfInput]; omega))
  unfold lpalcfProg; dsimp only
  refine validHistory_ite (fun _ => validHistory_pure _ _ _) fun hnx =>
    validHistory_ite (fun _ => validHistory_pure _ _ _) fun hny => ?_
  let nx := x.length; let ny := y.length; let N := nx + ny; let M := N + 2
  let base := s0.frontier
  have halloc : (Memory.spec w).ValidHistory s0
      ((Memory.spec w).clientHistory s0 (Memory.allocDirty (32 * M + 5))) := by
    simpa [StateTransitionSpec.clientHistory, Memory.spec, Memory.valid] using
      hfit.of_le (by dsimp only [base, M, N, nx, ny]; omega)
  refine validHistory_bind_step halloc ?_
  rw [clientResult_allocDirty, clientState_allocDirty]
  let sA : Memory.State := ⟨s0.mem, base + (32 * M + 5)⟩
  have hwfA : Memory.WellFormed w sA :=
    ⟨hfit.of_le (by dsimp only [sA, base, M, N, nx, ny]; omega), hwf0.mem_fits⟩
  have hbd : ∀ t < N, sA.mem (4 + t) < (N + 1) ^ (c + 1) := fun t ht => by
    change s0.mem (4 + t) < _
    rw [lpalcf_state_mem_xy ht]
    rcases List.mem_append.mp (List.getElem_mem _) with hmx | hmy
    · exact lt_of_le_of_lt (hx_bd _ hmx).2 (pow_lt_succ_pow_succ (by omega))
    · exact lt_of_le_of_lt (hy_bd _ hmy).2 (pow_lt_succ_pow_succ (by omega))
  have st := buildLPalcfStages (c := c) (nx := nx) (ny := ny) (base := base) (s := sA)
    (by omega) (by omega) (by dsimp only [base, nx, ny]; omega) hbd
  have hv_tree := validHistory_lpalcfBuildTree (base := base) hwfA (by omega) (by omega)
    (by dsimp only [base, nx, ny]; omega)
    (by dsimp only [sA, base, M, N, nx, ny]; omega) hbd
  refine validHistory_bind_step hv_tree ?_
  have hwf10 := wellFormed_clientState hwfA hv_tree
  rw [clientState_lpalcfBuildTree] at hwf10 ⊢
  have hradX_bd : ∀ i < nx, (lpS10 c nx ny base sA).mem (base + (2 * i + 1)) ≤ nx :=
    fun i hi => by
      rw [st.hs10_radX (2 * i + 1) (by omega)]
      have := add_radius_le_length (memList sA.mem 4 nx) (c := 2 * i + 1)
        (by rw [memList_length]; omega)
      rw [memList_length] at this; omega
  have hradY_bd : ∀ j < ny,
      (lpS10 c nx ny base sA).mem (base + 2 * M + (2 * j + 1)) ≤ ny := fun j hj => by
    rw [st.hs10_radY (2 * j + 1) (by omega)]
    have := add_radius_le_length (memList sA.mem (4 + nx) ny) (c := 2 * j + 1)
      (by rw [memList_length]; omega)
    rw [memList_length] at this; omega
  have hv_dp := validHistory_palDpLoop hwf10 st.hfr10 st.hpop_lt hradX_bd hradY_bd
  refine validHistory_bind_step hv_dp ?_
  exact validHistory_bind_step (validHistory_progOddLen w _ _) (validHistory_progMax w _ _ _)

/-- **Theorem 3 (`main.tex:347-363`)**: there is a single uniform, width-blind standard-basis
Word-RAM program (`Program .standard r`, `¬prog.ReadsWidth`) that, given any two strings `x` and
`y` over a polynomial alphabet `{1, …, (|x| + |y|) ^ c}` encoded as
`lpalcfInput c x y = [c, |x|, |y|] ++ x ++ y`, halts with `lpalcf x y` in
`O((c + 1) * (|x| + |y| + 1))` steps (`O(|x| + |y|)` for any fixed exponent `c`). -/
theorem theorem_lpalcf :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧
      ∀ (w c : ℕ) (x y : List ℕ),
        (∀ a ∈ x, 1 ≤ a ∧ a ≤ (x.length + y.length) ^ c) →
        (∀ a ∈ y, 1 ≤ a ∧ a ≤ (x.length + y.length) ^ c) →
        InputFits w (lpalcfInput c x y) →
        Fits w (33 * (x.length + y.length) + 74) →
        Fits w (c + 2) →
        ∃ t, Executes w prog (State.init (lpalcfInput c x y)) (lpalcf x y) t ∧
          t ≤ C * (c + 1) * (x.length + y.length + 1) := by
  obtain ⟨r, C, pc, prog, hnw, _, _, hexec⟩ :=
    lpalcfProg_realizes.exists_standard_basis_init_program_state_from_words (0 : Fin 1)
  refine ⟨r, 1200 * (C + 1), prog, hnw, fun w c x y hx hy hin hfit hfc => ?_⟩
  set words := lpalcfInput c x y
  have hlayout : ∀ j : Fin 3,
      words.getD j.val 0 = WordEncoding.encode (c, x.length, y.length) j := by
    intro j; fin_cases j <;> rfl
  have hlen : 3 ≤ words.length := by simp [words, lpalcfInput]
  have hfw_len : Fits w (words.length + 1) := hfit.of_le (by simp [words, lpalcfInput]; omega)
  have hsafe :
      1 ≤ x.length → 1 ≤ y.length →
        4 + (x.length + y.length) ≤ (Memory.State.init words).frontier ∧
        (∀ t < x.length + y.length,
          (Memory.State.init words).mem (4 + t) < (x.length + y.length + 1) ^ (c + 1)) ∧
        Fits w ((Memory.State.init words).frontier + (32 * (x.length + y.length + 2) + 5)) ∧
        Fits w (c + 2) := by
    intro hnx hny
    have hfr : (Memory.State.init words).frontier = 4 + x.length + y.length := by
      simp [Memory.State.init, words, lpalcfInput]; omega
    refine ⟨by omega, fun t ht => ?_, hfit.of_le (by omega), hfc⟩
    rw [lpalcf_state_mem_xy ht]
    rcases List.mem_append.mp (List.getElem_mem _) with hmx | hmy
    · exact lt_of_le_of_lt (hx _ hmx).2 (pow_lt_succ_pow_succ (by omega))
    · exact lt_of_le_of_lt (hy _ hmy).2 (pow_lt_succ_pow_succ (by omega))
  have hv := validHistory_lpalcfProg hx hy hin hfit
  obtain ⟨y_fin, steps, hrun, hhalt, _, _, hsteps⟩ :=
    hexec w (c, x.length, y.length) words hlayout hlen hfw_len hin hsafe hv
  have ⟨hres, hmc⟩ := lpalcfProg_spec hx hy
  rw [clientResult_width, hres] at hhalt
  change step w prog ⟨pc, y_fin⟩ = .halt (lpalcf x y) at hhalt
  refine ⟨steps + 1, ⟨⟨pc, y_fin⟩, steps, hrun, hhalt, rfl⟩, ?_⟩
  dsimp only at hsteps
  rw [show words = lpalcfInput c x y from rfl] at hsteps
  have hlin : memoryCost (lpalcfProg (c, x.length, y.length))
      (Memory.State.init (lpalcfInput c x y)) +
      (14 * (x.length + y.length) + c + 25) + 1 ≤
      1199 * (c + 1) * (x.length + y.length + 1) := by nlinarith
  have hmul : C * (memoryCost (lpalcfProg (c, x.length, y.length))
      (Memory.State.init (lpalcfInput c x y)) +
      (14 * (x.length + y.length) + c + 25) + 1) ≤
      C * (1199 * (c + 1) * (x.length + y.length + 1)) := Nat.mul_le_mul_left C hlin
  have hpos : 1 ≤ (c + 1) * (x.length + y.length + 1) :=
    Nat.mul_pos (Nat.succ_pos c) (Nat.succ_pos _)
  have hbound : C * (1199 * (c + 1) * (x.length + y.length + 1)) + 1 ≤
      1200 * (C + 1) * (c + 1) * (x.length + y.length + 1) := by
    have hsplit : 1200 * (C + 1) * (c + 1) * (x.length + y.length + 1) =
        C * (1199 * (c + 1) * (x.length + y.length + 1)) +
        (C + 1200) * ((c + 1) * (x.length + y.length + 1)) := by ring
    have : 1 ≤ (C + 1200) * ((c + 1) * (x.length + y.length + 1)) :=
      Nat.mul_pos (by omega) hpos
    omega
  omega

/-- Fixed-exponent `O(|x| + |y|)` specialization of Theorem 3 (`main.tex:347-349`): for any fixed
alphabet exponent `c`, algorithm `lPalcf` runs in `O(|x| + |y| + 1)` Word-RAM steps. -/
theorem theorem_lpalcf_fixed_exp (c : ℕ) :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧
      ∀ (w : ℕ) (x y : List ℕ),
        (∀ a ∈ x, 1 ≤ a ∧ a ≤ (x.length + y.length) ^ c) →
        (∀ a ∈ y, 1 ≤ a ∧ a ≤ (x.length + y.length) ^ c) →
        InputFits w (lpalcfInput c x y) →
        Fits w (33 * (x.length + y.length) + 74) →
        Fits w (c + 2) →
        ∃ t, Executes w prog (State.init (lpalcfInput c x y)) (lpalcf x y) t ∧
          t ≤ C * (x.length + y.length + 1) := by
  obtain ⟨r, C, prog, hnw, h⟩ := theorem_lpalcf
  exact ⟨r, C * (c + 1), prog, hnw, fun w x y hx hy hin hfit hfc => h w c x y hx hy hin hfit hfc⟩

end Papers.arxiv_1810_02099

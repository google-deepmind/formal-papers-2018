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

public import Papers.arxiv_1810_02099.WordRAM.IntervalPaint
public import Papers.arxiv_1810_02099.WordRAM.SuffixTreeBuild
public import Papers.arxiv_1810_02099.WordRAM.SuffixTreeQuery
public import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
public import CslibFrontier.Computability.WordRAM.ListOutput

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Word-RAM Algorithm for Theorem 1 (`SQMS_y`, `main.tex:207-209`)

Assembles the full preprocessing and online query Word-RAM programs for Theorem 1 of
`arXiv:1810.02099` (Section 2, `main.tex:158-227`):

1. **Preprocessing (`sqmsPreprocProg`)**: given string `x` of length `n` over `{1, …, σ}`, computes
   `L_x` via `buildArrayLProg` (`O(n + σ)` time) and builds the explicit `σ`-ary suffix tree `ST(x)`
   via `stBuildProg` (`O(n * σ)` time), returning a flat length-prefixed data structure `DS(x)` of
   exact word size `sqmsDataSize n σ = 3 + 7 * n + n * σ`.
2. **Online querying (`sqmsQueryProg`)**: given the serialized data structure `ds = DS(x)` and any
   query string `y` of length `m`, runs the Chang–Lawler matching-statistics engine `msQueryProg`
   to output `SQMS_y[0..m)` in `O(m + 1)` Word-RAM steps, completely independent of `|x|` and `σ`.

Both phases are lifted via `Realizes.exists_standard_basis_init_program_state_from_words` and
`Cslib.WordRAM.ExecutesList` to uniform, width-blind standard-basis Word-RAM programs
(`Program .standard r`, `¬prog.ReadsWidth`).
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ## Input Encodings and Memory-Layout Helpers -/

/-- Canonical flat Word-RAM input encoding `[σ, |x|] ++ x` for Theorem 1 preprocessing. -/
@[expose] def sqmsPreprocInput (σ : ℕ) (x : List ℕ) : List ℕ :=
  [σ, x.length] ++ x

/-- Canonical flat Word-RAM input encoding `[|ds|, |y|] ++ ds ++ y` for Theorem 1 online queries. -/
@[expose] def sqmsQueryInput (ds y : List ℕ) : List ℕ :=
  [ds.length, y.length] ++ ds ++ y

private theorem sqmsPreproc_state_mem_x {σ : ℕ} {x : List ℕ} {i : ℕ} (hi : i < x.length) :
    (Memory.State.init (sqmsPreprocInput σ x)).mem (3 + i) = x[i] := by
  simp only [Memory.State.init, Data.init, sqmsPreprocInput]
  have hne : 3 + i ≠ 0 := by omega
  simp only [hne, ↓reduceIte, show 3 + i - 1 = 2 + i by omega]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
  simp only [Option.getD_some]
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_cons, List.length_nil]
  congr 1; omega

private theorem sqmsQuery_state_mem_ds {ds y : List ℕ} {i : ℕ} (hi : i < ds.length) :
    (Memory.State.init (sqmsQueryInput ds y)).mem (3 + i) = ds[i] := by
  simp only [Memory.State.init, Data.init, sqmsQueryInput]
  have hne : 3 + i ≠ 0 := by omega
  simp only [hne, ↓reduceIte, show 3 + i - 1 = 2 + i by omega]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
  simp only [Option.getD_some, List.append_assoc]
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_cons, List.length_nil]
  have heq : (ds ++ y)[2 + i - 2]'(by simp; omega) = (ds ++ y)[i]'(by simp; omega) := by
    congr 1; omega
  rw [heq, List.getElem_append_left hi]

private theorem sqmsQuery_state_mem_y {ds y : List ℕ} {j : ℕ} (hj : j < y.length) :
    (Memory.State.init (sqmsQueryInput ds y)).mem (3 + ds.length + j) = y[j] := by
  simp only [Memory.State.init, Data.init, sqmsQueryInput]
  have hne : 3 + ds.length + j ≠ 0 := by omega
  simp only [hne, ↓reduceIte, show 3 + ds.length + j - 1 = 2 + (ds.length + j) by omega]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
  simp only [Option.getD_some, List.append_assoc]
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_cons, List.length_nil]
  have heq : (ds ++ y)[2 + (ds.length + j) - 2]'(by simp; omega) =
      (ds ++ y)[ds.length + j]'(by simp; omega) := by congr 1; omega
  rw [heq, List.getElem_append_right (Nat.le_add_right ds.length j)]
  congr 1; omega

private theorem suffixTreeValid_congr {x : List ℕ} {σ root : ℕ} {isExp : ℕ → Prop}
    {d₁ d₂ o₁ o₂ s₁ s₂ c₁ c₂ : ℕ → ℕ}
    (h : SuffixTreeValid x σ root isExp d₁ o₁ s₁ c₁)
    (hd : ∀ v < 2 * x.length, d₂ v = d₁ v)
    (ho : ∀ v < 2 * x.length, o₂ v = o₁ v)
    (hs : ∀ u < x.length, s₂ u = s₁ u)
    (hc : ∀ idx < x.length * σ, c₂ idx = c₁ idx) :
    SuffixTreeValid x σ root isExp d₂ o₂ s₂ c₂ where
  hn := h.hn
  hσ := h.hσ
  hchars := h.hchars
  hroot_exp := h.hroot_exp
  hroot_depth := by
    have hr := h.hexp_lt root h.hroot_exp
    rw [hd root (by omega)]; exact h.hroot_depth
  hroot_slink := by
    have hr := h.hexp_lt root h.hroot_exp
    rw [hs root hr]; exact h.hroot_slink
  hexp_lt := h.hexp_lt
  hnode_occ_lt := fun v hv => by rw [ho v hv]; exact h.hnode_occ_lt v hv
  hnode_bounds := fun v hv => by rw [ho v hv, hd v hv]; exact h.hnode_bounds v hv
  hslink := fun u hu => by
    have hult := h.hexp_lt u hu
    obtain ⟨h1, h2, h3⟩ := h.hslink u hu
    have hsl_lt := h.hexp_lt _ h1
    rw [hs u hult, hd u (by omega), hd _ (by omega), ho _ (by omega), ho u (by omega)]
    exact ⟨h1, h2, h3⟩
  hchild_bound := fun u hu a ha1 ha2 => by
    have hult := h.hexp_lt u hu
    have hmul : (u + 1) * σ ≤ x.length * σ := Nat.mul_le_mul_right σ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [hc _ (by omega)]; exact h.hchild_bound u hu a ha1 ha2
  hchild_lt := fun u hu a ha1 ha2 => by
    have hult := h.hexp_lt u hu
    have hmul : (u + 1) * σ ≤ x.length * σ := Nat.mul_le_mul_right σ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    dsimp only
    rw [hc _ (by omega)]
    intro hvlt
    rw [hd u (by omega), hd _ hvlt, ho _ hvlt, ho u (by omega)]
    exact h.hchild_lt u hu a ha1 ha2 hvlt
  hchild_complete := fun u hu a ha1 ha2 w hpre hinf => by
    have hult := h.hexp_lt u hu
    have hmul : (u + 1) * σ ≤ x.length * σ := Nat.mul_le_mul_right σ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [ho u (by omega), hd u (by omega)] at hpre
    obtain ⟨hvlt, hleaf, hex⟩ := h.hchild_complete u hu a ha1 ha2 w hpre hinf
    dsimp only
    rw [hc _ (by omega), hd _ hvlt, ho _ hvlt]
    exact ⟨hvlt, hleaf, hex⟩

private theorem sqmsDataValid_of_mem_eq {x : List ℕ} {σ b₁ b₂ : ℕ} {m₁ m₂ : ℕ → ℕ}
    (h : SQMSDataValid x σ b₁ m₁)
    (heq : ∀ off < sqmsDataSize x.length σ, m₂ (b₂ + off) = m₁ (b₁ + off)) :
    SQMSDataValid x σ b₂ m₂ where
  hσ := h.hσ
  hn_eq := by
    have hds_sz : sqmsDataSize x.length σ = 3 + 7 * x.length + x.length * σ := rfl
    have h0 := heq 0 (by omega)
    simpa only [Nat.add_zero] using h0.trans h.hn_eq
  hσ_eq := by
    have hds_sz : sqmsDataSize x.length σ = 3 + 7 * x.length + x.length * σ := rfl
    exact (heq 1 (by omega)).trans h.hσ_eq
  hnonempty := fun hn => by
    have hds_sz : sqmsDataSize x.length σ = 3 + 7 * x.length + x.length * σ := rfl
    obtain ⟨hx, hL, isExp, hst⟩ := h.hnonempty hn
    have h2 : m₂ (b₂ + 2) = m₁ (b₁ + 2) := heq 2 (by omega)
    refine ⟨fun i hi => ?_, fun i hi => ?_, isExp, ?_⟩
    · have h' := heq (3 + i) (by omega)
      rw [show b₂ + 3 + i = b₂ + (3 + i) by omega, h',
        show b₁ + (3 + i) = b₁ + 3 + i by omega]
      exact hx i hi
    · have h' := heq (3 + x.length + i) (by omega)
      rw [show b₂ + 3 + x.length + i = b₂ + (3 + x.length + i) by omega, h',
        show b₁ + (3 + x.length + i) = b₁ + 3 + x.length + i by omega]
      exact hL i hi
    · rw [h2]
      refine suffixTreeValid_congr hst ?_ ?_ ?_ ?_
      · intro v hv
        have h' := heq (3 + 2 * x.length + v) (by omega)
        rwa [show b₂ + (3 + 2 * x.length + v) = b₂ + 3 + 2 * x.length + v by omega,
          show b₁ + (3 + 2 * x.length + v) = b₁ + 3 + 2 * x.length + v by omega] at h'
      · intro v hv
        have h' := heq (3 + 4 * x.length + v) (by omega)
        rwa [show b₂ + (3 + 4 * x.length + v) = b₂ + 3 + 4 * x.length + v by omega,
          show b₁ + (3 + 4 * x.length + v) = b₁ + 3 + 4 * x.length + v by omega] at h'
      · intro u hu
        have h' := heq (3 + 6 * x.length + u) (by omega)
        rwa [show b₂ + (3 + 6 * x.length + u) = b₂ + 3 + 6 * x.length + u by omega,
          show b₁ + (3 + 6 * x.length + u) = b₁ + 3 + 6 * x.length + u by omega] at h'
      · intro idx hidx
        have h' := heq (3 + 7 * x.length + idx) (by omega)
        rwa [show b₂ + (3 + 7 * x.length + idx) = b₂ + 3 + 7 * x.length + idx by omega,
          show b₁ + (3 + 7 * x.length + idx) = b₁ + 3 + 7 * x.length + idx by omega] at h'

/-! ## Phase 1: Preprocessing Program `sqmsPreprocProg` -/

private def sqmsPreprocNonempty (p : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let σ := p.1.1
  let n := p.1.2
  let outV := p.2
  let dsBase := outV + 1
  let dsLen := 3 + 7 * n + n * σ
  let wsBase := dsBase + dsLen
  copyRange ((3, dsBase + 3), n)
  buildArrayLProg ⟨dsBase + 3, n, σ + 1, dsBase + 3 + n, wsBase⟩
  let root ← stBuildProg ⟨dsBase + 3, n, σ, dsBase + 3 + 2 * n, dsBase + 3 + 4 * n,
    dsBase + 3 + 6 * n, dsBase + 3 + 7 * n, wsBase⟩
  Memory.write outV dsLen
  Memory.write dsBase n
  Memory.write (dsBase + 1) σ
  Memory.write (dsBase + 2) root
  pure outV

/-- Word-RAM preprocessing program for Theorem 1 (`main.tex:164-196, 207-209`): given `(σ, n)` and
string `x[0..n)` at addresses `3 .. 3 + n - 1` (the `State.init (sqmsPreprocInput σ x)` layout),
allocates and populates the length-prefixed data structure `DS(x)` (`L_x` and explicit `σ`-ary
suffix tree `ST(x)`) of size `sqmsDataSize n σ` in `O((n + 1) * (σ + 1))` steps. -/
def sqmsPreprocProg (p : ℕ × ℕ) : Memory.Prog ℕ := do
  let σ := p.1
  let n := p.2
  if n = 0 then do
    let outV ← Memory.allocDirty 4
    Memory.write outV 3
    Memory.write (outV + 1) 0
    Memory.write (outV + 2) σ
    Memory.write (outV + 3) 0
    pure outV
  else do
    let outV ← Memory.allocDirty (1 + (3 + 7 * n + n * σ) + (95 * n + σ + 45))
    sqmsPreprocNonempty ((σ, n), outV)

private theorem sqmsPreproc_stBuildValid {σ n dsBase : ℕ} {mem₀ mem₂ : ℕ → ℕ}
    (hn : 1 ≤ n) (hσ : 1 ≤ σ)
    (hchars : ∀ i < n, 1 ≤ mem₀ (3 + i) ∧ mem₀ (3 + i) ≤ σ)
    (hs2_x : ∀ i < n, mem₂ (dsBase + 3 + i) = mem₀ (3 + i)) :
    STBuildValid ⟨dsBase + 3, n, σ, dsBase + 3 + 2 * n, dsBase + 3 + 4 * n,
      dsBase + 3 + 6 * n, dsBase + 3 + 7 * n, dsBase + (3 + 7 * n + n * σ)⟩ mem₂ := by
  have hst_ws : stBuildWsSize n σ = 55 * n + σ + 45 := rfl
  exact ⟨hn, hσ, fun i hi => by dsimp only at hi ⊢; rw [hs2_x i hi]; exact hchars i hi,
   Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
   Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
   Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
   Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
   Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
   Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
   Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
   Or.inl (by dsimp only; omega)⟩

private theorem sqmsPreprocNonempty_spec {σ n outV : ℕ} {s : Memory.State}
    (hσ : 1 ≤ σ) (hn : 1 ≤ n) (hout : 3 + n ≤ outV)
    (hchars : ∀ i < n, 1 ≤ s.mem (3 + i) ∧ s.mem (3 + i) ≤ σ) :
    let prog := sqmsPreprocNonempty ((σ, n), outV)
    let res := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    let x := memList s.mem 3 n
    res = outV ∧
    s'.mem outV = sqmsDataSize n σ ∧
    SQMSDataValid x σ (outV + 1) s'.mem ∧
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 2530 * n + 56 * σ + n * σ + 920 := by
  have hds_sz : sqmsDataSize n σ = 3 + 7 * n + n * σ := rfl
  have hal_ws : arrayLWsSize n (σ + 1) = 8 * n + (87 * n + (σ + 1) + 28) := rfl
  have hst_ws : stBuildWsSize n σ = 55 * n + σ + 45 := rfl
  set dsBase := outV + 1
  set dsLen := 3 + 7 * n + n * σ
  set wsBase := dsBase + dsLen
  set x := memList s.mem 3 n
  have hx_len : x.length = n := memList_length s.mem 3 n
  have h1 := copyRange_spec (src := 3) (dst := dsBase + 3) (len := n) (s := s)
    (Or.inr (by dsimp [dsBase]; omega))
  have hfr1 := frontier_copyRange 3 (dsBase + 3) n s
  set s1 := (Memory.spec 0).clientState s (copyRange ((3, dsBase + 3), n))
  have hs1_x : ∀ i < n, s1.mem (dsBase + 3 + i) = s.mem (3 + i) := h1.1
  have hal_v : ArrayLValid ⟨dsBase + 3, n, σ + 1, dsBase + 3 + n, wsBase⟩ s1.mem :=
    ⟨by dsimp only; omega,
     fun i hi => by dsimp only at hi ⊢; rw [hs1_x i hi]; exact (hchars i hi).1,
     fun i hi => by dsimp only at hi ⊢; rw [hs1_x i hi]; have := (hchars i hi).2; omega,
     Or.inl (by dsimp only; omega),
     Or.inl (by dsimp [wsBase, dsLen]; omega),
     Or.inl (by dsimp [wsBase, dsLen]; omega)⟩
  have h2 := buildArrayLProg_spec hal_v
  set s2 := (Memory.spec 0).clientState s1
    (buildArrayLProg ⟨dsBase + 3, n, σ + 1, dsBase + 3 + n, wsBase⟩)
  have hmem_x1 : memList s1.mem (dsBase + 3) n = x := by
    refine List.ext_getElem (by rw [memList_length, hx_len]) fun i hi _ => ?_
    rw [memList_length] at hi
    simp only [x, memList_getElem]; exact hs1_x i hi
  have hs2_x : ∀ i < n, s2.mem (dsBase + 3 + i) = s.mem (3 + i) := fun i hi => by
    rw [h2.2.1 (dsBase + 3 + i) (Or.inl (by dsimp only; omega))
      (Or.inl (by dsimp only [wsBase, dsLen]; omega))]
    exact hs1_x i hi
  have hs2_L : ∀ i < n, s2.mem (dsBase + 3 + n + i) = longestSqFreeAt x i := fun i hi => by
    have := h2.1 i hi; rwa [hmem_x1] at this
  let sta : STBuildArgs := ⟨dsBase + 3, n, σ, dsBase + 3 + 2 * n, dsBase + 3 + 4 * n,
    dsBase + 3 + 6 * n, dsBase + 3 + 7 * n, wsBase⟩
  have hst_v : STBuildValid sta s2.mem := sqmsPreproc_stBuildValid hn hσ hchars hs2_x
  have h3 := stBuildProg_spec hst_v
  set root := (Memory.spec 0).clientResult s2 (stBuildProg sta)
  set s3 := (Memory.spec 0).clientState s2 (stBuildProg sta)
  have hmem_x2 : memList s2.mem (dsBase + 3) n = x := by
    refine List.ext_getElem (by rw [memList_length, hx_len]) fun i hi _ => ?_
    rw [memList_length] at hi
    simp only [x, memList_getElem]; exact hs2_x i hi
  have hs3_x : ∀ i < n, s3.mem (dsBase + 3 + i) = s.mem (3 + i) := fun i hi => by
    rw [h3.2.2.1 (dsBase + 3 + i) (Or.inl (by dsimp [sta]; omega))
      (Or.inl (by dsimp [sta]; omega)) (Or.inl (by dsimp [sta]; omega))
      (Or.inl (by dsimp [sta]; omega))
      (Or.inl (by dsimp [sta, wsBase, dsLen]; omega))]
    exact hs2_x i hi
  have hs3_L : ∀ i < n, s3.mem (dsBase + 3 + n + i) = longestSqFreeAt x i := fun i hi => by
    rw [h3.2.2.1 (dsBase + 3 + n + i) (Or.inl (by dsimp [sta]; omega))
      (Or.inl (by dsimp [sta]; omega)) (Or.inl (by dsimp [sta]; omega))
      (Or.inl (by dsimp [sta]; omega))
      (Or.inl (by dsimp [sta, wsBase, dsLen]; omega))]
    exact hs2_L i hi
  dsimp only
  unfold sqmsPreprocNonempty; dsimp only
  rw [clientResult_bind, clientResult_bind, clientResult_bind,
    clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
    clientResult_bind_write, clientResult_pure]
  rw [clientState_bind, clientState_bind, clientState_bind,
    clientState_bind_write, clientState_bind_write, clientState_bind_write,
    clientState_bind_write, clientState_pure]
  rw [memoryCost_bind', memoryCost_bind', memoryCost_bind',
    memoryCost_bind', memoryCost_write, clientState_write,
    memoryCost_bind', memoryCost_write, clientState_write,
    memoryCost_bind', memoryCost_write, clientState_write,
    memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]
  set s4 : Memory.State :=
    ⟨Function.update (Function.update (Function.update (Function.update s3.mem outV dsLen)
      dsBase n) (dsBase + 1) σ) (dsBase + 2) root, s3.frontier⟩
  have hs4_ge3 : ∀ off, s4.mem (dsBase + 3 + off) = s3.mem (dsBase + 3 + off) := fun off => by
    simp only [s4, Function.update_of_ne (by omega : dsBase + 3 + off ≠ dsBase + 2),
      Function.update_of_ne (by omega : dsBase + 3 + off ≠ dsBase + 1),
      Function.update_of_ne (by omega : dsBase + 3 + off ≠ dsBase),
      Function.update_of_ne (by omega : dsBase + 3 + off ≠ outV)]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp only [s4, Function.update_of_ne (by omega : outV ≠ dsBase + 2),
      Function.update_of_ne (by omega : outV ≠ dsBase + 1),
      Function.update_of_ne (by omega : outV ≠ dsBase), Function.update_self, dsLen]
  · refine ⟨hσ, ?_, ?_, fun _ => ?_⟩
    · simp only [s4, dsBase, Function.update_of_ne (by omega : outV + 1 ≠ outV + 1 + 2),
        Function.update_of_ne (by omega : outV + 1 ≠ outV + 1 + 1), Function.update_self, hx_len]
    · simp only [s4, dsBase, Function.update_of_ne (by omega : outV + 1 + 1 ≠ outV + 1 + 2),
        Function.update_self]
    · obtain ⟨isExp, hst⟩ := h3.2.1
      rw [hmem_x2] at hst
      refine ⟨fun i hi => by
          rw [show outV + 1 + 3 + i = dsBase + 3 + i from rfl, hs4_ge3 i, hs3_x i (by omega)]
          simp only [x, memList_getElem],
        fun i hi => by
          rw [show outV + 1 + 3 + x.length + i = dsBase + 3 + (n + i) by omega,
            hs4_ge3 (n + i), show dsBase + 3 + (n + i) = dsBase + 3 + n + i by omega]
          exact hs3_L i (by omega),
        isExp, ?_⟩
      have hroot4 : s4.mem (outV + 1 + 2) = root := by simp only [s4, dsBase, Function.update_self]
      rw [hroot4]
      refine suffixTreeValid_congr hst ?_ ?_ ?_ ?_
      · intro v hv
        rw [show outV + 1 + 3 + 2 * x.length + v = dsBase + 3 + (2 * n + v) by omega,
          hs4_ge3 (2 * n + v), show dsBase + 3 + (2 * n + v) = sta.depthBase + v by
            dsimp [sta]; omega]
      · intro v hv
        rw [show outV + 1 + 3 + 4 * x.length + v = dsBase + 3 + (4 * n + v) by omega,
          hs4_ge3 (4 * n + v), show dsBase + 3 + (4 * n + v) = sta.occBase + v by
            dsimp [sta]; omega]
      · intro u hu
        rw [show outV + 1 + 3 + 6 * x.length + u = dsBase + 3 + (6 * n + u) by omega,
          hs4_ge3 (6 * n + u), show dsBase + 3 + (6 * n + u) = sta.slinkBase + u by
            dsimp [sta]; omega]
      · intro idx hidx
        rw [show outV + 1 + 3 + 7 * x.length + idx = dsBase + 3 + (7 * n + idx) by omega,
          hs4_ge3 (7 * n + idx), show dsBase + 3 + (7 * n + idx) = sta.childBase + idx by
            dsimp [sta]; omega]
  · exact h3.2.2.2.1.trans (h2.2.2.1.trans hfr1)
  · have hc1 := memoryCost_copyRange_le 3 (dsBase + 3) n s
    have hc2 := h2.2.2.2
    have hc3 := h3.2.2.2.2
    dsimp only [s1, s2, sta, dsBase, dsLen, wsBase] at hc1 hc2 hc3 ⊢
    omega

private theorem sqmsPreprocNonempty_realizes :
    Realizes .exact sqmsPreprocNonempty (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p s =>
        let σ := p.1.1; let n := p.1.2; let outV := p.2
        1 ≤ σ ∧ 1 ≤ n ∧ 3 + n ≤ outV ∧
        (∀ i < n, 1 ≤ s.mem (3 + i) ∧ s.mem (3 + i) ≤ σ) ∧
        Fits w (outV + 1 + sqmsDataSize n σ + (95 * n + σ + 45)))
      (fun p _ => 96 * p.1.2 + 34) := by
  unfold sqmsPreprocNonempty
  realize [copyRange_realizes, buildArrayLProg_realizes, stBuildProg_realizes]
  all_goals
    obtain ⟨hσ, hn, hout, hchars, hfit⟩ := h
    have hds_sz : sqmsDataSize d.1.2 d.1.1 = 3 + 7 * d.1.2 + d.1.2 * d.1.1 := rfl
    have hal_ws : arrayLWsSize d.1.2 (d.1.1 + 1) =
        8 * d.1.2 + (87 * d.1.2 + (d.1.1 + 1) + 28) := rfl
    have hst_ws : stBuildWsSize d.1.2 d.1.1 = 55 * d.1.2 + d.1.1 + 45 := rfl
    try first
      | exact hfit.of_le (by omega)
      | omega
  all_goals
    set σ := d.1.1; set n := d.1.2; set outV := d.2
    set dsBase := outV + 1
    set dsLen := 3 + 7 * n + n * σ
    set wsBase := dsBase + dsLen
    have h1 := copyRange_spec (src := 3) (dst := dsBase + 3) (len := n) (s := s)
      (Or.inr (by dsimp [dsBase]; omega))
    set s1 := (Memory.spec 0).clientState s (copyRange ((3, dsBase + 3), n))
    have hal_v : ArrayLValid ⟨dsBase + 3, n, σ + 1, dsBase + 3 + n, wsBase⟩ s1.mem :=
      ⟨by dsimp only; omega,
       fun i hi => by dsimp only at hi ⊢; rw [h1.1 i hi]; exact (hchars i hi).1,
       fun i hi => by dsimp only at hi ⊢; rw [h1.1 i hi]; have := (hchars i hi).2; omega,
       Or.inl (by dsimp only; omega),
       Or.inl (by dsimp [wsBase, dsLen]; omega),
       Or.inl (by dsimp [wsBase, dsLen]; omega)⟩
    try exact hal_v
  have h2 := buildArrayLProg_spec hal_v
  set s2 := (Memory.spec 0).clientState s1
    (buildArrayLProg ⟨dsBase + 3, n, σ + 1, dsBase + 3 + n, wsBase⟩)
  have hs2_x : ∀ i < n, s2.mem (dsBase + 3 + i) = s.mem (3 + i) := fun i hi => by
    rw [h2.2.1 (dsBase + 3 + i) (Or.inl (by dsimp only; omega))
      (Or.inl (by dsimp only [wsBase, dsLen]; omega))]
    exact h1.1 i hi
  let sta : STBuildArgs := ⟨dsBase + 3, n, σ, dsBase + 3 + 2 * n, dsBase + 3 + 4 * n,
    dsBase + 3 + 6 * n, dsBase + 3 + 7 * n, wsBase⟩
  have hst_v : STBuildValid sta s2.mem := sqmsPreproc_stBuildValid hn hσ hchars hs2_x
  exact hst_v

private theorem validHistory_sqmsPreprocNonempty {w σ n outV : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hσ : 1 ≤ σ) (hn : 1 ≤ n) (hout : 3 + n ≤ outV)
    (hchars : ∀ i < n, 1 ≤ s.mem (3 + i) ∧ s.mem (3 + i) ≤ σ)
    (hfr : outV + 1 + sqmsDataSize n σ + (95 * n + σ + 45) ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (sqmsPreprocNonempty ((σ, n), outV))) := by
  have hal_ws : arrayLWsSize n (σ + 1) = 8 * n + (87 * n + (σ + 1) + 28) := rfl
  have hst_ws : stBuildWsSize n σ = 55 * n + σ + 45 := rfl
  have hfr_raw : outV + 1 + (3 + 7 * n + n * σ) + (95 * n + σ + 45) ≤ s.frontier := by
    exact hfr
  set dsBase := outV + 1
  set dsLen := 3 + 7 * n + n * σ
  set wsBase := dsBase + dsLen
  unfold sqmsPreprocNonempty; dsimp only
  have hv1 := validHistory_copyRange (src := 3) (dst := dsBase + 3) (len := n) hwf
    (by omega) (by dsimp [dsBase]; omega)
  refine validHistory_bind_step hv1 ?_
  rw [clientState_width]
  set s1 := (Memory.spec 0).clientState s (copyRange ((3, dsBase + 3), n))
  have hwf1 : Memory.WellFormed w s1 := by
    have h := wellFormed_clientState hwf hv1; rwa [clientState_width] at h
  have h1 := copyRange_spec (src := 3) (dst := dsBase + 3) (len := n) (s := s)
    (Or.inr (by dsimp [dsBase]; omega))
  have hfr1 : s1.frontier = s.frontier := frontier_copyRange 3 (dsBase + 3) n s
  have hal_v : ArrayLValid ⟨dsBase + 3, n, σ + 1, dsBase + 3 + n, wsBase⟩ s1.mem :=
    ⟨by dsimp only; omega, fun i hi => by dsimp only at hi ⊢; rw [h1.1 i hi]; exact (hchars i hi).1,
     fun i hi => by dsimp only at hi ⊢; rw [h1.1 i hi]; have := (hchars i hi).2; omega,
     Or.inl (by dsimp only; omega),
     Or.inl (by dsimp [wsBase, dsLen]; omega),
     Or.inl (by dsimp [wsBase, dsLen]; omega)⟩
  have hv2 := validHistory_buildArrayLProg hwf1 hal_v
    (by dsimp only [dsBase]; rw [hfr1]; omega) (by dsimp only [dsBase]; rw [hfr1]; omega)
    (by dsimp only [wsBase, dsBase, dsLen]; rw [hfr1]; omega)
    (hwf.frontier_fits.of_le (by dsimp only; omega))
    (hwf.frontier_fits.of_le (by dsimp only; omega))
  refine validHistory_bind_step hv2 ?_
  rw [clientState_width]
  set s2 := (Memory.spec 0).clientState s1
    (buildArrayLProg ⟨dsBase + 3, n, σ + 1, dsBase + 3 + n, wsBase⟩)
  have hwf2 : Memory.WellFormed w s2 := by
    have h := wellFormed_clientState hwf1 hv2; rwa [clientState_width] at h
  have h2 := buildArrayLProg_spec hal_v
  have hfr2 : s2.frontier = s.frontier := h2.2.2.1.trans hfr1
  have hs2_x : ∀ i < n, s2.mem (dsBase + 3 + i) = s.mem (3 + i) := fun i hi => by
    rw [h2.2.1 (dsBase + 3 + i) (Or.inl (by dsimp only; omega))
      (Or.inl (by dsimp only [wsBase, dsLen]; omega))]
    exact h1.1 i hi
  let sta : STBuildArgs := ⟨dsBase + 3, n, σ, dsBase + 3 + 2 * n, dsBase + 3 + 4 * n,
    dsBase + 3 + 6 * n, dsBase + 3 + 7 * n, wsBase⟩
  have hst_v : STBuildValid sta s2.mem := sqmsPreproc_stBuildValid hn hσ hchars hs2_x
  have hv3 := validHistory_stBuildProg hwf2 hst_v
    (by dsimp [sta, dsBase]; rw [hfr2]; omega) (by dsimp [sta, dsBase]; rw [hfr2]; omega)
    (by dsimp [sta, dsBase]; rw [hfr2]; omega) (by dsimp [sta, dsBase]; rw [hfr2]; omega)
    (by dsimp [sta, dsBase]; rw [hfr2]; omega)
    (by dsimp [sta, wsBase, dsBase, dsLen]; rw [hfr2]; omega)
  refine validHistory_bind_step hv3 ?_
  rw [clientResult_width, clientState_width]
  have h3 := stBuildProg_spec hst_v
  have hfr3 : ((Memory.spec 0).clientState s2 (stBuildProg sta)).frontier = s.frontier :=
    h3.2.2.2.1.trans hfr2
  have hroot_lt : (Memory.spec 0).clientResult s2 (stBuildProg sta) < n := h3.1
  dsimp only [sta, dsBase, dsLen, wsBase] at hroot_lt
  refine validHistory_write_bind (by rw [hfr3]; omega)
    (hwf.frontier_fits.of_le (by omega)) ?_
  refine validHistory_write_bind (by rw [hfr3]; omega)
    (hwf.frontier_fits.of_le (by omega)) ?_
  refine validHistory_write_bind (by rw [hfr3]; omega)
    (hwf.frontier_fits.of_le (by omega)) ?_
  exact validHistory_write_bind (by rw [hfr3]; omega)
    (hwf.frontier_fits.of_le (by omega)) (validHistory_pure _ _ _)

/-- Functional specification and `O((|x| + 1) * (σ + 1))` memory-cost bound of `sqmsPreprocProg`
on `Memory.State.init (sqmsPreprocInput σ x)`. -/
theorem sqmsPreprocProg_spec {σ : ℕ} {x : List ℕ}
    (hσ : 1 ≤ σ) (hx : ∀ a ∈ x, 1 ≤ a ∧ a ≤ σ) :
    let s0 := Memory.State.init (sqmsPreprocInput σ x)
    let outV := (Memory.spec 0).clientResult s0 (sqmsPreprocProg (σ, x.length))
    let s' := (Memory.spec 0).clientState s0 (sqmsPreprocProg (σ, x.length))
    outV = 3 + x.length ∧
    s'.mem outV = sqmsDataSize x.length σ ∧
    SQMSDataValid x σ (outV + 1) s'.mem ∧
    memoryCost (sqmsPreprocProg (σ, x.length)) s0 ≤
      2530 * x.length + 56 * σ + x.length * σ + 925 := by
  dsimp only
  set s0 := Memory.State.init (sqmsPreprocInput σ x)
  have hfr0 : s0.frontier = 3 + x.length := by
    simp [s0, Memory.State.init, sqmsPreprocInput]; omega
  unfold sqmsPreprocProg; dsimp only
  by_cases hn0 : x.length = 0
  · have hxnil : x = [] := List.eq_nil_of_length_eq_zero hn0
    subst hxnil
    simp only [List.length_nil, ↓reduceIte]
    rw [clientResult_bind, clientResult_allocDirty, clientState_allocDirty,
      clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
      clientResult_bind_write, clientResult_pure]
    rw [clientState_bind, clientResult_allocDirty, clientState_allocDirty,
      clientState_bind_write, clientState_bind_write, clientState_bind_write,
      clientState_bind_write, clientState_pure]
    rw [memoryCost_bind', clientResult_allocDirty, clientState_allocDirty, memoryCost_allocDirty,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]
    refine ⟨by omega, ?_, ?_, by omega⟩
    · have hds_sz : sqmsDataSize 0 σ = 3 + 7 * 0 + 0 * σ := rfl
      simp only [Function.update_of_ne (by omega : s0.frontier ≠ s0.frontier + 3),
        Function.update_of_ne (by omega : s0.frontier ≠ s0.frontier + 2),
        Function.update_of_ne (by omega : s0.frontier ≠ s0.frontier + 1),
        Function.update_self]
      omega
    · refine ⟨hσ, ?_, ?_, fun h => by simp at h⟩
      · simp only [Function.update_of_ne (by omega : s0.frontier + 1 ≠ s0.frontier + 3),
          Function.update_of_ne (by omega : s0.frontier + 1 ≠ s0.frontier + 2),
          Function.update_self, List.length_nil]
      · simp only [show s0.frontier + 1 + 1 = s0.frontier + 2 by omega,
          Function.update_of_ne (by omega : s0.frontier + 2 ≠ s0.frontier + 3),
          Function.update_self]
  · rw [ite_eq_right hn0, clientResult_bind, clientState_bind, memoryCost_bind',
      clientResult_allocDirty, clientState_allocDirty, memoryCost_allocDirty]
    let sA : Memory.State :=
      ⟨s0.mem, s0.frontier + (1 + (3 + 7 * x.length + x.length * σ) + (95 * x.length + σ + 45))⟩
    have hchars : ∀ i < x.length, 1 ≤ sA.mem (3 + i) ∧ sA.mem (3 + i) ≤ σ := fun i hi => by
      change 1 ≤ s0.mem (3 + i) ∧ s0.mem (3 + i) ≤ σ
      rw [sqmsPreproc_state_mem_x hi]
      exact hx _ (List.getElem_mem hi)
    have hmem_x : memList sA.mem 3 x.length = x := by
      refine List.ext_getElem (memList_length _ _ _) fun i hi _ => ?_
      rw [memList_length] at hi
      rw [memList_getElem]; exact sqmsPreproc_state_mem_x hi
    have hspec := sqmsPreprocNonempty_spec (σ := σ) (n := x.length) (outV := s0.frontier)
      (s := sA) hσ (by omega) (by omega) hchars
    rw [hmem_x] at hspec
    exact ⟨hspec.1.trans hfr0, by rw [hspec.1]; exact hspec.2.1,
      by rw [hspec.1]; exact hspec.2.2.1, by have := hspec.2.2.2.2; dsimp only [sA] at this; omega⟩

/-- Exact Word-RAM realization of `sqmsPreprocProg` with linear local work `96 * n + 34`. -/
theorem sqmsPreprocProg_realizes :
    Realizes .exact sqmsPreprocProg (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p s =>
        let σ := p.1; let n := p.2
        1 ≤ σ ∧ s.frontier = 3 + n ∧
        (∀ i < n, 1 ≤ s.mem (3 + i) ∧ s.mem (3 + i) ≤ σ) ∧
        Fits w (103 * n + n * σ + σ + 55))
      (fun p _ => 96 * p.2 + 34) := by
  unfold sqmsPreprocProg
  realize [sqmsPreprocNonempty_realizes]
  all_goals
    obtain ⟨hσ, hfr, hchars, hfit⟩ := h
    have hds_sz : sqmsDataSize d.2 d.1 = 3 + 7 * d.2 + d.2 * d.1 := rfl
    first
      | exact hσ
      | exact hchars
      | exact hfit.of_le (by omega)
      | (split_ifs <;> omega)
      | omega

/-- Admissibility of `sqmsPreprocProg` on `Memory.State.init (sqmsPreprocInput σ x)`. -/
theorem validHistory_sqmsPreprocProg {w σ : ℕ} {x : List ℕ}
    (hσ : 1 ≤ σ) (hx : ∀ a ∈ x, 1 ≤ a ∧ a ≤ σ)
    (hfit : Fits w (103 * x.length + x.length * σ + σ + 55)) :
    let s0 := Memory.State.init (sqmsPreprocInput σ x)
    (Memory.spec w).ValidHistory s0
      ((Memory.spec w).clientHistory s0 (sqmsPreprocProg (σ, x.length))) := by
  intro s0
  have hin : InputFits w (sqmsPreprocInput σ x) := by
    refine ⟨hfit.of_le (by simp [sqmsPreprocInput]; omega), fun v hv => ?_⟩
    simp only [sqmsPreprocInput, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with (rfl | rfl) | hvx
    · exact hfit.of_le (by omega)
    · exact hfit.of_le (by omega)
    · exact hfit.of_le (by have := (hx v hvx).2; omega)
  have hfr0 : s0.frontier = 3 + x.length := by
    simp [s0, Memory.State.init, sqmsPreprocInput]; omega
  have hwf0 : Memory.WellFormed w s0 :=
    Memory.wellFormed_init hin (hfit.of_le (by simp [sqmsPreprocInput]; omega))
  unfold sqmsPreprocProg; dsimp only
  refine validHistory_ite (fun hn0 => ?_) (fun hn0 => ?_)
  · have halloc : (Memory.spec w).ValidHistory s0
        ((Memory.spec w).clientHistory s0 (Memory.allocDirty 4)) := by
      simpa [StateTransitionSpec.clientHistory, Memory.spec, Memory.valid] using
        hfit.of_le (by omega)
    refine validHistory_bind_step halloc ?_
    rw [clientResult_allocDirty, clientState_allocDirty]
    refine validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega)) ?_
    refine validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega)) ?_
    refine validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega)) ?_
    exact validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
      (validHistory_pure _ _ _)
  · have halloc : (Memory.spec w).ValidHistory s0
        ((Memory.spec w).clientHistory s0
          (Memory.allocDirty (1 + (3 + 7 * x.length + x.length * σ) +
            (95 * x.length + σ + 45)))) := by
      simpa [StateTransitionSpec.clientHistory, Memory.spec, Memory.valid] using
        hfit.of_le (by omega)
    refine validHistory_bind_step halloc ?_
    rw [clientResult_allocDirty, clientState_allocDirty]
    let sA : Memory.State :=
      ⟨s0.mem, s0.frontier + (1 + (3 + 7 * x.length + x.length * σ) + (95 * x.length + σ + 45))⟩
    have hwfA : Memory.WellFormed w sA :=
      ⟨hfit.of_le (by dsimp only [sA]; omega), hwf0.mem_fits⟩
    have hchars : ∀ i < x.length, 1 ≤ sA.mem (3 + i) ∧ sA.mem (3 + i) ≤ σ := fun i hi => by
      change 1 ≤ s0.mem (3 + i) ∧ s0.mem (3 + i) ≤ σ
      rw [sqmsPreproc_state_mem_x hi]; exact hx _ (List.getElem_mem hi)
    have hds_sz : sqmsDataSize x.length σ = 3 + 7 * x.length + x.length * σ := rfl
    exact validHistory_sqmsPreprocNonempty hwfA hσ (by omega) (by omega) hchars
      (by dsimp only [sA]; omega)

/-! ## Phase 2: Online Query Program `sqmsQueryProg` -/

/-- Word-RAM online query program for Theorem 1 (`main.tex:197-209`): given `(dsLen, m)` and
`State.init (sqmsQueryInput ds y)` (storing `ds` at `3 .. 3 + dsLen - 1` and `y` at
`3 + dsLen .. 3 + dsLen + m - 1`), allocates a length-prefixed output array of size `m` and
computes `SQMS_y[0..m)` in `O(m + 1)` steps, completely independent of `|x|` and `σ`. -/
def sqmsQueryProg (p : ℕ × ℕ) : Memory.Prog ℕ := do
  let dsLen := p.1
  let m := p.2
  let outV ← Memory.allocDirty (m + 1)
  Memory.write outV m
  msQueryProg ((3, 3 + dsLen), (m, outV + 1))
  pure outV

/-- Functional specification and `O(|y| + 1)` memory-cost bound of `sqmsQueryProg` on
`Memory.State.init (sqmsQueryInput ds y)`. -/
theorem sqmsQueryProg_spec {x ds y : List ℕ} {σ : ℕ}
    (hds_len : ds.length = sqmsDataSize x.length σ)
    (hds_valid : SQMSDataValid x σ 3 (Memory.State.init (sqmsQueryInput ds y)).mem) :
    let s0 := Memory.State.init (sqmsQueryInput ds y)
    let outV := (Memory.spec 0).clientResult s0 (sqmsQueryProg (ds.length, y.length))
    let s' := (Memory.spec 0).clientState s0 (sqmsQueryProg (ds.length, y.length))
    outV = 3 + ds.length + y.length ∧
    outputList s'.mem outV = sqms x y ∧
    memoryCost (sqmsQueryProg (ds.length, y.length)) s0 ≤ 30 * y.length + 14 := by
  dsimp only
  set s0 := Memory.State.init (sqmsQueryInput ds y)
  have hfr0 : s0.frontier = 3 + ds.length + y.length := by
    simp [s0, Memory.State.init, sqmsQueryInput]; omega
  unfold sqmsQueryProg; dsimp only
  rw [clientResult_bind, clientResult_allocDirty, clientState_allocDirty,
    clientResult_bind_write, clientResult_bind, clientResult_pure]
  rw [clientState_bind, clientResult_allocDirty, clientState_allocDirty,
    clientState_bind_write, clientState_bind, clientState_pure]
  rw [memoryCost_bind', clientResult_allocDirty, clientState_allocDirty, memoryCost_allocDirty,
    memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind', memoryCost_pure]
  let s1 : Memory.State :=
    ⟨Function.update s0.mem s0.frontier y.length, s0.frontier + (y.length + 1)⟩
  have hds1 : SQMSDataValid x σ 3 s1.mem :=
    sqmsDataValid_of_mem_eq hds_valid fun off hoff => by
      dsimp only [s1]
      exact Function.update_of_ne (by omega) _ _
  have hy1 : ∀ j (hj : j < y.length), s1.mem (3 + ds.length + j) = y[j] := fun j hj => by
    dsimp only [s1]
    rw [Function.update_of_ne (by omega)]
    exact sqmsQuery_state_mem_y hj
  have hq := msQueryProg_spec (outBase := s0.frontier + 1) (s := s1) hds1 hy1
    (Or.inl (by omega)) (Or.inl (by omega))
  refine ⟨hfr0, ?_, by have := hq.2.2.2; dsimp only [s1] at this ⊢; omega⟩
  rw [outputList_eq_iff]
  refine ⟨?_, fun i => ?_⟩
  · rw [hq.2.1 s0.frontier (Or.inl (by omega)), length_sqms]
    simp only [s1, Function.update_self]
  · change ((Memory.spec 0).clientState s1 _).mem (s0.frontier + 1 + i.val) = (sqms x y)[i.val]
    have hi : i.val < y.length := by simpa only [length_sqms] using i.isLt
    rw [hq.1 i.val hi, getElem_sqms]

/-- Exact Word-RAM realization of `sqmsQueryProg` with `O(m)` local work `3 * m + 1`,
completely independent of `|x|` and `σ`. -/
theorem sqmsQueryProg_realizes :
    Realizes .exact sqmsQueryProg (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p s =>
        let dsLen := p.1; let m := p.2
        ∃ (x y : List ℕ) (σ : ℕ), dsLen = sqmsDataSize x.length σ ∧ y.length = m ∧
          s.frontier = 3 + dsLen + m ∧
          SQMSDataValid x σ 3 s.mem ∧
          (∀ j (hj : j < y.length), s.mem (3 + dsLen + j) = y[j]) ∧
          Fits w (3 + dsLen + 3 * m + 2))
      (fun p _ => 3 * p.2 + 1) := by
  unfold sqmsQueryProg
  realize [msQueryProg_realizes]
  all_goals
    obtain ⟨x, y, σ, hds_len, hm, hfr, hds, hy, hfit⟩ := h
    try first
      | exact hfit.of_le (by omega)
      | omega
  refine ⟨x, y, σ, hm, ?_, ?_, Or.inl (by omega), Or.inl (by omega),
    hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega)⟩
  · exact sqmsDataValid_of_mem_eq hds fun off hoff => Function.update_of_ne (by omega) _ _
  · intro j hj
    rw [Function.update_of_ne (by omega)]
    exact hy j hj

/-- Admissibility of `sqmsQueryProg` on `Memory.State.init (sqmsQueryInput ds y)`. -/
theorem validHistory_sqmsQueryProg {w : ℕ} {x ds y : List ℕ} {σ : ℕ}
    (hds_len : ds.length = sqmsDataSize x.length σ)
    (hds_valid : SQMSDataValid x σ 3 (Memory.State.init (sqmsQueryInput ds y)).mem)
    (hin : InputFits w (sqmsQueryInput ds y))
    (hfit : Fits w (3 + ds.length + 3 * y.length + 2)) :
    let s0 := Memory.State.init (sqmsQueryInput ds y)
    (Memory.spec w).ValidHistory s0
      ((Memory.spec w).clientHistory s0 (sqmsQueryProg (ds.length, y.length))) := by
  intro s0
  have hfr0 : s0.frontier = 3 + ds.length + y.length := by
    simp [s0, Memory.State.init, sqmsQueryInput]; omega
  have hwf0 : Memory.WellFormed w s0 :=
    Memory.wellFormed_init hin (hfit.of_le (by simp [sqmsQueryInput]; omega))
  unfold sqmsQueryProg; dsimp only
  have halloc : (Memory.spec w).ValidHistory s0
      ((Memory.spec w).clientHistory s0 (Memory.allocDirty (y.length + 1))) := by
    simpa [StateTransitionSpec.clientHistory, Memory.spec, Memory.valid] using
      hfit.of_le (by omega)
  refine validHistory_bind_step halloc ?_
  rw [clientResult_allocDirty, clientState_allocDirty]
  refine validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega)) ?_
  let s1 : Memory.State :=
    ⟨Function.update s0.mem s0.frontier y.length, s0.frontier + (y.length + 1)⟩
  have hwf1 : Memory.WellFormed w s1 :=
    ⟨hfit.of_le (by dsimp only [s1]; omega), fun a => by
      dsimp only [s1]
      by_cases ha : a = s0.frontier
      · subst ha; rw [Function.update_self]; exact hfit.of_le (by omega)
      · rw [Function.update_of_ne ha]; exact hwf0.mem_fits a⟩
  have hds1 : SQMSDataValid x σ 3 s1.mem :=
    sqmsDataValid_of_mem_eq hds_valid fun off hoff => Function.update_of_ne (by omega) _ _
  have hy1 : ∀ j (hj : j < y.length), s1.mem (3 + ds.length + j) = y[j] := fun j hj => by
    dsimp only [s1]; rw [Function.update_of_ne (by omega)]; exact sqmsQuery_state_mem_y hj
  exact validHistory_bind_step
    (validHistory_msQueryProg hwf1 hds1 hy1
      (Or.inl (by omega)) (Or.inl (by omega))
      (by dsimp only [s1]; omega) (by dsimp only [s1]; omega) (by dsimp only [s1]; omega))
    (validHistory_pure _ _ _)

/-! ## Theorem 1 (`main.tex:207-209`): Uniform Standard-Basis Word-RAM Lifting -/

/-- **Theorem 1 (General-alphabet parametric version, `main.tex:207-209`)**: there exists a uniform
pair of width-blind standard-basis Word-RAM programs `(preprocProg, queryProg)` such that:

1. Given any alphabet size `σ ≥ 1` and string `x` over `{1, …, σ}` fitting word size `w`,
   `preprocProg` halts in `O((|x| + 1) * (σ + 1))` steps returning a flat data structure `ds` of
   exact word size `sqmsDataSize |x| σ = 3 + 7 * |x| + |x| * σ`.
2. Given `ds` and any online query string `y` at any word width `w' ≥ w` fitting `ds` and `y`,
   `queryProg` halts in `O(|y| + 1)` steps (completely independent of `|x|` and `σ`) returning
   `sqms x y` (`SQMS_y[0..|y|-1]`), whose maximum equals `longestCommonSqFreeLen x y`. -/
theorem theorem_sqms :
    ∃ r₁ r₂ C₁ C₂ : ℕ, ∃ preprocProg : Program .standard r₁, ∃ queryProg : Program .standard r₂,
      ¬preprocProg.ReadsWidth ∧ ¬queryProg.ReadsWidth ∧
      ∀ (w σ : ℕ) (x : List ℕ),
        1 ≤ σ →
        (∀ a ∈ x, 1 ≤ a ∧ a ≤ σ) →
        Fits w (103 * x.length + x.length * σ + σ + 55) →
        ∃ (ds : List ℕ) (t₁ : ℕ),
          ExecutesList w preprocProg (State.init (sqmsPreprocInput σ x)) ds t₁ ∧
          ds.length = sqmsDataSize x.length σ ∧
          t₁ ≤ C₁ * ((x.length + 1) * (σ + 1)) ∧
          ∀ (w' : ℕ) (y : List ℕ),
            w ≤ w' →
            InputFits w' y →
            Fits w' (3 + ds.length + 3 * y.length + 2) →
            ∃ t₂,
              ExecutesList w' queryProg (State.init (sqmsQueryInput ds y)) (sqms x y) t₂ ∧
              t₂ ≤ C₂ * (y.length + 1) ∧
              longestCommonSqFreeLen x y = (sqms x y).foldl max 0 := by
  obtain ⟨r₁, C₁, pc₁, prog₁, hnw₁, fr₁, _, hexec₁⟩ :=
    sqmsPreprocProg_realizes.exists_standard_basis_init_program_state_from_words (0 : Fin 1)
  obtain ⟨r₂, C₂, pc₂, prog₂, hnw₂, fr₂, _, hexec₂⟩ :=
    sqmsQueryProg_realizes.exists_standard_basis_init_program_state_from_words (0 : Fin 1)
  refine ⟨r₁, r₂, 3600 * (C₁ + 1), 40 * (C₂ + 1), prog₁, prog₂, hnw₁, hnw₂,
    fun w σ x hσ hx hfit => ?_⟩
  set words₁ := sqmsPreprocInput σ x
  have hlayout₁ : ∀ j : Fin 2,
      words₁.getD j.val 0 = WordEncoding.encode (σ, x.length) j := by
    intro j; fin_cases j <;> rfl
  have hlen₁ : 2 ≤ words₁.length := by simp [words₁, sqmsPreprocInput]
  have hfw_len₁ : Fits w (words₁.length + 1) :=
    hfit.of_le (by simp [words₁, sqmsPreprocInput]; omega)
  have hin₁ : InputFits w words₁ := by
    refine ⟨hfit.of_le (by simp [words₁, sqmsPreprocInput]; omega), fun v hv => ?_⟩
    simp only [words₁, sqmsPreprocInput, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hv
    rcases hv with (rfl | rfl) | hvx
    · exact hfit.of_le (by omega)
    · exact hfit.of_le (by omega)
    · exact hfit.of_le (by have := (hx v hvx).2; omega)
  have hfr₀₁ : (Memory.State.init words₁).frontier = 3 + x.length := by
    simp [Memory.State.init, words₁, sqmsPreprocInput]; omega
  have hsafe₁ : 1 ≤ σ ∧ (Memory.State.init words₁).frontier = 3 + x.length ∧
      (∀ i < x.length,
        1 ≤ (Memory.State.init words₁).mem (3 + i) ∧
        (Memory.State.init words₁).mem (3 + i) ≤ σ) ∧
      Fits w (103 * x.length + x.length * σ + σ + 55) :=
    ⟨hσ, hfr₀₁, fun i hi => by
        rw [sqmsPreproc_state_mem_x hi]; exact hx _ (List.getElem_mem hi), hfit⟩
  have hv₁ := validHistory_sqmsPreprocProg hσ hx hfit
  obtain ⟨y₁, steps₁, hrun₁, hhalt₁, hmem₁, _, hsteps₁⟩ :=
    hexec₁ w (σ, x.length) words₁ hlayout₁ hlen₁ hfw_len₁ hin₁ hsafe₁ hv₁
  have hwf₀₁ : Memory.WellFormed w (Memory.State.init words₁) :=
    Memory.wellFormed_init hin₁ hfw_len₁
  have hwf₁ : Memory.WellFormed w
      ((Memory.spec 0).clientState (Memory.State.init words₁) (sqmsPreprocProg (σ, x.length))) := by
    have h := wellFormed_clientState hwf₀₁ hv₁; rwa [clientState_width] at h
  have hspec₁ := sqmsPreprocProg_spec hσ hx
  set outV₁ := (Memory.spec 0).clientResult (Memory.State.init words₁)
    (sqmsPreprocProg (σ, x.length))
  set s₁' := (Memory.spec 0).clientState (Memory.State.init words₁)
    (sqmsPreprocProg (σ, x.length))
  have hy₁_mem : y₁.mem = s₁'.mem := by
    have := congrArg Memory.State.mem hmem₁
    rwa [clientState_width] at this
  set ds := memList s₁'.mem (outV₁ + 1) (sqmsDataSize x.length σ)
  have hds_len : ds.length = sqmsDataSize x.length σ := memList_length _ _ _
  have houtList₁ : outputList y₁.mem outV₁ = ds := by
    rw [outputList_eq_iff, hy₁_mem]
    refine ⟨by rw [hds_len]; exact hspec₁.2.1, fun i => ?_⟩
    change s₁'.mem (outV₁ + 1 + i.val) = ds[i.val]
    rw [memList_getElem]
  have hhalt₁' : step w prog₁ ⟨pc₁, y₁⟩ = .halt outV₁ := by
    simpa [WordEncoding.encode, clientResult_width] using hhalt₁
  have houtV₁_eq : outV₁ = 3 + x.length := hspec₁.1
  have hds_sz : sqmsDataSize x.length σ = 3 + 7 * x.length + x.length * σ := rfl
  have hfit_out₁ : Fits w (outV₁ + ds.length) :=
    hfit.of_le (by rw [houtV₁_eq, hds_len]; omega)
  have hexecList₁ : ExecutesList w prog₁ (State.init words₁) ds (steps₁ + 1) :=
    ⟨⟨pc₁, y₁⟩, steps₁, outV₁, hrun₁, hhalt₁', houtList₁, hfit_out₁, rfl⟩
  have ht₁_bd : steps₁ + 1 ≤ 3600 * (C₁ + 1) * ((x.length + 1) * (σ + 1)) := by
    dsimp only at hsteps₁
    have hmc₁ : memoryCost (sqmsPreprocProg (σ, x.length)) (Memory.State.init words₁) ≤
        2530 * x.length + 56 * σ + x.length * σ + 925 := hspec₁.2.2.2
    have hlin₁ : memoryCost (sqmsPreprocProg (σ, x.length)) (Memory.State.init words₁) +
        (96 * x.length + 34) + 1 ≤ 3599 * ((x.length + 1) * (σ + 1)) := by nlinarith
    have hmul₁ : C₁ * (memoryCost (sqmsPreprocProg (σ, x.length)) (Memory.State.init words₁) +
        (96 * x.length + 34) + 1) ≤ C₁ * (3599 * ((x.length + 1) * (σ + 1))) :=
      Nat.mul_le_mul_left C₁ hlin₁
    have hpos₁ : 1 ≤ (x.length + 1) * (σ + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hsplit₁ : 3600 * (C₁ + 1) * ((x.length + 1) * (σ + 1)) =
        C₁ * (3599 * ((x.length + 1) * (σ + 1))) +
        (C₁ + 3600) * ((x.length + 1) * (σ + 1)) := by ring
    have hrem₁ : 1 ≤ (C₁ + 3600) * ((x.length + 1) * (σ + 1)) := Nat.mul_pos (by omega) hpos₁
    omega
  refine ⟨ds, steps₁ + 1, hexecList₁, hds_len, ht₁_bd, fun w' y hww' hy_in hfit' => ?_⟩
  set words₂ := sqmsQueryInput ds y
  have hlayout₂ : ∀ j : Fin 2,
      words₂.getD j.val 0 = WordEncoding.encode (ds.length, y.length) j := by
    intro j; fin_cases j <;> rfl
  have hlen₂ : 2 ≤ words₂.length := by simp [words₂, sqmsQueryInput]
  have hfw_len₂ : Fits w' (words₂.length + 1) :=
    hfit'.of_le (by simp [words₂, sqmsQueryInput]; omega)
  have hin₂ : InputFits w' words₂ := by
    refine ⟨hfit'.of_le (by simp [words₂, sqmsQueryInput]; omega), fun v hv => ?_⟩
    simp only [words₂, sqmsQueryInput, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hv
    rcases hv with ((rfl | rfl) | hvds) | hvy
    · exact hfit'.of_le (by omega)
    · exact hfit'.of_le (by omega)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvds
      dsimp only [ds]
      rw [memList_getElem]
      exact (hwf₁.mem_fits (outV₁ + 1 + i)).mono hww'
    · exact hy_in.2 v hvy
  have hds_valid₂ : SQMSDataValid x σ 3 (Memory.State.init words₂).mem :=
    sqmsDataValid_of_mem_eq hspec₁.2.2.1 fun off hoff => by
      rw [sqmsQuery_state_mem_ds (by omega : off < ds.length)]
      simp only [ds, memList_getElem]; rfl
  have hfr₀₂ : (Memory.State.init words₂).frontier = 3 + ds.length + y.length := by
    simp [Memory.State.init, words₂, sqmsQueryInput]; omega
  have hsafe₂ : ∃ (x' y' : List ℕ) (σ' : ℕ),
      ds.length = sqmsDataSize x'.length σ' ∧ y'.length = y.length ∧
      (Memory.State.init words₂).frontier = 3 + ds.length + y.length ∧
      SQMSDataValid x' σ' 3 (Memory.State.init words₂).mem ∧
      (∀ j (hj : j < y'.length), (Memory.State.init words₂).mem (3 + ds.length + j) = y'[j]) ∧
      Fits w' (3 + ds.length + 3 * y.length + 2) :=
    ⟨x, y, σ, hds_len, rfl, hfr₀₂, hds_valid₂, fun j hj => sqmsQuery_state_mem_y hj, hfit'⟩
  have hv₂ := validHistory_sqmsQueryProg hds_len hds_valid₂ hin₂ hfit'
  obtain ⟨y₂, steps₂, hrun₂, hhalt₂, hmem₂, _, hsteps₂⟩ :=
    hexec₂ w' (ds.length, y.length) words₂ hlayout₂ hlen₂ hfw_len₂ hin₂ hsafe₂ hv₂
  have hspec₂ := sqmsQueryProg_spec hds_len hds_valid₂
  set outV₂ := (Memory.spec 0).clientResult (Memory.State.init words₂)
    (sqmsQueryProg (ds.length, y.length))
  set s₂' := (Memory.spec 0).clientState (Memory.State.init words₂)
    (sqmsQueryProg (ds.length, y.length))
  have hy₂_mem : y₂.mem = s₂'.mem := by
    have := congrArg Memory.State.mem hmem₂
    rwa [clientState_width] at this
  have houtList₂ : outputList y₂.mem outV₂ = sqms x y := by
    rw [hy₂_mem]; exact hspec₂.2.1
  have hhalt₂' : step w' prog₂ ⟨pc₂, y₂⟩ = .halt outV₂ := by
    simpa [WordEncoding.encode, clientResult_width] using hhalt₂
  have houtV₂_eq : outV₂ = 3 + ds.length + y.length := hspec₂.1
  have hfit_out₂ : Fits w' (outV₂ + (sqms x y).length) :=
    hfit'.of_le (by rw [houtV₂_eq, length_sqms]; omega)
  have hexecList₂ : ExecutesList w' prog₂ (State.init words₂) (sqms x y) (steps₂ + 1) :=
    ⟨⟨pc₂, y₂⟩, steps₂, outV₂, hrun₂, hhalt₂', houtList₂, hfit_out₂, rfl⟩
  have ht₂_bd : steps₂ + 1 ≤ 40 * (C₂ + 1) * (y.length + 1) := by
    dsimp only at hsteps₂
    have hmc₂ : memoryCost (sqmsQueryProg (ds.length, y.length)) (Memory.State.init words₂) ≤
        30 * y.length + 14 := hspec₂.2.2
    have hlin₂ : memoryCost (sqmsQueryProg (ds.length, y.length)) (Memory.State.init words₂) +
        (3 * y.length + 1) + 1 ≤ 39 * (y.length + 1) := by omega
    have hmul₂ : C₂ * (memoryCost (sqmsQueryProg (ds.length, y.length))
        (Memory.State.init words₂) + (3 * y.length + 1) + 1) ≤
        C₂ * (39 * (y.length + 1)) := Nat.mul_le_mul_left C₂ hlin₂
    have hsplit₂ : 40 * (C₂ + 1) * (y.length + 1) =
        C₂ * (39 * (y.length + 1)) + (C₂ + 40) * (y.length + 1) := by ring
    have hrem₂ : 1 ≤ (C₂ + 40) * (y.length + 1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
    omega
  exact ⟨steps₂ + 1, hexecList₂, ht₂_bd, longestCommonSqFreeLen_eq_max_sqms x y⟩

/-- **Theorem 1 (`main.tex:207-209`, constant alphabet `σ = O(1)`)**: for any fixed alphabet size
`σ ≥ 1`, there exist uniform, width-blind Word-RAM preprocessing and online query programs that
construct a data structure `ds` of size `O(|x| + 1)` in `O(|x| + 1)` time and answer every online
`SQMS_y` query in `O(|y| + 1)` time. -/
theorem theorem_sqms_const_alphabet (σ : ℕ) (hσ : 1 ≤ σ) :
    ∃ r₁ r₂ C₁ C₂ S : ℕ, ∃ preprocProg : Program .standard r₁, ∃ queryProg : Program .standard r₂,
      ¬preprocProg.ReadsWidth ∧ ¬queryProg.ReadsWidth ∧
      ∀ (w : ℕ) (x : List ℕ),
        (∀ a ∈ x, 1 ≤ a ∧ a ≤ σ) →
        Fits w (103 * x.length + x.length * σ + σ + 55) →
        ∃ (ds : List ℕ) (t₁ : ℕ),
          ExecutesList w preprocProg (State.init (sqmsPreprocInput σ x)) ds t₁ ∧
          ds.length ≤ S * (x.length + 1) ∧
          t₁ ≤ C₁ * (x.length + 1) ∧
          ∀ (w' : ℕ) (y : List ℕ),
            w ≤ w' →
            InputFits w' y →
            Fits w' (3 + ds.length + 3 * y.length + 2) →
            ∃ t₂,
              ExecutesList w' queryProg (State.init (sqmsQueryInput ds y)) (sqms x y) t₂ ∧
              t₂ ≤ C₂ * (y.length + 1) ∧
              longestCommonSqFreeLen x y = (sqms x y).foldl max 0 := by
  obtain ⟨r₁, r₂, C₁, C₂, p₁, p₂, hnw₁, hnw₂, h⟩ := theorem_sqms
  refine ⟨r₁, r₂, C₁ * (σ + 1), C₂, σ + 8, p₁, p₂, hnw₁, hnw₂, fun w x hx hfit => ?_⟩
  obtain ⟨ds, t₁, hex₁, hlen, ht₁, hq⟩ := h w σ x hσ hx hfit
  refine ⟨ds, t₁, hex₁, ?_, by rw [Nat.mul_assoc, Nat.mul_comm (σ + 1)]; exact ht₁, hq⟩
  rw [hlen]
  have hds_sz : sqmsDataSize x.length σ = 3 + 7 * x.length + x.length * σ := rfl
  have hmul : (σ + 8) * (x.length + 1) = x.length * σ + 8 * x.length + σ + 8 := by ring
  omega

end Papers.arxiv_1810_02099

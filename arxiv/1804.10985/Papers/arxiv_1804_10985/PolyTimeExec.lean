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

public import Papers.arxiv_1804_10985.Algorithm
public import Papers.arxiv_1804_10985.KhachiyanPolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Executable VASS Algorithms and Functional Correctness

Defines concrete binary-encoded VASS instances (`VASSInstance`, `encVASS`), positive-length
reachability matrices (`posReachMat`), rational LP reductions (`rfLP`, `posQRFLP`, `rankTransLP`),
and the executable deciders (`linearVASSDecide`, `posQRFVASSDecide`) and lockstep Algorithm 1
realization (`algoMainExec`) for `arXiv:1804.10985`. Proves exact functional equivalence against
the mathematical specifications (`linearVASSLang`, `positiveQRFVASSLang`, `classifyVASS`).
Polynomial-time Turing-machine certificates are proved in `Papers.arxiv_1804_10985.PolyTime`.

## Main definitions

* `Papers.arxiv_1804_10985.VASSInstance`, `Papers.arxiv_1804_10985.encVASS`,
  `Papers.arxiv_1804_10985.VASSInstance.Valid`, `Papers.arxiv_1804_10985.VASSInstance.toVASS`:
  concrete binary-encoded VASS syntax and realization.
* `Papers.arxiv_1804_10985.encAlgoOutput`: binary encoding of `AlgoOutput`.
* `Papers.arxiv_1804_10985.linearVASSLang`, `Papers.arxiv_1804_10985.positiveQRFVASSLang`:
  formal decision languages for linear termination complexity and positive QRF existence.
* `Papers.arxiv_1804_10985.linearVASSDecide`, `Papers.arxiv_1804_10985.posQRFVASSDecide`,
  `Papers.arxiv_1804_10985.algoMainExec`: executable algorithms using `ellipsoidDecide`.

## Main results

* `Papers.arxiv_1804_10985.linearVASSDecide_eq_true_iff`: exact soundness and completeness of
  `linearVASSDecide` for `linearVASSLang`.
* `Papers.arxiv_1804_10985.posQRFVASSDecide_eq_true_iff`: exact soundness and completeness of
  `posQRFVASSDecide` for `positiveQRFVASSLang`.
* `Papers.arxiv_1804_10985.algoMainExec_eq_classifyVASS`: exact functional agreement between
  `algoMainExec` and `classifyVASS` on every strongly connected valid VASS.
-/

public section

namespace Papers.arxiv_1804_10985

open Cslib.Complexity Cslib.Complexity.LPFeasibility Finset Turing.MultiTapeTM VASS

/-! ### Binary-Encoded VASS Instances and Output Encoding -/

/-- A concrete transition tuple `(src, update, dst)` with binary integer updates. -/
abbrev TransTuple := ℕ × List ℤ × ℕ

/-- Concrete binary-encoded VASS input `(d, |Q|, T)` (`main.tex:523-532`), where counter update
vectors are encoded in binary (`encIntBin`). -/
@[ext]
structure VASSInstance where
  /-- Dimension `d` (number of counters). -/
  dim : ℕ
  /-- Number of control states `|Q|`. -/
  numStates : ℕ
  /-- List of transitions `(src, update, dst)`. -/
  transitions : List TransTuple
  deriving DecidableEq

/-- Canonical encoding of a single transition tuple `(src, update, dst)` with binary updates. -/
@[expose] def encTransTuple : TransTuple ↪ List Bool :=
  encPair encUnary (encPair (encList encIntBin) encUnary)

/-- Canonical encoding of `VASSInstance` (`main.tex:532`: counter updates written in binary). -/
enc_structure encVASS : VASSInstance where
  dim : encUnary, numStates : encUnary, transitions : (encList encTransTuple)

/-- Canonical encoding of `AlgoOutput` via `Option (ℕ × Bool)` (`none` for `"non-terminating"`,
`some (k, tight)` for `(k, tight)` with degree `k` in unary). -/
@[expose] def encAlgoOutput : AlgoOutput ↪ List Bool :=
  (⟨fun
      | .nonTerminating => none
      | .bound k tight => some (k, tight),
    by
      intro a b h
      cases a <;> cases b <;> simp_all⟩ : AlgoOutput ↪ Option (ℕ × Bool)).trans
    (encOption (encPair encUnary encBool))

/-- Characterization of `encAlgoOutput` on `.nonTerminating`. -/
theorem encAlgoOutput_nonTerminating :
    encAlgoOutput .nonTerminating = encOption (encPair encUnary encBool) none := rfl

/-- Characterization of `encAlgoOutput` on `.bound k tight`. -/
theorem encAlgoOutput_bound (k : ℕ) (tight : Bool) :
    encAlgoOutput (.bound k tight) = encOption (encPair encUnary encBool) (some (k, tight)) := rfl

/-- Validity of a `VASSInstance` matching Definition `def-VASS` (`main.tex:523-530`) and the
standing dimension hypothesis `d ≥ 1`. -/
@[expose] def VASSInstance.Valid (I : VASSInstance) : Prop :=
  1 ≤ I.dim ∧ 1 ≤ I.numStates ∧
  (∀ t ∈ I.transitions, t.1 < I.numStates ∧ t.2.2 < I.numStates ∧ t.2.1.length = I.dim) ∧
  (∀ q < I.numStates, ∃ t ∈ I.transitions, t.1 = q)

/-- Convert a valid transition tuple `(src, update, dst)` to a `Transition d (Fin m)`. -/
@[expose] def tupleToTrans {d m : ℕ} (t : TransTuple) (h1 : t.1 < m) (h2 : t.2.2 < m) :
    Transition d (Fin m) :=
  ⟨⟨t.1, h1⟩, fun i => t.2.1.getD i.1 0, ⟨t.2.2, h2⟩⟩

/-- Convert a list of valid transition tuples into a `Finset (Transition d (Fin m))`. -/
@[expose] def edgesToFinset {d m : ℕ} (edges : List TransTuple)
    (h : ∀ t ∈ edges, t.1 < m ∧ t.2.2 < m) : Finset (Transition d (Fin m)) :=
  (edges.attach.map fun ⟨t, ht⟩ => tupleToTrans t (h t ht).1 (h t ht).2).toFinset

/-- Realize a valid `VASSInstance` as a `VASS I.dim (Fin I.numStates)`. -/
@[expose] def VASSInstance.toVASS (I : VASSInstance) (h : I.Valid) :
    VASS I.dim (Fin I.numStates) where
  states := Finset.univ
  states_nonempty := ⟨⟨0, h.2.1⟩, Finset.mem_univ _⟩
  transitions := edgesToFinset I.transitions fun t ht => ⟨(h.2.2.1 t ht).1, (h.2.2.1 t ht).2.1⟩
  src_mem := fun _ _ => Finset.mem_univ _
  dst_mem := fun _ _ => Finset.mem_univ _
  out_exists := fun q _ => by
    obtain ⟨t, htMem, htSrc⟩ := h.2.2.2 q.1 q.2
    refine ⟨tupleToTrans t (h.2.2.1 t htMem).1 (h.2.2.1 t htMem).2.1, ?_, Fin.ext htSrc⟩
    simp only [edgesToFinset, List.mem_toFinset, List.mem_map, List.mem_attach, true_and,
      Subtype.exists]
    exact ⟨t, htMem, rfl⟩

/-- Formal language of valid binary-encoded VASS instances with linear termination complexity
(`coro:lin-polytime`, `main.tex:843-848`). -/
@[expose] def linearVASSLang : Set VASSInstance :=
  { I | ∃ hV : I.Valid, IsBigO (I.toVASS hV).termComplexity id }

/-- Formal language of valid binary-encoded VASS instances admitting a positive QRF
(`lem:positive-QRF-check`, `main.tex:1141-1144`). -/
@[expose] def positiveQRFVASSLang : Set VASSInstance :=
  { I | ∃ hV : I.Valid,
      ∃ f : LinearMapVASS I.dim (Fin I.numStates), f.IsQRF (I.toVASS hV) ∧ f.IsPositive }

/-- Membership characterization for `edgesToFinset`. -/
theorem mem_edgesToFinset_iff {d m : ℕ} {edges : List TransTuple}
    (h : ∀ t ∈ edges, t.1 < m ∧ t.2.2 < m) {e : Transition d (Fin m)} :
    e ∈ edgesToFinset edges h ↔
      ∃ (t : TransTuple) (ht : t ∈ edges), tupleToTrans t (h t ht).1 (h t ht).2 = e := by
  simp only [edgesToFinset, List.mem_toFinset, List.mem_map, List.mem_attach, true_and,
    Subtype.exists]

private theorem tupleToTrans_mem_edgesToFinset {d m : ℕ} {edges : List TransTuple}
    (h : ∀ t ∈ edges, t.1 < m ∧ t.2.2 < m) {t : TransTuple} (ht : t ∈ edges) :
    tupleToTrans (d := d) t (h t ht).1 (h t ht).2 ∈ edgesToFinset (d := d) edges h :=
  (mem_edgesToFinset_iff h).mpr ⟨t, ht, rfl⟩

/-! ### Validity Check and Positive-Length Reachability -/

/-- Boolean decider for `VASSInstance.Valid`. -/
@[expose] def validVASSDecide (I : VASSInstance) : Bool :=
  decide (1 ≤ I.dim) && decide (1 ≤ I.numStates) &&
    (I.transitions.all fun t =>
      decide (t.1 < I.numStates) && decide (t.2.2 < I.numStates) && (t.2.1.length == I.dim)) &&
    ((List.range I.numStates).all fun q => I.transitions.any fun t => t.1 == q)

private theorem validVASSDecide_eq_true_iff (I : VASSInstance) :
    validVASSDecide I = true ↔ I.Valid := by
  simp only [validVASSDecide, VASSInstance.Valid, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, fun t ht => ⟨(h3 t ht).1.1, (h3 t ht).1.2, (h3 t ht).2⟩, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, fun t ht => ⟨⟨(h3 t ht).1, (h3 t ht).2.1⟩, (h3 t ht).2.2⟩⟩, h4⟩

/-- One-step adjacency matrix on `Fin m` for a transition list `edges`. -/
@[expose] def adj1 (m : ℕ) (edges : List TransTuple) : List (List Bool) :=
  (List.range m).map fun u =>
    (List.range m).map fun v =>
      edges.any fun t => (t.1 == u) && (t.2.2 == v)

/-- One Boolean transitive-closure step `R' = R ∨ (R · A)` of dimension `m × m`. -/
@[expose] def boolMatStep (m : ℕ) (A R : List (List Bool)) : List (List Bool) :=
  (List.range m).map fun u =>
    (List.range m).map fun v =>
      (R.getD u []).getD v false ||
        (List.range m).any fun w => (R.getD u []).getD w false && (A.getD w []).getD v false

/-- Positive-length reachability matrix on `Fin m` computed by `m` Boolean matrix steps. -/
@[expose] def posReachMat (m : ℕ) (edges : List TransTuple) : List (List Bool) :=
  let A := adj1 m edges
  (boolMatStep m A)^[m] A

/-- Every iterate of `boolMatStep` starting from `adj1 m edges` is an `m × m` Boolean matrix. -/
theorem posReachIter_dims (m : ℕ) (edges : List TransTuple) (i : ℕ) :
    let R := (boolMatStep m (adj1 m edges))^[i] (adj1 m edges)
    R.length = m ∧ ∀ row ∈ R, row.length = m := by
  cases i with
  | zero =>
    refine ⟨by simp [adj1], fun row hr => ?_⟩
    rcases List.mem_map.mp hr with ⟨_, _, rfl⟩
    simp
  | succ i =>
    dsimp only
    rw [Function.iterate_succ_apply']
    refine ⟨by simp [boolMatStep], fun row hr => ?_⟩
    rcases List.mem_map.mp hr with ⟨_, _, rfl⟩
    simp

private theorem getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

private theorem getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) (i : ℕ)
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  by_cases hlt : i < l₁.length + l₂.length
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; exact hlt),
      List.getElem_append_right hi, List.getD_eq_getElem _ _ (by omega)]
  · rw [List.getD_eq_default _ _ (by rw [List.length_append]; omega),
      List.getD_eq_default _ _ (by omega)]

private theorem adj1_getD_iff {d m : ℕ} {edges : List TransTuple}
    (h : ∀ t ∈ edges, t.1 < m ∧ t.2.2 < m) (u v : Fin m) :
    ((adj1 m edges).getD u.1 []).getD v.1 false = true ↔
      ∃ e ∈ edgesToFinset (d := d) edges h, e.src = u ∧ e.dst = v := by
  dsimp only [adj1]
  rw [getD_map_range m _ [] u.2, getD_map_range m _ false v.2]
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨t, ht, h1, h2⟩
    refine ⟨tupleToTrans t (h t ht).1 (h t ht).2,
      tupleToTrans_mem_edgesToFinset (d := d) h ht, Fin.ext h1, Fin.ext h2⟩
  · rintro ⟨e, he, hsrc, hdst⟩
    rcases (mem_edgesToFinset_iff h).mp he with ⟨t, ht, rfl⟩
    exact ⟨t, ht, congrArg Fin.val hsrc, congrArg Fin.val hdst⟩

private theorem posReachIter_getD_iff {d m : ℕ} {edges : List TransTuple}
    (h : ∀ t ∈ edges, t.1 < m ∧ t.2.2 < m) (k : ℕ) (u v : Fin m) :
    (((boolMatStep m (adj1 m edges))^[k] (adj1 m edges)).getD u.1 []).getD v.1 false = true ↔
      ∃ l : List (Transition d (Fin m)),
        1 ≤ l.length ∧ l.length ≤ k + 1 ∧ (∀ e ∈ l, e ∈ edgesToFinset edges h) ∧
          IsChainFrom u l ∧ chainEnd u l = v := by
  induction k generalizing v with
  | zero =>
    simp only [Function.iterate_zero, id_eq, adj1_getD_iff (d := d) h u v]
    constructor
    · rintro ⟨e, he, hsrc, hdst⟩
      refine ⟨[e], le_rfl, le_rfl, fun x hx => by rw [List.mem_singleton.mp hx]; exact he,
        ⟨hsrc, trivial⟩, hdst⟩
    · rintro ⟨l, h1, h2, hmem, hch, hend⟩
      cases l with
      | nil => simp at h1
      | cons e es =>
        cases es with
        | nil => exact ⟨e, hmem e List.mem_cons_self, hch.1, hend⟩
        | cons _ _ => simp at h2
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set R := (boolMatStep m (adj1 m edges))^[k] (adj1 m edges)
    dsimp only [boolMatStep]
    rw [getD_map_range m _ [] u.2, getD_map_range m _ false v.2]
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro (hR | ⟨w, hw, hRw, hAwv⟩)
      · obtain ⟨l, h1, h2, hmem, hch, hend⟩ := (ih v).mp hR
        exact ⟨l, h1, by omega, hmem, hch, hend⟩
      · obtain ⟨l, h1, h2, hmem, hch, hend⟩ := (ih ⟨w, hw⟩).mp hRw
        obtain ⟨e, he, hsrc, hdst⟩ := (adj1_getD_iff (d := d) h ⟨w, hw⟩ v).mp hAwv
        refine ⟨l ++ [e], by simp, by simp; omega, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact hmem x hx1
          · rw [List.mem_singleton.mp hx2]; exact he
        · exact isChainFrom_append.mpr ⟨hch, ⟨hsrc.trans hend.symm, trivial⟩⟩
        · rw [chainEnd_append, hend]; exact hdst
    · rintro ⟨l, h1, h2, hmem, hch, hend⟩
      by_cases hle : l.length ≤ k + 1
      · exact Or.inl ((ih v).mpr ⟨l, h1, hle, hmem, hch, hend⟩)
      · right
        have hlen2 : 2 ≤ l.length := by omega
        have hne : l ≠ [] := fun h0 => by simp [h0] at hlen2
        let l₁ := l.dropLast
        let e := l.getLast hne
        have hsplit : l = l₁ ++ [e] := (List.dropLast_append_getLast hne).symm
        have hl₁len : l₁.length = l.length - 1 := List.length_dropLast
        have hchSplit := isChainFrom_append.mp (hsplit ▸ hch)
        let w : Fin m := chainEnd u l₁
        have hendSplit : chainEnd w [e] = v := by
          have := congrArg (chainEnd u) hsplit
          rw [chainEnd_append] at this
          exact this.symm.trans hend
        refine ⟨w.1, w.2, (ih w).mpr ⟨l₁, by omega, by omega, ?_, hchSplit.1, rfl⟩,
          (adj1_getD_iff (d := d) h w v).mpr ⟨e, hmem e (List.getLast_mem hne),
            hchSplit.2.1, hendSplit⟩⟩
        intro x hx
        exact hmem x (hsplit ▸ List.mem_append_left _ hx)

private theorem posReachesIn_iff_short_chain {d m : ℕ} {T' : Finset (Transition d (Fin m))}
    (u v : Fin m) :
    PosReachesIn Finset.univ T' u v ↔
      ∃ l : List (Transition d (Fin m)),
        1 ≤ l.length ∧ l.length ≤ m ∧ (∀ e ∈ l, e ∈ T') ∧ IsChainFrom u l ∧ chainEnd u l = v := by
  constructor
  · rintro ⟨_, _, l, h1, hmem, hch, hend⟩
    suffices hshort : ∀ N (l : List (Transition d (Fin m))),
        l.length ≤ N → 1 ≤ l.length → (∀ e ∈ l, e ∈ T') → IsChainFrom u l → chainEnd u l = v →
        ∃ l' : List (Transition d (Fin m)),
          1 ≤ l'.length ∧ l'.length ≤ m ∧ (∀ e ∈ l', e ∈ T') ∧
            IsChainFrom u l' ∧ chainEnd u l' = v from
      hshort l.length l le_rfl h1 (fun e he => (hmem e he).1) hch hend
    intro N
    induction N with
    | zero => intro l hN h1; omega
    | succ N ih =>
      intro l hN h1 hmem' hch' hend'
      by_cases hle : l.length ≤ m
      · exact ⟨l, h1, hle, hmem', hch', hend'⟩
      · have hmLt : m < l.length := Nat.lt_of_not_ge hle
        let f : Fin (m + 1) → Fin m := fun i => chainEnd u (l.take (i.1 + 1))
        have hcard : Fintype.card (Fin m) < Fintype.card (Fin (m + 1)) := by simp
        obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
        have hab' : a.1 < b.1 ∨ b.1 < a.1 := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab)
        have hpair : ∃ p q : ℕ, p < q ∧ q ≤ l.length ∧ 1 ≤ p ∧
            chainEnd u (l.take p) = chainEnd u (l.take q) := by
          rcases hab' with hlt | hlt
          · exact ⟨a.1 + 1, b.1 + 1, by omega, by omega, by omega, hfab⟩
          · exact ⟨b.1 + 1, a.1 + 1, by omega, by omega, by omega, hfab.symm⟩
        rcases hpair with ⟨p, q, hpq, hql, hp1, heqEnd⟩
        let l' := l.take p ++ l.drop q
        have hlen' : l'.length = p + (l.length - q) := by
          simp only [l', List.length_append, List.length_take, List.length_drop]
          omega
        have hchDrop : IsChainFrom (chainEnd u (l.take q)) (l.drop q) := by
          have h := isChainFrom_append.mp ((List.take_append_drop q l).symm ▸ hch')
          exact h.2
        have hendDrop : chainEnd (chainEnd u (l.take q)) (l.drop q) = v := by
          have h := congrArg (chainEnd u) (List.take_append_drop q l)
          rw [chainEnd_append] at h
          exact h.trans hend'
        refine ih l' (by omega) (by omega) ?_ ?_ ?_
        · intro e he
          rcases List.mem_append.mp he with he1 | he2
          · exact hmem' e (List.mem_of_mem_take he1)
          · exact hmem' e (List.mem_of_mem_drop he2)
        · exact isChainFrom_append.mpr ⟨isChainFrom_take p hch', heqEnd.symm ▸ hchDrop⟩
        · rw [chainEnd_append, heqEnd, hendDrop]
  · rintro ⟨l, h1, _, hmem, hch, hend⟩
    exact ⟨Finset.mem_univ u, Finset.mem_univ v, l, h1,
      fun e he => ⟨hmem e he, Finset.mem_univ _, Finset.mem_univ _⟩, hch, hend⟩

private theorem posReachMat_getD_iff {d m : ℕ} {edges : List TransTuple}
    (h : ∀ t ∈ edges, t.1 < m ∧ t.2.2 < m) (u v : Fin m) :
    ((posReachMat m edges).getD u.1 []).getD v.1 false = true ↔
      PosReachesIn Finset.univ (edgesToFinset (d := d) edges h) u v := by
  rw [posReachMat, posReachIter_getD_iff (d := d) h m u v, posReachesIn_iff_short_chain u v]
  constructor
  · rintro ⟨l, h1, _, hmem, hch, hend⟩
    exact (posReachesIn_iff_short_chain u v).mp
      ⟨Finset.mem_univ u, Finset.mem_univ v, l, h1,
        fun e he => ⟨hmem e he, Finset.mem_univ _, Finset.mem_univ _⟩, hch, hend⟩
  · rintro ⟨l, h1, h2, hmem, hch, hend⟩
    exact ⟨l, h1, by omega, hmem, hch, hend⟩

private theorem posReachMat_getD_nat_iff {d m : ℕ} {edges : List TransTuple}
    (h : ∀ t ∈ edges, t.1 < m ∧ t.2.2 < m) {u v : ℕ} (hu : u < m) (hv : v < m) :
    ((posReachMat m edges).getD u []).getD v false = true ↔
      PosReachesIn Finset.univ (edgesToFinset (d := d) edges h) ⟨u, hu⟩ ⟨v, hv⟩ :=
  posReachMat_getD_iff (d := d) h ⟨u, hu⟩ ⟨v, hv⟩

/-! ### Rational LP Constructions for RF, Positive QRF, and Single-Transition Ranking -/

/-- Inequality `∑_i u_i r_i + w(dst) - w(src) ≤ b` over variables `[r_0, ..., r_{d-1}, w_0, ...,
w_{m-1}]`. -/
@[expose] def transIneq (d m : ℕ) (t : TransTuple) (b : ℤ) : LinearInequality :=
  let uPart : List ℤ := (List.range d).map fun i => t.2.1.getD i 0
  let wPart : List ℤ := (List.range m).map fun q =>
    (if q == t.2.2 then (1 : ℤ) else 0) - (if q == t.1 then (1 : ℤ) else 0)
  ⟨uPart ++ wPart, b⟩

/-- Lower-bound inequalities `-r_i ≤ b` (i.e. `r_i ≥ -b`) for `0 ≤ i < d`. -/
@[expose] def normalLowerIneqs (d : ℕ) (b : ℤ) : List LinearInequality :=
  (List.range d).map fun i =>
    ⟨(List.range d).map fun j => if i == j then (-1 : ℤ) else 0, b⟩

/-- LP system encoding existence of a ranking function (`f.IsRF`) for edges `edges`. -/
@[expose] def rfLP (d m : ℕ) (edges : List TransTuple) : List LinearInequality :=
  normalLowerIneqs d 0 ++ edges.map fun t => transIneq d m t (-1)

/-- LP system encoding existence of a positive QRF (`r_i ≥ 1`, `delta t ≤ 0`) for `edges`. -/
@[expose] def posQRFLP (d m : ℕ) (edges : List TransTuple) : List LinearInequality :=
  normalLowerIneqs d (-1) ++ edges.map fun t => transIneq d m t 0

/-- LP system encoding existence of a QRF for `edges` that ranks `t₀`
(`r_i ≥ 0`, `delta t₀ ≤ -1`, `∀ t ∈ edges, delta t ≤ 0`). -/
@[expose] def rankTransLP (d m : ℕ) (edges : List TransTuple) (t₀ : TransTuple) :
    List LinearInequality :=
  normalLowerIneqs d 0 ++ transIneq d m t₀ (-1) :: edges.map fun t => transIneq d m t 0

private def linearMapOfVec (d m : ℕ) (x : ℕ → ℚ) : LinearMapVASS d (Fin m) where
  normal := fun i => x i.1
  weight := fun q => x (d + q.1)

private def vecOfLinearMap {d m : ℕ} (f : LinearMapVASS d (Fin m)) : ℕ → ℚ := fun j =>
  if h1 : j < d then f.normal ⟨j, h1⟩
  else if h2 : j - d < m then f.weight ⟨j - d, h2⟩
  else 0

private theorem linearMapOfVec_vecOfLinearMap {d m : ℕ} (f : LinearMapVASS d (Fin m)) :
    linearMapOfVec d m (vecOfLinearMap f) = f := by
  ext i
  · simp [linearMapOfVec, vecOfLinearMap]
  · simp only [linearMapOfVec, vecOfLinearMap, show ¬(d + i.1 < d) by omega, ↓reduceDIte,
      Nat.add_sub_cancel_left, i.2]

private theorem eval_normalLowerIneqs_iff (d : ℕ) (b : ℤ) (x : ℕ → ℚ) :
    (∀ c ∈ normalLowerIneqs d b,
      ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * x j ≤ (c.bound : ℚ)) ↔
      ∀ i : Fin d, -(b : ℚ) ≤ x i.1 := by
  simp only [normalLowerIneqs, List.mem_map, List.mem_range]
  constructor
  · intro h i
    have hi := h _ ⟨i.1, i.2, rfl⟩
    simp only [List.length_map, List.length_range] at hi
    have hsum : ∑ j ∈ Finset.range d,
        ((((List.range d).map fun k => if i.1 == k then (-1 : ℤ) else 0).getD j 0 : ℤ) : ℚ) *
          x j = -x i.1 := by
      have hcongr : ∑ j ∈ Finset.range d,
          ((((List.range d).map fun k => if i.1 == k then (-1 : ℤ) else 0).getD j 0 : ℤ) : ℚ) *
            x j = ∑ j ∈ Finset.range d, if j = i.1 then -x j else 0 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [getD_map_range d _ 0 (Finset.mem_range.mp hj)]
        by_cases hji : j = i.1
        · subst hji; simp
        · have : (i.1 == j) = false := beq_false_of_ne (Ne.symm hji)
          simp [hji, this]
      rw [hcongr, Finset.sum_ite_eq' (Finset.range d) i.1]
      simp [Finset.mem_range.mpr i.2]
    rw [hsum] at hi
    linarith
  · rintro h _ ⟨i, hi, rfl⟩
    simp only [List.length_map, List.length_range]
    have hsum : ∑ j ∈ Finset.range d,
        ((((List.range d).map fun k => if i == k then (-1 : ℤ) else 0).getD j 0 : ℤ) : ℚ) *
          x j = -x i := by
      have hcongr : ∑ j ∈ Finset.range d,
          ((((List.range d).map fun k => if i == k then (-1 : ℤ) else 0).getD j 0 : ℤ) : ℚ) *
            x j = ∑ j ∈ Finset.range d, if j = i then -x j else 0 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [getD_map_range d _ 0 (Finset.mem_range.mp hj)]
        by_cases hji : j = i
        · subst hji; simp
        · have : (i == j) = false := beq_false_of_ne (Ne.symm hji)
          simp [hji, this]
      rw [hcongr, Finset.sum_ite_eq' (Finset.range d) i]
      simp [Finset.mem_range.mpr hi]
    rw [hsum]
    linarith [h ⟨i, hi⟩]

private theorem eval_transIneq {d m : ℕ} {t : TransTuple} (h1 : t.1 < m) (h2 : t.2.2 < m)
    (b : ℤ) (x : ℕ → ℚ) :
    ∑ j ∈ Finset.range (transIneq d m t b).coeffs.length,
        ((transIneq d m t b).coeffs.getD j 0 : ℚ) * x j =
      (linearMapOfVec d m x).delta (tupleToTrans t h1 h2) := by
  have hlen : (transIneq d m t b).coeffs.length = d + m := by
    simp [transIneq]
  rw [hlen, Finset.sum_range_add]
  have hLeft : ∑ j ∈ Finset.range d, ((transIneq d m t b).coeffs.getD j 0 : ℚ) * x j =
      ∑ i : Fin d, x i.1 * (t.2.1.getD i.1 0 : ℚ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hget : (transIneq d m t b).coeffs.getD i.1 0 = t.2.1.getD i.1 0 := by
      dsimp only [transIneq]
      rw [List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_append_left (by simp [i.2]), List.getElem_map, List.getElem_range]
    rw [hget]; ring
  have hRight : ∑ q ∈ Finset.range m, ((transIneq d m t b).coeffs.getD (d + q) 0 : ℚ) * x (d + q) =
      x (d + t.2.2) - x (d + t.1) := by
    have hcongr : ∑ q ∈ Finset.range m,
        ((transIneq d m t b).coeffs.getD (d + q) 0 : ℚ) * x (d + q) =
        (∑ q ∈ Finset.range m, if q = t.2.2 then x (d + q) else 0) -
          (∑ q ∈ Finset.range m, if q = t.1 then x (d + q) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqm : q < m := Finset.mem_range.mp hq
      have hget : (transIneq d m t b).coeffs.getD (d + q) 0 =
          (if q == t.2.2 then (1 : ℤ) else 0) - (if q == t.1 then (1 : ℤ) else 0) := by
        dsimp only [transIneq]
        rw [getD_append_right _ _ 0 (d + q) (by simp), List.length_map, List.length_range,
          Nat.add_sub_cancel_left, getD_map_range m _ 0 hqm]
      rw [hget, Int.cast_sub]
      simp only [beq_iff_eq]
      split_ifs <;> simp
    rw [hcongr, Finset.sum_ite_eq' (Finset.range m) t.2.2,
      Finset.sum_ite_eq' (Finset.range m) t.1]
    simp [Finset.mem_range.mpr h1, Finset.mem_range.mpr h2]
  rw [hLeft, hRight, LinearMapVASS.delta_eq]
  simp only [linearMapOfVec, tupleToTrans]
  ring

private theorem scale_to_isQRF {d : ℕ} {Q : Type*} {A : VASS d Q} {f : LinearMapVASS d Q}
    (hnn : ∀ i : Fin d, 0 ≤ f.normal i) (hle : ∀ t ∈ A.transitions, f.delta t ≤ 0) :
    ∃ M : ℚ, 1 ≤ M ∧ (f.smul M).IsQRF A := by
  classical
  let negs : Finset (Transition d Q) := A.transitions.filter fun t => f.delta t < 0
  by_cases hne : negs.Nonempty
  · let M' : ℚ := max 1 (negs.sup' hne fun t => (-f.delta t)⁻¹)
    have hM1 : 1 ≤ M' := le_max_left _ _
    have hMpos : 0 < M' := lt_of_lt_of_le zero_lt_one hM1
    refine ⟨M', hM1, fun i => mul_nonneg hMpos.le (hnn i), fun t ht => ?_⟩
    by_cases hlt : f.delta t < 0
    · left
      rw [LinearMapVASS.isRanked_iff, LinearMapVASS.delta_smul]
      have htNeg : t ∈ negs := Finset.mem_filter.mpr ⟨ht, hlt⟩
      have hge : (-f.delta t)⁻¹ ≤ M' :=
        (Finset.le_sup' (f := fun e => (-f.delta e)⁻¹) htNeg).trans (le_max_right _ _)
      have hpos : 0 < -f.delta t := by linarith
      have h1 : 1 ≤ M' * (-f.delta t) := by
        have := mul_le_mul_of_nonneg_right hge hpos.le
        rwa [inv_mul_cancel₀ hpos.ne'] at this
      linarith
    · right
      rw [LinearMapVASS.isNeutral_iff, LinearMapVASS.delta_smul]
      have h0 : f.delta t = 0 := le_antisymm (hle t ht) (not_lt.mp hlt)
      simp [h0]
  · refine ⟨1, le_rfl, fun i => by rw [LinearMapVASS.smul_normal, one_mul]; exact hnn i,
      fun t ht => Or.inr ?_⟩
    rw [LinearMapVASS.isNeutral_iff, LinearMapVASS.delta_smul, one_mul]
    have hnot : ¬ f.delta t < 0 := fun hlt => hne ⟨t, Finset.mem_filter.mpr ⟨ht, hlt⟩⟩
    exact le_antisymm (hle t ht) (not_lt.mp hnot)

private theorem rfLP_mem_iff {d m : ℕ} {R : VASS d (Fin m)} {edges : List TransTuple}
    (h : ∀ t ∈ edges, t.1 < m ∧ t.2.2 < m) (hT : R.transitions = edgesToFinset edges h) :
    rfLP d m edges ∈ LPFeasibility ↔ ∃ f : LinearMapVASS d (Fin m), f.IsRF R := by
  constructor
  · rintro ⟨x, hx⟩
    have hnorm := (eval_normalLowerIneqs_iff d 0 x).mp fun c hc =>
      hx c (List.mem_append_left _ hc)
    refine ⟨linearMapOfVec d m x, fun i => by simpa [linearMapOfVec] using hnorm i, fun e he => ?_⟩
    rw [hT] at he
    rcases (mem_edgesToFinset_iff h).mp he with ⟨t, ht, rfl⟩
    have hrow := hx (transIneq d m t (-1)) (List.mem_append_right _ (List.mem_map_of_mem ht))
    rw [eval_transIneq (h t ht).1 (h t ht).2 (-1) x] at hrow
    simpa [LinearMapVASS.isRanked_iff, transIneq] using hrow
  · rintro ⟨f, hfn, hfr⟩
    refine ⟨vecOfLinearMap f, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc1 | hc2
    · exact (eval_normalLowerIneqs_iff d 0 (vecOfLinearMap f)).mpr
        (fun i => by simp [vecOfLinearMap, i.2, hfn i]) c hc1
    · rcases List.mem_map.mp hc2 with ⟨t, ht, rfl⟩
      rw [eval_transIneq (h t ht).1 (h t ht).2 (-1) (vecOfLinearMap f),
        linearMapOfVec_vecOfLinearMap]
      have hmem : tupleToTrans (d := d) t (h t ht).1 (h t ht).2 ∈ R.transitions := by
        rw [hT]; exact tupleToTrans_mem_edgesToFinset (d := d) h ht
      simpa [LinearMapVASS.isRanked_iff, transIneq] using hfr _ hmem

private theorem posQRFLP_mem_iff {d m : ℕ} (hd : 1 ≤ d) {R : VASS d (Fin m)}
    {edges : List TransTuple} (h : ∀ t ∈ edges, t.1 < m ∧ t.2.2 < m)
    (hT : R.transitions = edgesToFinset edges h) :
    posQRFLP d m edges ∈ LPFeasibility ↔
      ∃ f : LinearMapVASS d (Fin m), f.IsQRF R ∧ f.IsPositive := by
  constructor
  · rintro ⟨x, hx⟩
    have hnorm := (eval_normalLowerIneqs_iff d (-1) x).mp fun c hc =>
      hx c (List.mem_append_left _ hc)
    let f := linearMapOfVec d m x
    have hf1 : ∀ i : Fin d, 1 ≤ f.normal i := fun i => by
      have := hnorm i; simpa [f, linearMapOfVec] using this
    have hfle : ∀ e ∈ R.transitions, f.delta e ≤ 0 := fun e he => by
      rw [hT] at he
      rcases (mem_edgesToFinset_iff h).mp he with ⟨t, ht, rfl⟩
      have hrow := hx (transIneq d m t 0) (List.mem_append_right _ (List.mem_map_of_mem ht))
      rw [eval_transIneq (h t ht).1 (h t ht).2 0 x] at hrow
      simpa [f, transIneq] using hrow
    obtain ⟨M, hM1, hQRF⟩ := scale_to_isQRF (fun i => by linarith [hf1 i]) hfle
    refine ⟨f.smul M, hQRF, fun i => ?_⟩
    rw [LinearMapVASS.smul_normal]
    have h1 := hf1 i
    nlinarith
  · rintro ⟨f, hfQRF, hfPos⟩
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    let cMin : ℚ := Finset.univ.inf' hne f.normal
    have hcMinPos : 0 < cMin := (Finset.lt_inf'_iff hne).mpr fun i _ => hfPos i
    let g := f.smul cMin⁻¹
    refine ⟨vecOfLinearMap g, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc1 | hc2
    · refine (eval_normalLowerIneqs_iff d (-1) (vecOfLinearMap g)).mpr (fun i => ?_) c hc1
      simp only [vecOfLinearMap, i.2, ↓reduceDIte, g, LinearMapVASS.smul_normal, Int.cast_neg,
        Int.cast_one, neg_neg]
      have hle : cMin ≤ f.normal i := Finset.inf'_le f.normal (Finset.mem_univ i)
      have := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hcMinPos.le)
      rwa [inv_mul_cancel₀ hcMinPos.ne'] at this
    · rcases List.mem_map.mp hc2 with ⟨t, ht, rfl⟩
      rw [eval_transIneq (h t ht).1 (h t ht).2 0 (vecOfLinearMap g),
        linearMapOfVec_vecOfLinearMap]
      have hmem : tupleToTrans (d := d) t (h t ht).1 (h t ht).2 ∈ R.transitions := by
        rw [hT]; exact tupleToTrans_mem_edgesToFinset (d := d) h ht
      simp only [g, LinearMapVASS.delta_smul, transIneq, Int.cast_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hcMinPos.le) (hfQRF.delta_nonpos hmem)

private theorem rankTransLP_mem_iff {d m : ℕ} {R : VASS d (Fin m)} {edges : List TransTuple}
    (h : ∀ t ∈ edges, t.1 < m ∧ t.2.2 < m) (hT : R.transitions = edgesToFinset edges h)
    {t₀ : TransTuple} (ht₀ : t₀ ∈ edges) :
    rankTransLP d m edges t₀ ∈ LPFeasibility ↔
      tupleToTrans t₀ (h t₀ ht₀).1 (h t₀ ht₀).2 ∈ rankableTransitions R := by
  have ht₀Mem : tupleToTrans (d := d) t₀ (h t₀ ht₀).1 (h t₀ ht₀).2 ∈ R.transitions := by
    rw [hT]; exact tupleToTrans_mem_edgesToFinset (d := d) h ht₀
  rw [mem_rankableTransitions]
  constructor
  · rintro ⟨x, hx⟩
    have hnorm := (eval_normalLowerIneqs_iff d 0 x).mp fun c hc =>
      hx c (List.mem_append_left _ hc)
    let f := linearMapOfVec d m x
    have hf0 : ∀ i : Fin d, 0 ≤ f.normal i := fun i => by
      simpa [f, linearMapOfVec] using hnorm i
    have hfle : ∀ e ∈ R.transitions, f.delta e ≤ 0 := fun e he => by
      rw [hT] at he
      rcases (mem_edgesToFinset_iff h).mp he with ⟨t, ht, rfl⟩
      have hrow := hx (transIneq d m t 0)
        (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ht)))
      rw [eval_transIneq (h t ht).1 (h t ht).2 0 x] at hrow
      simpa [f, transIneq] using hrow
    have hft₀ : f.delta (tupleToTrans t₀ (h t₀ ht₀).1 (h t₀ ht₀).2) ≤ -1 := by
      have hrow := hx (transIneq d m t₀ (-1)) (List.mem_append_right _ List.mem_cons_self)
      rw [eval_transIneq (h t₀ ht₀).1 (h t₀ ht₀).2 (-1) x] at hrow
      simpa [f, transIneq] using hrow
    obtain ⟨M, hM1, hQRF⟩ := scale_to_isQRF hf0 hfle
    refine ⟨ht₀Mem, f.smul M, hQRF, ?_⟩
    rw [LinearMapVASS.isRanked_iff, LinearMapVASS.delta_smul]
    nlinarith
  · rintro ⟨_, f, hfQRF, hfRank⟩
    refine ⟨vecOfLinearMap f, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc1 | hc2
    · exact (eval_normalLowerIneqs_iff d 0 (vecOfLinearMap f)).mpr
        (fun i => by simp [vecOfLinearMap, i.2, hfQRF.1 i]) c hc1
    · rcases List.mem_cons.mp hc2 with rfl | hc3
      · rw [eval_transIneq (h t₀ ht₀).1 (h t₀ ht₀).2 (-1) (vecOfLinearMap f),
          linearMapOfVec_vecOfLinearMap]
        simpa [LinearMapVASS.isRanked_iff, transIneq] using hfRank
      · rcases List.mem_map.mp hc3 with ⟨t, ht, rfl⟩
        rw [eval_transIneq (h t ht).1 (h t ht).2 0 (vecOfLinearMap f),
          linearMapOfVec_vecOfLinearMap]
        have hmem : tupleToTrans (d := d) t (h t ht).1 (h t ht).2 ∈ R.transitions := by
          rw [hT]; exact tupleToTrans_mem_edgesToFinset (d := d) h ht
        simpa [transIneq] using hfQRF.delta_nonpos hmem

/-! ### Deciders for Linear Complexity, Positive QRF, and Lockstep Algorithm 1 -/

/-- Executable polynomial-time decider for linear termination complexity (`coro:lin-polytime`). -/
@[expose] def linearVASSDecide (I : VASSInstance) : Bool :=
  if !validVASSDecide I then false
  else
    let R := posReachMat I.numStates I.transitions
    (List.range I.numStates).all fun q =>
      if (R.getD q []).getD q false then
        let sccE := I.transitions.filter fun t =>
          (R.getD q []).getD t.1 false && (R.getD t.1 []).getD q false &&
          (R.getD q []).getD t.2.2 false && (R.getD t.2.2 []).getD q false
        ellipsoidDecide (rfLP I.dim I.numStates sccE)
      else true

/-- Executable polynomial-time decider for positive QRF existence (`lem:positive-QRF-check`). -/
@[expose] def posQRFVASSDecide (I : VASSInstance) : Bool :=
  validVASSDecide I && ellipsoidDecide (posQRFLP I.dim I.numStates I.transitions)

/-- Loop state for the lockstep polynomial-time realization of `Decompose(A)`. -/
@[ext]
structure DecompState where
  /-- Whether execution has halted. -/
  halted : Bool
  /-- Whether an all-neutral SCC (witnessing non-termination) was detected. -/
  nonTerm : Bool
  /-- Number of decomposition layers peeled so far. -/
  depth : ℕ
  /-- Remaining active transition tuples (always a sublist of `I.transitions`). -/
  activeEdges : List TransTuple
  deriving DecidableEq

/-- Canonical encoding of `DecompState`. -/
enc_structure encDecompState : DecompState where
  halted : encBool, nonTerm : encBool, depth : encUnary, activeEdges : (encList encTransTuple)

/-- One lockstep round of `Decompose(A)`, processing all current SCCs simultaneously. -/
@[expose] def decompStep (d m : ℕ) (s : DecompState) : DecompState :=
  if s.halted then s
  else
    let R := posReachMat m s.activeEdges
    let sccEdges := s.activeEdges.filter fun t =>
      (R.getD t.1 []).getD t.2.2 false && (R.getD t.2.2 []).getD t.1 false
    if sccEdges.isEmpty then
      { s with halted := true, nonTerm := false }
    else
      let compOf (t : TransTuple) :=
        sccEdges.filter fun e =>
          (R.getD t.1 []).getD e.1 false && (R.getD e.1 []).getD t.1 false &&
          (R.getD t.1 []).getD e.2.2 false && (R.getD e.2.2 []).getD t.1 false
      let anyAllNeutral := sccEdges.any fun t =>
        let C := compOf t
        C.all fun e => !ellipsoidDecide (rankTransLP d m C e)
      if anyAllNeutral then
        { s with halted := true, nonTerm := true }
      else
        let nextEdges := sccEdges.filter fun t =>
          !ellipsoidDecide (rankTransLP d m (compOf t) t)
        if nextEdges.isEmpty then
          { halted := true, nonTerm := false, depth := s.depth + 1, activeEdges := [] }
        else
          { halted := false, nonTerm := false, depth := s.depth + 1, activeEdges := nextEdges }

/-- Execute `I.dim + 1` lockstep rounds of `Decompose`. -/
@[expose] def decompRun (I : VASSInstance) : DecompState :=
  (decompStep I.dim I.numStates)^[I.dim + 1]
    { halted := false, nonTerm := false, depth := 0, activeEdges := I.transitions }

/-- Executable polynomial-time realization of Algorithm 1 (`algo:main`, `main.tex:1003-1037`). -/
@[expose] def algoMainExec (I : VASSInstance) : AlgoOutput :=
  let st := decompRun I
  if st.nonTerm then .nonTerminating
  else .bound st.depth (ellipsoidDecide (posQRFLP I.dim I.numStates I.transitions))

/-- Formula for `algoMainExec` in terms of `decompRun` and `posQRFLP`. -/
theorem algoMainExec_eq (I : VASSInstance) :
    algoMainExec I =
      if (decompRun I).nonTerm then .nonTerminating
      else .bound (decompRun I).depth
        (ellipsoidDecide (posQRFLP I.dim I.numStates I.transitions)) := rfl

private theorem decompStep_sublist_and_depth (d m : ℕ) (s : DecompState) :
    (decompStep d m s).activeEdges.Sublist s.activeEdges ∧
      (decompStep d m s).depth ≤ s.depth + 1 := by
  unfold decompStep
  by_cases hH : s.halted = true
  · simp only [hH, ↓reduceIte]
    exact ⟨List.Sublist.refl _, Nat.le_succ _⟩
  · simp only [Bool.eq_false_iff.mpr hH, Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact ⟨List.Sublist.refl _, Nat.le_succ _⟩
    · exact ⟨List.Sublist.refl _, Nat.le_succ _⟩
    · exact ⟨List.nil_sublist _, le_rfl⟩
    · exact ⟨(List.filter_sublist).trans List.filter_sublist, le_rfl⟩

/-- Every iterate `k` of `decompStep` maintains a sublist of `I.transitions` and `depth ≤ k`. -/
theorem decompIter_sublist_and_depth (I : VASSInstance) (k : ℕ) :
    let st := (decompStep I.dim I.numStates)^[k]
      { halted := false, nonTerm := false, depth := 0, activeEdges := I.transitions }
    st.activeEdges.Sublist I.transitions ∧ st.depth ≤ k := by
  induction k with
  | zero => exact ⟨List.Sublist.refl _, le_rfl⟩
  | succ k ih =>
    dsimp only
    rw [Function.iterate_succ_apply']
    have hstep := decompStep_sublist_and_depth I.dim I.numStates
      ((decompStep I.dim I.numStates)^[k]
        { halted := false, nonTerm := false, depth := 0, activeEdges := I.transitions })
    exact ⟨hstep.1.trans ih.1, hstep.2.trans (Nat.add_le_add_right ih.2 1)⟩

/-! ### Functional Correctness of `linearVASSDecide`, `posQRFVASSDecide`, and `algoMainExec` -/

/-- Exact soundness and completeness of `linearVASSDecide` for `linearVASSLang`. -/
theorem linearVASSDecide_eq_true_iff (I : VASSInstance) :
    linearVASSDecide I = true ↔ I ∈ linearVASSLang := by
  unfold linearVASSDecide linearVASSLang
  by_cases hV : I.Valid
  · have hVt : validVASSDecide I = true := (validVASSDecide_eq_true_iff I).mpr hV
    simp only [hVt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
    have : NeZero I.dim := ⟨by have := hV.1; omega⟩
    let A := I.toVASS hV
    have hE : ∀ t ∈ I.transitions, t.1 < I.numStates ∧ t.2.2 < I.numStates := fun t ht =>
      ⟨(hV.2.2.1 t ht).1, (hV.2.2.1 t ht).2.1⟩
    rw [show (∃ h : I.Valid, IsBigO (I.toVASS h).termComplexity id) ↔
        IsBigO A.termComplexity id from ⟨fun ⟨_, h⟩ => h, fun h => ⟨hV, h⟩⟩,
      linear_iff_forall_scc_exists_rf]
    simp only [List.all_eq_true, List.mem_range]
    have hsccTrans : ∀ (q : Fin I.numStates) (hqPos : PosReachesIn Finset.univ A.transitions q q),
        let sccE := I.transitions.filter fun t =>
          ((posReachMat I.numStates I.transitions).getD q.1 []).getD t.1 false &&
          ((posReachMat I.numStates I.transitions).getD t.1 []).getD q.1 false &&
          ((posReachMat I.numStates I.transitions).getD q.1 []).getD t.2.2 false &&
          ((posReachMat I.numStates I.transitions).getD t.2.2 []).getD q.1 false
        let hsccSub : ∀ t ∈ sccE, t.1 < I.numStates ∧ t.2.2 < I.numStates :=
          fun t ht => hE t (List.mem_of_mem_filter ht)
        (sccOfState Finset.univ A.transitions q hqPos).transitions =
          edgesToFinset sccE hsccSub := by
      intro q hqPos sccE hsccSub
      ext e
      rw [mem_sccOfState_transitions hqPos, mem_edgesToFinset_iff hsccSub]
      simp only [mem_sccOfState_states hqPos, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨heA, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
        rcases (mem_edgesToFinset_iff hE).mp heA with ⟨t, ht, rfl⟩
        refine ⟨t, List.mem_filter.mpr ⟨ht, ?_⟩, rfl⟩
        simp only [Bool.and_eq_true]
        exact ⟨⟨⟨(posReachMat_getD_nat_iff (d := I.dim) hE q.2 (hE t ht).1).mpr h1,
            (posReachMat_getD_nat_iff (d := I.dim) hE (hE t ht).1 q.2).mpr h2⟩,
            (posReachMat_getD_nat_iff (d := I.dim) hE q.2 (hE t ht).2).mpr h3⟩,
          (posReachMat_getD_nat_iff (d := I.dim) hE (hE t ht).2 q.2).mpr h4⟩
      · rintro ⟨t, ht, rfl⟩
        have ht' := List.mem_filter.mp ht
        simp only [Bool.and_eq_true] at ht'
        exact ⟨tupleToTrans_mem_edgesToFinset (d := I.dim) hE ht'.1,
          ⟨(posReachMat_getD_nat_iff (d := I.dim) hE q.2 (hE t ht'.1).1).mp ht'.2.1.1.1,
            (posReachMat_getD_nat_iff (d := I.dim) hE (hE t ht'.1).1 q.2).mp ht'.2.1.1.2⟩,
          ⟨(posReachMat_getD_nat_iff (d := I.dim) hE q.2 (hE t ht'.1).2).mp ht'.2.1.2,
            (posReachMat_getD_nat_iff (d := I.dim) hE (hE t ht'.1).2 q.2).mp ht'.2.2⟩⟩
    constructor
    · intro hall B hB
      obtain ⟨q, hqB⟩ := B.states_nonempty
      have hBscc := mem_sccs_iff.mp hB
      obtain ⟨π, hs, he, hlen⟩ := hBscc.stronglyConnected q hqB q hqB
      have hqPos : PosReachesIn Finset.univ A.transitions q q :=
        ⟨Finset.mem_univ _, Finset.mem_univ _, π.edges, hlen,
          fun e he' => ⟨hBscc.isSubVASS.2 (π.edges_mem e he'), Finset.mem_univ _,
            Finset.mem_univ _⟩, hs ▸ π.chain, hs ▸ he⟩
      have hRqq : ((posReachMat I.numStates I.transitions).getD q.1 []).getD q.1 false = true :=
        (posReachMat_getD_iff (d := I.dim) hE q q).mpr hqPos
      have hqDec := hall q.1 q.2
      simp only [hRqq, ↓reduceIte] at hqDec
      have hBeq : B = sccOfState Finset.univ A.transitions q hqPos := by
        have hS := sccOfState_isSCCOf hqPos
        have hSub : B.IsSubVASS (sccOfState Finset.univ A.transitions q hqPos) := by
          have hQ : B.states ⊆ (sccOfState Finset.univ A.transitions q hqPos).states := by
            intro p hp
            rw [mem_sccOfState_states]
            refine ⟨Finset.mem_univ p, ?_, ?_⟩
            · obtain ⟨α, hαs, hαe, hαl⟩ := hBscc.stronglyConnected q hqB p hp
              exact ⟨Finset.mem_univ _, Finset.mem_univ _, α.edges, hαl,
                fun e he' => ⟨hBscc.isSubVASS.2 (α.edges_mem e he'), Finset.mem_univ _,
                  Finset.mem_univ _⟩, hαs ▸ α.chain, hαs ▸ hαe⟩
            · obtain ⟨α, hαs, hαe, hαl⟩ := hBscc.stronglyConnected p hp q hqB
              exact ⟨Finset.mem_univ _, Finset.mem_univ _, α.edges, hαl,
                fun e he' => ⟨hBscc.isSubVASS.2 (α.edges_mem e he'), Finset.mem_univ _,
                  Finset.mem_univ _⟩, hαs ▸ α.chain, hαs ▸ hαe⟩
          exact ⟨hQ, fun e he => (mem_sccOfState_transitions hqPos).mpr
            ⟨hBscc.isSubVASS.2 he, hQ (B.src_mem e he), hQ (B.dst_mem e he)⟩⟩
        exact (hBscc.2.2 _ hS.1 hS.2.1 hSub).symm
      rw [hBeq]
      exact (rfLP_mem_iff _ (hsccTrans q hqPos)).mp ((ellipsoidDecide_eq_true_iff _).mp hqDec)
    · intro hAll q hq
      split_ifs with hRqq
      · have hqPos : PosReachesIn Finset.univ A.transitions ⟨q, hq⟩ ⟨q, hq⟩ :=
          (posReachMat_getD_iff (d := I.dim) hE ⟨q, hq⟩ ⟨q, hq⟩).mp hRqq
        let B := sccOfState Finset.univ A.transitions ⟨q, hq⟩ hqPos
        have hBmem : B ∈ A.sccs := mem_sccs_iff.mpr (sccOfState_isSCCOf hqPos)
        exact (ellipsoidDecide_eq_true_iff _).mpr
          ((rfLP_mem_iff _ (hsccTrans ⟨q, hq⟩ hqPos)).mpr (hAll B hBmem))
      · rfl
  · have hVf : validVASSDecide I = false :=
      Bool.eq_false_iff.mpr fun h => hV ((validVASSDecide_eq_true_iff I).mp h)
    simp only [hVf, Bool.not_false, ↓reduceIte, Bool.false_eq_true, Set.mem_ofPred_eq, false_iff]
    rintro ⟨h, _⟩
    exact hV h

/-- Exact soundness and completeness of `posQRFVASSDecide` for `positiveQRFVASSLang`. -/
theorem posQRFVASSDecide_eq_true_iff (I : VASSInstance) :
    posQRFVASSDecide I = true ↔ I ∈ positiveQRFVASSLang := by
  unfold posQRFVASSDecide positiveQRFVASSLang
  simp only [Bool.and_eq_true, validVASSDecide_eq_true_iff, ellipsoidDecide_eq_true_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hV, hLP⟩
    have hE : ∀ t ∈ I.transitions, t.1 < I.numStates ∧ t.2.2 < I.numStates := fun t ht =>
      ⟨(hV.2.2.1 t ht).1, (hV.2.2.1 t ht).2.1⟩
    exact ⟨hV, (posQRFLP_mem_iff hV.1 hE rfl).mp hLP⟩
  · rintro ⟨hV, hf⟩
    have hE : ∀ t ∈ I.transitions, t.1 < I.numStates ∧ t.2.2 < I.numStates := fun t ht =>
      ⟨(hV.2.2.1 t ht).1, (hV.2.2.1 t ht).2.1⟩
    exact ⟨hV, (posQRFLP_mem_iff hV.1 hE rfl).mpr hf⟩

private theorem sccsOf_biUnion_neutral {d m : ℕ} [DecidableEq (VASS d (Fin m))]
    {E : Finset (Transition d (Fin m))} :
    let E' : Finset (Transition d (Fin m)) :=
      (sccsOf Finset.univ E).biUnion fun R => neutralTransitions R
    sccsOf Finset.univ E' =
      (sccsOf Finset.univ E).biUnion fun R => sccsOf R.states (neutralTransitions R) := by
  classical
  intro E'
  ext B
  rw [mem_sccsOf_iff, Finset.mem_biUnion]
  have hChainStay : ∀ {R : VASS d (Fin m)} (_hR : R ∈ sccsOf Finset.univ E)
      (u : Fin m) (l : List (Transition d (Fin m))),
      u ∈ R.states → (∀ e ∈ l, e ∈ E') → IsChainFrom u l → chainEnd u l ∈ R.states := by
    intro R hR u l
    induction l generalizing u with
    | nil => intro hu _ _; exact hu
    | cons e es ih =>
      intro hu hl hch
      rcases Finset.mem_biUnion.mp (hl e List.mem_cons_self) with ⟨R₁, hR₁, heR₁⟩
      have heSrc : e.src ∈ R₁.states := R₁.src_mem e (neutralTransitions_subset R₁ heR₁)
      have hR₁eq : R₁ = R := by
        by_contra hne
        exact Finset.disjoint_left.mp (disjoint_states_of_sccsOf hR₁ hR hne)
          heSrc (hch.1.symm ▸ hu)
      subst hR₁eq
      exact ih e.dst (R₁.dst_mem e (neutralTransitions_subset R₁ heR₁))
        (fun x hx => hl x (List.mem_cons_of_mem e hx)) hch.2
  constructor
  · intro hB
    obtain ⟨t₀, ht₀B⟩ := B.transitions_nonempty
    rcases Finset.mem_biUnion.mp (hB.1.2 ht₀B) with ⟨R, hR, ht₀R⟩
    have hBsubR : B.states ⊆ R.states ∧ B.transitions ⊆ neutralTransitions R := by
      have hsrcR : t₀.src ∈ R.states := R.src_mem t₀ (neutralTransitions_subset R ht₀R)
      have hQ : B.states ⊆ R.states := fun q hqB => by
        obtain ⟨π, hs, he, _⟩ := hB.2.1 t₀.src (B.src_mem t₀ ht₀B) q hqB
        rw [← he, VPath.endState_eq_chainEnd, hs]
        exact hChainStay hR t₀.src π.edges hsrcR
          (fun e he' => hB.1.2 (π.edges_mem e he')) (hs ▸ π.chain)
      refine ⟨hQ, fun e heB => ?_⟩
      rcases Finset.mem_biUnion.mp (hB.1.2 heB) with ⟨R₁, hR₁, heR₁⟩
      have hR₁eq : R₁ = R := by
        by_contra hne
        exact Finset.disjoint_left.mp (disjoint_states_of_sccsOf hR₁ hR hne)
          (R₁.src_mem e (neutralTransitions_subset R₁ heR₁)) (hQ (B.src_mem e heB))
      exact hR₁eq ▸ heR₁
    refine ⟨R, hR, mem_sccsOf_iff.mpr ⟨hBsubR, hB.2.1, fun C hCsub hCSC hBC => ?_⟩⟩
    have hCsubE' : C.IsSubVASSOf Finset.univ E' :=
      ⟨fun _ _ => Finset.mem_univ _, fun e he => Finset.mem_biUnion.mpr ⟨R, hR, hCsub.2 he⟩⟩
    exact hB.2.2 C hCsubE' hCSC hBC
  · rintro ⟨R, hR, hB⟩
    have hBscc := mem_sccsOf_iff.mp hB
    have hBsubE' : B.IsSubVASSOf Finset.univ E' :=
      ⟨fun _ _ => Finset.mem_univ _, fun e he => Finset.mem_biUnion.mpr ⟨R, hR, hBscc.1.2 he⟩⟩
    refine ⟨hBsubE', hBscc.2.1, fun C hCsub hCSC hBC => ?_⟩
    obtain ⟨q₀, hq₀B⟩ := B.states_nonempty
    have hq₀R : q₀ ∈ R.states := hBscc.1.1 hq₀B
    have hCsubR : C.states ⊆ R.states ∧ C.transitions ⊆ neutralTransitions R := by
      have hQ : C.states ⊆ R.states := fun q hqC => by
        obtain ⟨π, hs, he, _⟩ := hCSC q₀ (hBC.1 hq₀B) q hqC
        rw [← he, VPath.endState_eq_chainEnd, hs]
        exact hChainStay hR q₀ π.edges hq₀R
          (fun e he' => hCsub.2 (π.edges_mem e he')) (hs ▸ π.chain)
      refine ⟨hQ, fun e heC => ?_⟩
      rcases Finset.mem_biUnion.mp (hCsub.2 heC) with ⟨R₁, hR₁, heR₁⟩
      have hR₁eq : R₁ = R := by
        by_contra hne
        exact Finset.disjoint_left.mp (disjoint_states_of_sccsOf hR₁ hR hne)
          (R₁.src_mem e (neutralTransitions_subset R₁ heR₁)) (hQ (C.src_mem e heC))
      exact hR₁eq ▸ heR₁
    exact hBscc.2.2 C hCsubR hCSC hBC

/-- Loop invariant for lockstep execution of `Decompose(A)` on a strongly connected valid VASS. -/
private def DecompInv (I : VASSInstance) (hV : I.Valid) (k : ℕ) (s : DecompState) : Prop :=
  let A := I.toVASS hV
  ∃ hSub : s.activeEdges.Sublist I.transitions,
  if s.halted then
    if s.nonTerm then decompose A = ⊤ else decompose A = (s.depth : ℕ∞)
  else
    let hE : ∀ t ∈ s.activeEdges, t.1 < I.numStates ∧ t.2.2 < I.numStates := fun t ht =>
      ⟨(hV.2.2.1 t (hSub.subset ht)).1, (hV.2.2.1 t (hSub.subset ht)).2.1⟩
    s.depth = k ∧
    (sccsOf Finset.univ (edgesToFinset (d := I.dim) s.activeEdges hE)).Nonempty ∧
    decompose A = (k : ℕ∞) +
      (sccsOf Finset.univ (edgesToFinset (d := I.dim) s.activeEdges hE)).sup decompose ∧
    ∀ R ∈ sccsOf Finset.univ (edgesToFinset (d := I.dim) s.activeEdges hE),
      coneDim R.incRealSet + k ≤ I.dim

private theorem decompInv_zero (I : VASSInstance) (hV : I.Valid)
    (hSC : (I.toVASS hV).StronglyConnected) :
    DecompInv I hV 0
      { halted := false, nonTerm := false, depth := 0, activeEdges := I.transitions } := by
  refine ⟨List.Sublist.refl _, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_add]
  have hsccs : sccsOf Finset.univ (I.toVASS hV).transitions = {I.toVASS hV} := by
    ext B
    rw [mem_sccsOf_iff, Finset.mem_singleton]
    constructor
    · intro hB
      have hAsub : (I.toVASS hV).IsSubVASSOf Finset.univ (I.toVASS hV).transitions :=
        ⟨fun _ _ => Finset.mem_univ _, fun _ h => h⟩
      exact (hB.2.2 (I.toVASS hV) hAsub hSC ⟨fun _ _ => Finset.mem_univ _, hB.1.2⟩).symm
    · rintro rfl
      refine ⟨⟨fun _ _ => Finset.mem_univ _, fun _ h => h⟩, hSC, fun C hC _ hAC => ?_⟩
      exact IsSubVASS.antisymm ⟨fun _ _ => Finset.mem_univ _, hC.2⟩ hAC
  change True ∧ (sccsOf Finset.univ (I.toVASS hV).transitions).Nonempty ∧
    decompose (I.toVASS hV) = (sccsOf Finset.univ (I.toVASS hV).transitions).sup decompose ∧
    ∀ R ∈ sccsOf Finset.univ (I.toVASS hV).transitions, coneDim R.incRealSet + 0 ≤ I.dim
  rw [hsccs]
  refine ⟨trivial, Finset.singleton_nonempty _, by simp, fun R hR => ?_⟩
  rw [Finset.mem_singleton.mp hR, add_zero]
  exact coneDim_le_dim _

private theorem decompInv_step (I : VASSInstance) (hV : I.Valid) {k : ℕ} {s : DecompState}
    (hInv : DecompInv I hV k s) :
    DecompInv I hV (k + 1) (decompStep I.dim I.numStates s) := by
  classical
  rcases hInv with ⟨hSub, hBody⟩
  by_cases hH : s.halted = true
  · have hstep : decompStep I.dim I.numStates s = s := by
      unfold decompStep; simp only [hH, ↓reduceIte]
    rw [hstep]
    refine ⟨hSub, ?_⟩
    simpa only [hH, ↓reduceIte] using hBody
  · have hHF : s.halted = false := Bool.eq_false_iff.mpr hH
    simp only [hHF, Bool.false_eq_true, ↓reduceIte] at hBody
    rcases hBody with ⟨hDepth, hSCCne, hDecEq, hDimLe⟩
    let d := I.dim
    let m := I.numStates
    have hE : ∀ t ∈ s.activeEdges, t.1 < m ∧ t.2.2 < m := fun t ht =>
      ⟨(hV.2.2.1 t (hSub.subset ht)).1, (hV.2.2.1 t (hSub.subset ht)).2.1⟩
    let E : Finset (Transition d (Fin m)) := edgesToFinset s.activeEdges hE
    let Rmat := posReachMat m s.activeEdges
    let sccEdges := s.activeEdges.filter fun t =>
      (Rmat.getD t.1 []).getD t.2.2 false && (Rmat.getD t.2.2 []).getD t.1 false
    let compOf : TransTuple → List TransTuple := fun t =>
      sccEdges.filter fun e =>
        (Rmat.getD t.1 []).getD e.1 false && (Rmat.getD e.1 []).getD t.1 false &&
        (Rmat.getD t.1 []).getD e.2.2 false && (Rmat.getD e.2.2 []).getD t.1 false
    have hSubSCC : sccEdges.Sublist s.activeEdges := List.filter_sublist
    have hsccE : ∀ t ∈ sccEdges, t.1 < m ∧ t.2.2 < m := fun t ht => hE t (hSubSCC.subset ht)
    have hMemSCCEdges : ∀ t (ht : t ∈ s.activeEdges),
        t ∈ sccEdges ↔ ∃ B ∈ sccsOf Finset.univ E,
          tupleToTrans t (hE t ht).1 (hE t ht).2 ∈ B.transitions := by
      intro t ht
      simp only [sccEdges, List.mem_filter, Bool.and_eq_true, ht, true_and]
      have h1 := posReachMat_getD_iff (d := d) hE ⟨t.1, (hE t ht).1⟩ ⟨t.2.2, (hE t ht).2⟩
      have h2 := posReachMat_getD_iff (d := d) hE ⟨t.2.2, (hE t ht).2⟩ ⟨t.1, (hE t ht).1⟩
      rw [h1, h2]
      constructor
      · rintro ⟨hp1, hp2⟩
        have hpp : PosReachesIn Finset.univ E ⟨t.1, (hE t ht).1⟩ ⟨t.1, (hE t ht).1⟩ :=
          posReachesIn_trans hp1 hp2
        let B := sccOfState Finset.univ E ⟨t.1, (hE t ht).1⟩ hpp
        refine ⟨B, mem_sccsOf_iff.mpr (sccOfState_isSCCOf hpp),
          (mem_sccOfState_transitions hpp).mpr
            ⟨tupleToTrans_mem_edgesToFinset (d := d) hE ht,
              (mem_sccOfState_states hpp).mpr ⟨Finset.mem_univ _, hpp, hpp⟩,
              (mem_sccOfState_states hpp).mpr ⟨Finset.mem_univ _, hp1, hp2⟩⟩⟩
      · rintro ⟨B, hB, htB⟩
        have hBscc := mem_sccsOf_iff.mp hB
        have hsrc : ⟨t.1, (hE t ht).1⟩ ∈ B.states := B.src_mem _ htB
        have hdst : ⟨t.2.2, (hE t ht).2⟩ ∈ B.states := B.dst_mem _ htB
        obtain ⟨α, hαs, hαe, hαl⟩ := hBscc.2.1 _ hsrc _ hdst
        obtain ⟨β, hβs, hβe, hβl⟩ := hBscc.2.1 _ hdst _ hsrc
        exact ⟨⟨Finset.mem_univ _, Finset.mem_univ _, α.edges, hαl,
            fun e he => ⟨hBscc.1.2 (α.edges_mem e he), Finset.mem_univ _, Finset.mem_univ _⟩,
            hαs ▸ α.chain, hαs ▸ hαe⟩,
          ⟨Finset.mem_univ _, Finset.mem_univ _, β.edges, hβl,
            fun e he => ⟨hBscc.1.2 (β.edges_mem e he), Finset.mem_univ _, Finset.mem_univ _⟩,
            hβs ▸ β.chain, hβs ▸ hβe⟩⟩
    have hsccNe : sccEdges.isEmpty = false := by
      obtain ⟨B, hB⟩ := hSCCne
      obtain ⟨e, heB⟩ := B.transitions_nonempty
      have heE : e ∈ E := (mem_sccsOf_iff.mp hB).1.2 heB
      rcases (mem_edgesToFinset_iff hE).mp heE with ⟨t, ht, rfl⟩
      exact List.isEmpty_eq_false_iff_exists_mem.mpr ⟨t, (hMemSCCEdges t ht).mpr ⟨B, hB, heB⟩⟩
    have hCompOf : ∀ {t : TransTuple} (ht : t ∈ sccEdges) {B : VASS d (Fin m)}
        (hB : B ∈ sccsOf Finset.univ E)
        (htB : tupleToTrans t (hsccE t ht).1 (hsccE t ht).2 ∈ B.transitions),
        let hC : ∀ e ∈ compOf t, e.1 < m ∧ e.2.2 < m :=
          fun e he => hsccE e (List.mem_of_mem_filter he)
        B.transitions = edgesToFinset (compOf t) hC := by
      intro t ht B hB htB hC
      have hBscc := mem_sccsOf_iff.mp hB
      have hpB : ⟨t.1, (hsccE t ht).1⟩ ∈ B.states := B.src_mem _ htB
      obtain ⟨π, hπs, hπe, hπl⟩ := hBscc.2.1 _ hpB _ hpB
      have hpp : PosReachesIn Finset.univ E ⟨t.1, (hsccE t ht).1⟩ ⟨t.1, (hsccE t ht).1⟩ :=
        ⟨Finset.mem_univ _, Finset.mem_univ _, π.edges, hπl,
          fun e he => ⟨hBscc.1.2 (π.edges_mem e he), Finset.mem_univ _, Finset.mem_univ _⟩,
          hπs ▸ π.chain, hπs ▸ hπe⟩
      have hBeq : B = sccOfState Finset.univ E ⟨t.1, (hsccE t ht).1⟩ hpp := by
        have hS := sccOfState_isSCCOf hpp
        have hsub : B.IsSubVASS (sccOfState Finset.univ E ⟨t.1, (hsccE t ht).1⟩ hpp) := by
          have hQ : B.states ⊆ (sccOfState Finset.univ E ⟨t.1, (hsccE t ht).1⟩ hpp).states := by
            intro q hq
            rw [mem_sccOfState_states]
            refine ⟨Finset.mem_univ _, ?_, ?_⟩
            · obtain ⟨α, hαs, hαe, hαl⟩ := hBscc.2.1 _ hpB _ hq
              exact ⟨Finset.mem_univ _, Finset.mem_univ _, α.edges, hαl,
                fun e he => ⟨hBscc.1.2 (α.edges_mem e he), Finset.mem_univ _, Finset.mem_univ _⟩,
                hαs ▸ α.chain, hαs ▸ hαe⟩
            · obtain ⟨α, hαs, hαe, hαl⟩ := hBscc.2.1 _ hq _ hpB
              exact ⟨Finset.mem_univ _, Finset.mem_univ _, α.edges, hαl,
                fun e he => ⟨hBscc.1.2 (α.edges_mem e he), Finset.mem_univ _, Finset.mem_univ _⟩,
                hαs ▸ α.chain, hαs ▸ hαe⟩
          exact ⟨hQ, fun e he => (mem_sccOfState_transitions hpp).mpr
            ⟨hBscc.1.2 he, hQ (B.src_mem e he), hQ (B.dst_mem e he)⟩⟩
        exact (hBscc.2.2 _ hS.1 hS.2.1 hsub).symm
      ext x
      rw [mem_edgesToFinset_iff hC]
      constructor
      · intro hxB
        have hxE : x ∈ E := hBscc.1.2 hxB
        rcases (mem_edgesToFinset_iff hE).mp hxE with ⟨e, he, rfl⟩
        have heSCC : e ∈ sccEdges := (hMemSCCEdges e he).mpr ⟨B, hB, hxB⟩
        rw [hBeq, mem_sccOfState_transitions hpp] at hxB
        simp only [mem_sccOfState_states hpp, Finset.mem_univ, true_and] at hxB
        refine ⟨e, List.mem_filter.mpr ⟨heSCC, ?_⟩, rfl⟩
        simp only [Bool.and_eq_true]
        exact ⟨⟨⟨(posReachMat_getD_nat_iff (d := d) hE (hsccE t ht).1 (hE e he).1).mpr hxB.2.1.1,
            (posReachMat_getD_nat_iff (d := d) hE (hE e he).1 (hsccE t ht).1).mpr hxB.2.1.2⟩,
            (posReachMat_getD_nat_iff (d := d) hE (hsccE t ht).1 (hE e he).2).mpr hxB.2.2.1⟩,
          (posReachMat_getD_nat_iff (d := d) hE (hE e he).2 (hsccE t ht).1).mpr hxB.2.2.2⟩
      · rintro ⟨e, heC, rfl⟩
        have he' := List.mem_filter.mp heC
        simp only [Bool.and_eq_true] at he'
        rw [hBeq, mem_sccOfState_transitions hpp]
        simp only [mem_sccOfState_states hpp, Finset.mem_univ, true_and]
        have heAct : e ∈ s.activeEdges := hSubSCC.subset he'.1
        exact ⟨tupleToTrans_mem_edgesToFinset (d := d) hE heAct,
          ⟨(posReachMat_getD_nat_iff (d := d) hE (hsccE t ht).1 (hE e heAct).1).mp he'.2.1.1.1,
            (posReachMat_getD_nat_iff (d := d) hE (hE e heAct).1 (hsccE t ht).1).mp he'.2.1.1.2⟩,
          ⟨(posReachMat_getD_nat_iff (d := d) hE (hsccE t ht).1 (hE e heAct).2).mp he'.2.1.2,
            (posReachMat_getD_nat_iff (d := d) hE (hE e heAct).2 (hsccE t ht).1).mp he'.2.2⟩⟩
    have hRankDec : ∀ {t : TransTuple} (ht : t ∈ sccEdges) {B : VASS d (Fin m)}
        (hB : B ∈ sccsOf Finset.univ E)
        (htB : tupleToTrans t (hsccE t ht).1 (hsccE t ht).2 ∈ B.transitions)
        {e : TransTuple} (heC : e ∈ compOf t),
        ellipsoidDecide (rankTransLP d m (compOf t) e) = true ↔
          tupleToTrans e (hsccE e (List.mem_of_mem_filter heC)).1
            (hsccE e (List.mem_of_mem_filter heC)).2 ∈ rankableTransitions B := by
      intro t ht B hB htB e heC
      rw [ellipsoidDecide_eq_true_iff]
      exact rankTransLP_mem_iff (fun x hx => hsccE x (List.mem_of_mem_filter hx))
        (hCompOf ht hB htB) heC
    have hSelfComp : ∀ {t : TransTuple} (ht : t ∈ sccEdges), t ∈ compOf t := fun {t} ht => by
      have ht' := List.mem_filter.mp ht
      simp only [Bool.and_eq_true] at ht'
      have h1 := (posReachMat_getD_iff (d := d) hE ⟨t.1, (hE t ht'.1).1⟩ ⟨t.2.2, (hE t ht'.1).2⟩).mp
        ht'.2.1
      have h2 := (posReachMat_getD_iff (d := d) hE ⟨t.2.2, (hE t ht'.1).2⟩ ⟨t.1, (hE t ht'.1).1⟩).mp
        ht'.2.2
      have hpp : ((Rmat.getD t.1 []).getD t.1 false) = true :=
        (posReachMat_getD_iff (d := d) hE ⟨t.1, (hE t ht'.1).1⟩ ⟨t.1, (hE t ht'.1).1⟩).mpr
          (posReachesIn_trans h1 h2)
      simp only [compOf, List.mem_filter, Bool.and_eq_true]
      exact ⟨ht, ⟨⟨⟨hpp, hpp⟩, ht'.2.1⟩, ht'.2.2⟩⟩
    let anyAllNeutral : Bool := sccEdges.any fun t =>
      (compOf t).all fun e => !ellipsoidDecide (rankTransLP d m (compOf t) e)
    let nextEdges : List TransTuple := sccEdges.filter fun t =>
      !ellipsoidDecide (rankTransLP d m (compOf t) t)
    have hStepUnfold : decompStep d m s =
        if anyAllNeutral then { s with halted := true, nonTerm := true }
        else if nextEdges.isEmpty then
          { halted := true, nonTerm := false, depth := s.depth + 1, activeEdges := [] }
        else
          { halted := false, nonTerm := false, depth := s.depth + 1,
            activeEdges := nextEdges } := by
      unfold decompStep
      simp only [hHF, Bool.false_eq_true, ↓reduceIte]
      change (if sccEdges.isEmpty then _ else _) = _
      simp only [hsccNe, Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [hStepUnfold]
    by_cases hAny : anyAllNeutral = true
    · simp only [hAny, ↓reduceIte]
      refine ⟨hSub, ?_⟩
      simp only [↓reduceIte]
      have hExAll : ∃ B ∈ sccsOf Finset.univ E, neutralTransitions B = B.transitions := by
        simp only [anyAllNeutral, List.any_eq_true, List.all_eq_true, Bool.not_eq_true'] at hAny
        rcases hAny with ⟨t, ht, hall⟩
        obtain ⟨B, hB, htB⟩ := (hMemSCCEdges t (hSubSCC.subset ht)).mp ht
        refine ⟨B, hB, Finset.Subset.antisymm (neutralTransitions_subset B) fun x hxB => ?_⟩
        rw [hCompOf ht hB htB] at hxB
        rcases (mem_edgesToFinset_iff _).mp hxB with ⟨e, heC, rfl⟩
        have hnotRank : tupleToTrans (d := d) e (hsccE e (List.mem_of_mem_filter heC)).1
            (hsccE e (List.mem_of_mem_filter heC)).2 ∉ rankableTransitions B := fun hr => by
          have htr := (hRankDec ht hB htB heC).mpr hr
          rw [hall e heC] at htr; cases htr
        have heB : tupleToTrans (d := d) e (hsccE e (List.mem_of_mem_filter heC)).1
            (hsccE e (List.mem_of_mem_filter heC)).2 ∈ B.transitions := by
          rw [hCompOf ht hB htB]; exact tupleToTrans_mem_edgesToFinset (d := d) _ heC
        rw [mem_neutralTransitions]
        exact ⟨heB, fun hr => hnotRank (mem_rankableTransitions.mpr ⟨heB, hr⟩)⟩
      rcases hExAll with ⟨B, hB, hBall⟩
      have hBtop : decompose B = ⊤ := decompose_eq_top_of_all_neutral hBall
      have hsupTop : (sccsOf Finset.univ E).sup decompose = ⊤ :=
        top_unique (hBtop ▸ Finset.le_sup hB)
      rw [hDecEq, hsupTop]; simp
    · have hAnyF : anyAllNeutral = false := Bool.eq_false_iff.mpr hAny
      simp only [hAnyF, Bool.false_eq_true, ↓reduceIte]
      have hNoAll : ∀ B ∈ sccsOf Finset.univ E, neutralTransitions B ≠ B.transitions := by
        intro B hB hBall
        apply hAny
        obtain ⟨x, hxB⟩ := B.transitions_nonempty
        have hxE : x ∈ E := (mem_sccsOf_iff.mp hB).1.2 hxB
        rcases (mem_edgesToFinset_iff hE).mp hxE with ⟨t, ht, rfl⟩
        have htSCC : t ∈ sccEdges := (hMemSCCEdges t ht).mpr ⟨B, hB, hxB⟩
        simp only [anyAllNeutral, List.any_eq_true, List.all_eq_true, Bool.not_eq_true']
        refine ⟨t, htSCC, fun e heC => Bool.eq_false_iff.mpr fun htr => ?_⟩
        have hr := (hRankDec htSCC hB hxB heC).mp htr
        have heMem : tupleToTrans (d := d) e (hsccE e (List.mem_of_mem_filter heC)).1
            (hsccE e (List.mem_of_mem_filter heC)).2 ∈ B.transitions := by
          rw [hCompOf htSCC hB hxB]; exact tupleToTrans_mem_edgesToFinset (d := d) _ heC
        rw [← hBall, mem_neutralTransitions] at heMem
        exact heMem.2 (mem_rankableTransitions.mp hr).2
      have hNextSub : nextEdges.Sublist I.transitions :=
        (List.filter_sublist.trans hSubSCC).trans hSub
      have hNextE : ∀ t ∈ nextEdges, t.1 < m ∧ t.2.2 < m := fun t ht =>
        hsccE t (List.mem_of_mem_filter ht)
      have hE'Eq : edgesToFinset (d := d) nextEdges hNextE =
          (sccsOf Finset.univ E).biUnion fun B => neutralTransitions B := by
        ext x
        rw [mem_edgesToFinset_iff hNextE, Finset.mem_biUnion]
        constructor
        · rintro ⟨t, htN, rfl⟩
          have htF := List.mem_filter.mp htN
          obtain ⟨B, hB, htB⟩ := (hMemSCCEdges t (hSubSCC.subset htF.1)).mp htF.1
          refine ⟨B, hB, mem_neutralTransitions.mpr ⟨htB, fun hr => ?_⟩⟩
          have htr := (hRankDec htF.1 hB htB (hSelfComp htF.1)).mpr
            (mem_rankableTransitions.mpr ⟨htB, hr⟩)
          have hfl : ellipsoidDecide (rankTransLP d m (compOf t) t) = false := by
            simpa using htF.2
          rw [hfl] at htr; cases htr
        · rintro ⟨B, hB, hxNeut⟩
          have hxB : x ∈ B.transitions := neutralTransitions_subset B hxNeut
          have hxE : x ∈ E := (mem_sccsOf_iff.mp hB).1.2 hxB
          rcases (mem_edgesToFinset_iff hE).mp hxE with ⟨t, ht, rfl⟩
          have htSCC : t ∈ sccEdges := (hMemSCCEdges t ht).mpr ⟨B, hB, hxB⟩
          refine ⟨t, List.mem_filter.mpr ⟨htSCC, ?_⟩, rfl⟩
          simp only [Bool.not_eq_true', Bool.eq_false_iff]
          intro htr
          have hr := (hRankDec htSCC hB hxB (hSelfComp htSCC)).mp htr
          exact (mem_neutralTransitions.mp hxNeut).2 (mem_rankableTransitions.mp hr).2
      have hDecompB : ∀ B ∈ sccsOf Finset.univ E,
          decompose B = 1 + (sccsOf B.states (neutralTransitions B)).sup decompose := by
        intro B hB
        by_cases hEmp : neutralTransitions B = ∅
        · rw [decompose_eq_one_of_neutral_empty hEmp, hEmp]
          have hs0 : sccsOf B.states (∅ : Finset (Transition d (Fin m))) = ∅ := by
            ext C; rw [mem_sccsOf_iff]; simp only [Finset.notMem_empty, iff_false]
            intro hC
            obtain ⟨e, he⟩ := C.transitions_nonempty
            exact Finset.notMem_empty e (hC.1.2 he)
          rw [hs0, Finset.sup_empty, bot_eq_zero, add_zero]
        · exact decompose_eq_one_add_sup (hNoAll B hB) hEmp
      have hSupSplit : (sccsOf Finset.univ E).sup decompose =
          1 + ((sccsOf Finset.univ E).biUnion fun B =>
            sccsOf B.states (neutralTransitions B)).sup decompose := by
        rw [Finset.sup_biUnion]
        apply le_antisymm
        · rw [Finset.sup_le_iff]
          intro B hB
          rw [hDecompB B hB]
          exact add_le_add_right
            (Finset.le_sup
              (f := fun X => (sccsOf X.states (neutralTransitions X)).sup decompose) hB) 1
        · obtain ⟨Bmax, hBmax, hEqMax⟩ := Finset.exists_mem_eq_sup' hSCCne
            (fun B => (sccsOf B.states (neutralTransitions B)).sup decompose)
          have hEq' : ((sccsOf Finset.univ E).sup fun B =>
              (sccsOf B.states (neutralTransitions B)).sup decompose) =
              (sccsOf Bmax.states (neutralTransitions Bmax)).sup decompose := by
            rw [← Finset.sup'_eq_sup hSCCne, hEqMax]
          rw [hEq', ← hDecompB Bmax hBmax]
          exact Finset.le_sup (f := decompose) hBmax
      by_cases hNextEmp : nextEdges.isEmpty = true
      · simp only [hNextEmp, ↓reduceIte]
        refine ⟨List.nil_sublist _, ?_⟩
        simp only [↓reduceIte, Bool.false_eq_true, hDepth]
        have hNextNil : nextEdges = [] := List.isEmpty_iff.mp hNextEmp
        have hE'Emp : (sccsOf Finset.univ E).biUnion (fun B => neutralTransitions B) = ∅ := by
          ext x
          rw [← hE'Eq, mem_edgesToFinset_iff hNextE]
          simp [hNextNil]
        have hAllEmp : ∀ B ∈ sccsOf Finset.univ E, neutralTransitions B = ∅ := fun B hB =>
          Finset.subset_empty.mp (hE'Emp ▸ Finset.subset_biUnion_of_mem _ hB)
        have hSup1 : (sccsOf Finset.univ E).sup decompose = 1 := by
          apply le_antisymm
          · rw [Finset.sup_le_iff]
            intro B hB
            rw [decompose_eq_one_of_neutral_empty (hAllEmp B hB)]
          · obtain ⟨B₀, hB₀⟩ := hSCCne
            rw [← decompose_eq_one_of_neutral_empty (hAllEmp B₀ hB₀)]
            exact Finset.le_sup (f := decompose) hB₀
        rw [hDecEq, hSup1, Nat.cast_add, Nat.cast_one]
      · have hNextNe : nextEdges.isEmpty = false := Bool.eq_false_iff.mpr hNextEmp
        simp only [hNextNe, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hNextSub, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, hDepth]
        have hSccsEq : sccsOf Finset.univ (edgesToFinset (d := d) nextEdges hNextE) =
            (sccsOf Finset.univ E).biUnion fun B => sccsOf B.states (neutralTransitions B) := by
          rw [hE'Eq]
          exact sccsOf_biUnion_neutral
        refine ⟨trivial, ?_, ?_, ?_⟩
        · rw [hSccsEq]
          obtain ⟨t, ht⟩ := List.isEmpty_eq_false_iff_exists_mem.mp hNextNe
          have hxMem : tupleToTrans (d := d) t (hNextE t ht).1 (hNextE t ht).2 ∈
              (sccsOf Finset.univ E).biUnion fun B => neutralTransitions B := by
            rw [← hE'Eq]; exact tupleToTrans_mem_edgesToFinset (d := d) hNextE ht
          rcases Finset.mem_biUnion.mp hxMem with ⟨B, hB, hxNeut⟩
          obtain ⟨R', hR'⟩ := sccsOf_neutralTransitions_nonempty ⟨_, hxNeut⟩
          exact ⟨R', Finset.mem_biUnion.mpr ⟨B, hB, hR'⟩⟩
        · rw [hSccsEq, hDecEq, hSupSplit, Nat.cast_add, Nat.cast_one, add_assoc]
        · intro R' hR'
          rw [hSccsEq, Finset.mem_biUnion] at hR'
          rcases hR' with ⟨B, hB, hR'B⟩
          have hLt := recursive_call_coneDim_lt (mem_sccsOf_iff.mp hB).2.1 (hNoAll B hB) hR'B
          have hBdim := hDimLe B hB
          omega

private theorem decompInv_iterate (I : VASSInstance) (hV : I.Valid)
    (hSC : (I.toVASS hV).StronglyConnected) (k : ℕ) :
    DecompInv I hV k ((decompStep I.dim I.numStates)^[k]
      { halted := false, nonTerm := false, depth := 0, activeEdges := I.transitions }) := by
  induction k with
  | zero => exact decompInv_zero I hV hSC
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact decompInv_step I hV ih

/-- **Functional correctness of the polynomial-time Algorithm 1 realization**
(`thm:termination-dimension`): on every strongly connected valid VASS instance `I`,
`algoMainExec I` equals `classifyVASS (I.toVASS hV)`. -/
theorem algoMainExec_eq_classifyVASS (I : VASSInstance) (hV : I.Valid)
    (hSC : (I.toVASS hV).StronglyConnected) :
    algoMainExec I = classifyVASS (I.toVASS hV) := by
  have hInv := decompInv_iterate I hV hSC (I.dim + 1)
  change DecompInv I hV (I.dim + 1) (decompRun I) at hInv
  rcases hInv with ⟨_, hBody⟩
  have hHalted : (decompRun I).halted = true := by
    by_contra hnot
    have hF := Bool.eq_false_iff.mpr hnot
    simp only [hF, Bool.false_eq_true, ↓reduceIte] at hBody
    rcases hBody with ⟨_, ⟨R, hR⟩, _, hDim⟩
    have := hDim R hR
    omega
  simp only [hHalted, ↓reduceIte] at hBody
  unfold algoMainExec
  by_cases hNT : (decompRun I).nonTerm = true
  · simp only [hNT, ↓reduceIte] at hBody ⊢
    exact ((classifyVASS_eq_nonTerminating_iff (I.toVASS hV)).mpr hBody).symm
  · have hNTF := Bool.eq_false_iff.mpr hNT
    simp only [hNTF, Bool.false_eq_true, ↓reduceIte] at hBody ⊢
    have hE : ∀ t ∈ I.transitions, t.1 < I.numStates ∧ t.2.2 < I.numStates := fun t ht =>
      ⟨(hV.2.2.1 t ht).1, (hV.2.2.1 t ht).2.1⟩
    symm
    rw [classifyVASS_eq_bound_iff]
    refine ⟨hBody, ?_⟩
    rw [ellipsoidDecide_eq_true_iff]
    exact posQRFLP_mem_iff hV.1 hE rfl

end Papers.arxiv_1804_10985

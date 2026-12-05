module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Hao Low, Vadym Kliuchnikov, Luke
   Schaeffer, "Trading T gates for dirty qubits in state preparation and unitary synthesis",
   arXiv:1812.00954, https://arxiv.org/abs/1812.00954, DOI:
   https://doi.org/10.22331/q-2024-06-17-1375. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_00954.Gadgets
import Mathlib.Data.Nat.Log

/-!
# Appendix B.1 (Part 1): Linear, Ladder, and Binary-Tree Quantum Fanout `CNOT_n`

This module formalizes the linear, ladder (`Ladder_n`), and binary-tree logarithmic-depth
implementations of multi-target `CNOT_n` (`eq:CNOT_n`, `main.tex:445-471`) from Low,
Kliuchnikov, and Schaeffer (`arXiv:1812.00954`), together with the general classical-circuit
inversion lemma `eval_dagger_ket_of_classical`.

## Main definitions

* `fanoutMap`: classical XOR-fanout map on a control wire and target list.
* `cnotFanoutLinear`, `ladderCircuit`, `cnotFanoutLadder`: linear and ladder `CNOT_n`.
* `broadcastTree`, `cnotFanoutTree`: ancilla-free `2⌈log₂ n⌉ + 1`-depth `CNOT_n`.

## Main results

* `eval_dagger_ket_of_classical`: inversion of any classical layered Clifford+T circuit.
* `cnotFanoutLinear_eval_ket`, `cnotFanoutLadder_eval_ket`, `cnotFanoutTree_eval_ket`:
  exact `CNOT_n` action and depth/CNOT/T-count bounds (Table 3).
-/

public section

namespace Papers.arxiv_1812_00954

open Cslib.Quantum Finset Real

/-! ### Auxiliary classical-circuit and wire-set helpers -/

/-- Any classical layered circuit `C |x⟩ = |f x⟩` induces a bijection `f` whose inverse is
realized by `C.dagger`. -/
theorem eval_dagger_ket_of_classical {m : ℕ} {C : LayeredCircuit m}
    {f : (Fin m → Bool) → Fin m → Bool} (hC : ∀ z, C.eval (ket z) = ket (f z))
    (x : Fin m → Bool) :
    ∃ z, f z = x ∧ C.dagger.eval (ket x) = ket z := by
  have hinj : Function.Injective f := fun a b hab ↦ by
    have h2 : ket a = ket b := C.eval.injective (by rw [hC, hC, hab])
    by_contra hne
    have hval := congrFun (congrArg WithLp.ofLp h2) a
    simp [ket_apply, hne] at hval
  obtain ⟨z, rfl⟩ := Finite.injective_iff_surjective.mp hinj x
  exact ⟨z, rfl, by rw [← hC z, LayeredCircuit.eval_dagger_eval]⟩

/-- Boolean XOR-fanout map flipping every wire in `tgts` when `x ctrl = true`. -/
def fanoutMap {m : ℕ} (ctrl : Fin m) (tgts : List (Fin m)) (x : Fin m → Bool) : Fin m → Bool :=
  fun q ↦ if q ∈ tgts then x q ^^ x ctrl else x q

@[simp] theorem fanoutMap_apply {m : ℕ} (ctrl : Fin m) (tgts : List (Fin m))
    (x : Fin m → Bool) (q : Fin m) :
    fanoutMap ctrl tgts x q = if q ∈ tgts then x q ^^ x ctrl else x q := by rfl

/-! ### Appendix B.1: Linear, Ladder, Binary-Tree, and Optimal-Depth `CNOT_n` -/

/-- Linear-depth `CNOT_n` circuit (`main.tex:452`): `n` sequential CNOTs controlled by `ctrl`. -/
def cnotFanoutLinear {m : ℕ} (ctrl : Fin m) :
    (tgts : List (Fin m)) → ctrl ∉ tgts → LayeredCircuit m
  | [], _ => LayeredCircuit.empty m
  | t :: ts, hctrl =>
    (LayeredCircuit.single
      (CliffordTGate.cnot ctrl t (fun h ↦ hctrl (h ▸ List.mem_cons_self ..)))).append
      (cnotFanoutLinear ctrl ts (fun h ↦ hctrl (List.mem_cons_of_mem _ h)))

theorem cnotFanoutLinear_tCount {m : ℕ} (ctrl : Fin m) (tgts : List (Fin m))
    (hctrl : ctrl ∉ tgts) : (cnotFanoutLinear ctrl tgts hctrl).tCount = 0 := by
  induction tgts with
  | nil => simp [cnotFanoutLinear]
  | cons t ts ih =>
    simp only [cnotFanoutLinear, LayeredCircuit.tCount_append, LayeredCircuit.tCount_single, ih]
    rfl

theorem cnotFanoutLinear_tDepth {m : ℕ} (ctrl : Fin m) (tgts : List (Fin m))
    (hctrl : ctrl ∉ tgts) : (cnotFanoutLinear ctrl tgts hctrl).tDepth = 0 := by
  induction tgts with
  | nil => simp [cnotFanoutLinear]
  | cons t ts ih =>
    simp only [cnotFanoutLinear, LayeredCircuit.tDepth_append, LayeredCircuit.tDepth_single, ih]
    rfl

theorem cnotFanoutLinear_depth {m : ℕ} (ctrl : Fin m) (tgts : List (Fin m))
    (hctrl : ctrl ∉ tgts) : (cnotFanoutLinear ctrl tgts hctrl).depth = tgts.length := by
  induction tgts with
  | nil => simp [cnotFanoutLinear]
  | cons t ts ih => simp [cnotFanoutLinear, ih, Nat.add_comm]

theorem cnotFanoutLinear_cliffordDepth {m : ℕ} (ctrl : Fin m) (tgts : List (Fin m))
    (hctrl : ctrl ∉ tgts) : (cnotFanoutLinear ctrl tgts hctrl).cliffordDepth = tgts.length := by
  induction tgts with
  | nil => simp [cnotFanoutLinear]
  | cons t ts ih =>
    simp only [cnotFanoutLinear, LayeredCircuit.cliffordDepth_append,
      LayeredCircuit.cliffordDepth_single, ih, List.length_cons]
    change 1 + ts.length = ts.length + 1
    omega

theorem cnotFanoutLinear_cnotCount {m : ℕ} (ctrl : Fin m) (tgts : List (Fin m))
    (hctrl : ctrl ∉ tgts) : (cnotFanoutLinear ctrl tgts hctrl).cnotCount = tgts.length := by
  induction tgts with
  | nil => simp [cnotFanoutLinear]
  | cons t ts ih =>
    simp only [cnotFanoutLinear, LayeredCircuit.cnotCount_append, LayeredCircuit.cnotCount_single,
      ih, List.length_cons]
    change 1 + ts.length = ts.length + 1
    omega

theorem cnotFanoutLinear_wireSet {m : ℕ} (ctrl : Fin m) (tgts : List (Fin m))
    (hctrl : ctrl ∉ tgts) {q : Fin m}
    (hq : q ∈ (cnotFanoutLinear ctrl tgts hctrl).wireSet) : q = ctrl ∨ q ∈ tgts := by
  induction tgts with
  | nil => simp [cnotFanoutLinear] at hq
  | cons t ts ih =>
    simp only [cnotFanoutLinear, LayeredCircuit.wireSet_append, LayeredCircuit.wireSet_single,
      Finset.mem_union] at hq
    rcases hq with h1 | h2
    · simp only [CliffordTGate.wireSet_cnot, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_self ..)
    · rcases ih _ h2 with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ hmem)

theorem cnotFanoutLinear_eval_ket {m : ℕ} (ctrl : Fin m) (tgts : List (Fin m))
    (hnd : tgts.Nodup) (hctrl : ctrl ∉ tgts) (x : Fin m → Bool) :
    (cnotFanoutLinear ctrl tgts hctrl).eval (ket x) = ket (fanoutMap ctrl tgts x) := by
  induction tgts generalizing x with
  | nil =>
    rw [show fanoutMap ctrl [] x = x from funext fun _ ↦ by simp [fanoutMap]]
    simp [cnotFanoutLinear]
  | cons t ts ih =>
    obtain ⟨ht_ts, hnd_ts⟩ := List.nodup_cons.mp hnd
    have hct : ctrl ≠ t := fun h ↦ hctrl (h ▸ List.mem_cons_self ..)
    simp only [cnotFanoutLinear, LayeredCircuit.eval_append, LayeredCircuit.eval_single,
      CliffordTGate.eval_cnot_ket]
    rw [ih hnd_ts (fun h ↦ hctrl (List.mem_cons_of_mem _ h))]
    congr 1; funext q
    simp only [fanoutMap, List.mem_cons]
    by_cases hqts : q ∈ ts
    · have hqt : q ≠ t := fun h ↦ ht_ts (h ▸ hqts)
      simp [hqts, Function.update_of_ne hqt, Function.update_of_ne hct]
    · by_cases hqt : q = t
      · subst hqt; simp [hqts, Function.update_self]
      · simp [hqts, hqt]

/-- Prefix-XOR `Ladder_n` circuit (`main.tex:454-461`):
`CNOT(q_0, q_1), ..., CNOT(q_{n-2}, q_{n-1})`. -/
def ladderCircuit {m : ℕ} : (qs : List (Fin m)) → qs.Nodup → LayeredCircuit m
  | [], _ => LayeredCircuit.empty m
  | [_], _ => LayeredCircuit.empty m
  | a :: b :: rest, hnd =>
    let hab : a ≠ b := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
    (LayeredCircuit.single (CliffordTGate.cnot a b hab)).append
      (ladderCircuit (b :: rest) (List.nodup_cons.mp hnd).2)

theorem ladderCircuit_tCount {m : ℕ} (qs : List (Fin m)) (hnd : qs.Nodup) :
    (ladderCircuit qs hnd).tCount = 0 := by
  match qs with
  | [] => simp [ladderCircuit]
  | [_] => simp [ladderCircuit]
  | a :: b :: rest =>
    simp only [ladderCircuit, LayeredCircuit.tCount_append, LayeredCircuit.tCount_single,
      ladderCircuit_tCount (b :: rest) (List.nodup_cons.mp hnd).2]
    rfl

theorem ladderCircuit_depth {m : ℕ} (qs : List (Fin m)) (hnd : qs.Nodup) :
    (ladderCircuit qs hnd).depth = qs.length - 1 := by
  match qs with
  | [] => simp [ladderCircuit]
  | [_] => simp [ladderCircuit]
  | a :: b :: rest =>
    simp only [ladderCircuit, LayeredCircuit.depth_append, LayeredCircuit.depth_single,
      ladderCircuit_depth (b :: rest) (List.nodup_cons.mp hnd).2, List.length_cons]
    omega

theorem ladderCircuit_cnotCount {m : ℕ} (qs : List (Fin m)) (hnd : qs.Nodup) :
    (ladderCircuit qs hnd).cnotCount = qs.length - 1 := by
  match qs with
  | [] => simp [ladderCircuit]
  | [_] => simp [ladderCircuit]
  | a :: b :: rest =>
    simp only [ladderCircuit, LayeredCircuit.cnotCount_append, LayeredCircuit.cnotCount_single,
      ladderCircuit_cnotCount (b :: rest) (List.nodup_cons.mp hnd).2, List.length_cons]
    change 1 + rest.length = rest.length + 1
    omega

/-- Classical prefix-XOR map realized by `ladderCircuit`. -/
def ladderMap {m : ℕ} : List (Fin m) → (Fin m → Bool) → Fin m → Bool
  | [], x => x
  | [_], x => x
  | a :: b :: rest, x => ladderMap (b :: rest) (Function.update x b (x b ^^ x a))

theorem ladderCircuit_eval_ket {m : ℕ} (qs : List (Fin m)) (hnd : qs.Nodup) (x : Fin m → Bool) :
    (ladderCircuit qs hnd).eval (ket x) = ket (ladderMap qs x) := by
  match qs with
  | [] => simp [ladderCircuit, ladderMap]
  | [_] => simp [ladderCircuit, ladderMap]
  | a :: b :: rest =>
    simp only [ladderCircuit, ladderMap, LayeredCircuit.eval_append, LayeredCircuit.eval_single,
      CliffordTGate.eval_cnot_ket]
    exact ladderCircuit_eval_ket (b :: rest) (List.nodup_cons.mp hnd).2 _

private theorem ladderMap_flip_head {m : ℕ} (a : Fin m) (rest : List (Fin m))
    (hnd : (a :: rest).Nodup) (x : Fin m → Bool) :
    ladderMap (a :: rest) (Function.update x a (!x a)) =
      fun q ↦ if q ∈ a :: rest then !(ladderMap (a :: rest) x q)
        else ladderMap (a :: rest) x q := by
  induction rest generalizing a x with
  | nil =>
    funext q; simp only [ladderMap, List.mem_singleton]
    by_cases hqa : q = a
    · subst hqa; simp
    · simp [hqa]
  | cons b rest ih =>
    obtain ⟨ha, hnd_br⟩ := List.nodup_cons.mp hnd
    have hab : a ≠ b := fun h ↦ ha (h ▸ List.mem_cons_self ..)
    have hupd : Function.update (Function.update x a (!x a)) b
          (Function.update x a (!x a) b ^^ Function.update x a (!x a) a) =
        Function.update (Function.update (Function.update x b (x b ^^ x a)) a (!x a)) b
          (!(x b ^^ x a)) := by
      funext r
      by_cases hrb : r = b
      · subst hrb; simp [Function.update_of_ne hab.symm, Function.update_self]
      · by_cases hra : r = a
        · subst hra; simp [Function.update_of_ne hab, Function.update_self]
        · simp [Function.update_of_ne hrb, Function.update_of_ne hra]
    simp only [ladderMap, hupd]
    set y := Function.update x b (x b ^^ x a)
    have hya : (!x a) = (!y a) := by simp [y, Function.update_of_ne hab]
    have hyb : (!(x b ^^ x a)) = (!y b) := by simp [y]
    rw [hya, hyb]
    have hcomm : ∀ (l : List (Fin m)) (z : Fin m → Bool), a ∉ l →
        ladderMap l (Function.update z a (!z a)) =
          Function.update (ladderMap l z) a (!(ladderMap l z a)) := by
      intro l z hal
      induction l generalizing z with
      | nil => funext r; by_cases h : r = a <;> simp [ladderMap, h, Function.update_of_ne]
      | cons c cs ihc =>
        cases cs with
        | nil => funext r; by_cases h : r = a <;> simp [ladderMap, h, Function.update_of_ne]
        | cons d ds =>
          have hac : a ≠ c := fun h ↦ hal (h ▸ List.mem_cons_self ..)
          have had : a ≠ d := fun h ↦ hal (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hal' : a ∉ d :: ds := fun h ↦ hal (List.mem_cons_of_mem _ h)
          simp only [ladderMap]
          have hsw : Function.update (Function.update z a (!z a)) d
                (Function.update z a (!z a) d ^^ Function.update z a (!z a) c) =
              Function.update (Function.update z d (z d ^^ z c)) a
                (!(Function.update z d (z d ^^ z c) a)) := by
            funext r
            by_cases hra : r = a
            · subst hra; simp [Function.update_of_ne had, Function.update_self]
            · by_cases hrd : r = d
              · subst hrd
                simp [Function.update_of_ne had.symm, Function.update_of_ne hac.symm,
                  Function.update_self]
              · simp [Function.update_of_ne hra, Function.update_of_ne hrd]
          rw [hsw, ihc _ hal']
    have hcomm1 := hcomm (b :: rest) (Function.update y b (!y b)) ha
    have hsw2 : Function.update (Function.update y a (!y a)) b (!y b) =
        Function.update (Function.update y b (!y b)) a (!(Function.update y b (!y b) a)) := by
      funext r
      by_cases hrb : r = b
      · subst hrb; simp [Function.update_of_ne hab.symm, Function.update_self]
      · by_cases hra : r = a
        · subst hra; simp [Function.update_of_ne hab, Function.update_self]
        · simp [Function.update_of_ne hrb, Function.update_of_ne hra]
    rw [hsw2, hcomm1, ih b hnd_br y]
    funext q
    by_cases hqa : q = a
    · subst hqa; simp [ha]
    · simp [hqa]

/-- Ladder-based `CNOT_n` (`main.tex:463`): `Ladder† · CNOT(ctrl, head) · Ladder`
of depth `2n - 1`. -/
def cnotFanoutLadder {m : ℕ} (ctrl : Fin m) :
    (tgts : List (Fin m)) → tgts.Nodup → ctrl ∉ tgts → LayeredCircuit m
  | [], _, _ => LayeredCircuit.empty m
  | t :: ts, hnd, hctrl =>
    let L := ladderCircuit (t :: ts) hnd
    let hct : ctrl ≠ t := fun h ↦ hctrl (h ▸ List.mem_cons_self ..)
    L.dagger.append ((LayeredCircuit.single (CliffordTGate.cnot ctrl t hct)).append L)

theorem cnotFanoutLadder_depth {m : ℕ} (ctrl : Fin m) (t : Fin m) (ts : List (Fin m))
    (hnd : (t :: ts).Nodup) (hctrl : ctrl ∉ t :: ts) :
    (cnotFanoutLadder ctrl (t :: ts) hnd hctrl).depth = 2 * (t :: ts).length - 1 := by
  simp only [cnotFanoutLadder, LayeredCircuit.depth_append, LayeredCircuit.depth_dagger,
    LayeredCircuit.depth_single, ladderCircuit_depth, List.length_cons]
  omega

theorem cnotFanoutLadder_eval_ket {m : ℕ} (ctrl : Fin m) (tgts : List (Fin m))
    (hnd : tgts.Nodup) (hctrl : ctrl ∉ tgts) (x : Fin m → Bool) :
    (cnotFanoutLadder ctrl tgts hnd hctrl).eval (ket x) = ket (fanoutMap ctrl tgts x) := by
  cases tgts with
  | nil =>
    rw [show fanoutMap ctrl [] x = x from funext fun _ ↦ by simp [fanoutMap]]
    simp [cnotFanoutLadder]
  | cons t ts =>
    simp only [cnotFanoutLadder, LayeredCircuit.eval_append, LayeredCircuit.eval_single]
    obtain ⟨z, hzx, hdag⟩ := eval_dagger_ket_of_classical (ladderCircuit_eval_ket (t :: ts) hnd) x
    have hzc : z ctrl = x ctrl := by
      have hoff : ∀ (l : List (Fin m)) (w : Fin m → Bool),
          ctrl ∉ l → ladderMap l w ctrl = w ctrl := by
        intro l w hcl
        induction l generalizing w with
        | nil => rfl
        | cons a as iha =>
          cases as with
          | nil => rfl
          | cons b bs =>
            have hcb : ctrl ≠ b := fun h ↦ hcl (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
            rw [ladderMap, iha _ (fun h ↦ hcl (List.mem_cons_of_mem _ h)),
              Function.update_of_ne hcb]
      rw [← hzx, hoff (t :: ts) z hctrl]
    rw [hdag, CliffordTGate.eval_cnot_ket, hzc, ladderCircuit_eval_ket]
    cases hx : x ctrl
    · simp only [Bool.bne_false, Function.update_eq_self, hzx]
      congr 1; funext q; simp [fanoutMap, hx]
    · simp only [Bool.bne_true, ladderMap_flip_head t ts hnd z, hzx]
      congr 1; funext q; simp [fanoutMap, hx]

/-- Classical broadcast-tree map realized by `broadcastTree`. -/
def broadcastTreeMap {m : ℕ} (qs : List (Fin m)) (x : Fin m → Bool) : Fin m → Bool :=
  if h : qs.length ≤ 1 then x
  else
    match qs.take ((qs.length + 1) / 2), qs.drop ((qs.length + 1) / 2) with
    | a :: _, b :: _ =>
      have : (qs.take ((qs.length + 1) / 2)).length < qs.length := by
        simp only [List.length_take]; omega
      have : (qs.drop ((qs.length + 1) / 2)).length < qs.length := by
        simp only [List.length_drop]; omega
      broadcastTreeMap (qs.drop ((qs.length + 1) / 2))
        (broadcastTreeMap (qs.take ((qs.length + 1) / 2)) (Function.update x b (x b ^^ x a)))
    | _, _ => x
termination_by qs.length

private theorem broadcastTreeMap_of_le_one {m : ℕ} {qs : List (Fin m)} (h : qs.length ≤ 1)
    (x : Fin m → Bool) : broadcastTreeMap qs x = x := by
  conv_lhs => rw [broadcastTreeMap]
  simp [h]

private theorem broadcastTreeMap_of_split {m : ℕ} {qs : List (Fin m)} (h : ¬qs.length ≤ 1)
    {a b : Fin m} {as bs : List (Fin m)}
    (hL : qs.take ((qs.length + 1) / 2) = a :: as)
    (hR : qs.drop ((qs.length + 1) / 2) = b :: bs) (x : Fin m → Bool) :
    broadcastTreeMap qs x =
      broadcastTreeMap (b :: bs)
        (broadcastTreeMap (a :: as) (Function.update x b (x b ^^ x a))) := by
  conv_lhs => rw [broadcastTreeMap]
  rw [dite_eq_right_of_eq_false (eq_false h)]
  split
  · rename_i a' as' b' bs' hL' hR'
    have hLa : a' = a ∧ as' = as := List.cons.inj (hL'.symm.trans hL)
    have hRb : b' = b ∧ bs' = bs := List.cons.inj (hR'.symm.trans hR)
    rcases hLa with ⟨rfl, rfl⟩; rcases hRb with ⟨rfl, rfl⟩
    dsimp only; rw [hL, hR]
  · rename_i heq
    exact (heq a as b bs hL hR).elim

private theorem list_split_mid {α : Type*} {qs : List α} (h : ¬qs.length ≤ 1) :
    ∃ (a : α) (as : List α) (b : α) (bs : List α),
      qs.take ((qs.length + 1) / 2) = a :: as ∧
      qs.drop ((qs.length + 1) / 2) = b :: bs ∧
      (a :: as).length < qs.length ∧ (b :: bs).length < qs.length := by
  have hLlen : 1 ≤ (qs.take ((qs.length + 1) / 2)).length := by
    simp only [List.length_take]; omega
  have hRlen : 1 ≤ (qs.drop ((qs.length + 1) / 2)).length := by
    simp only [List.length_drop]; omega
  cases hL : qs.take ((qs.length + 1) / 2) with
  | nil => rw [hL] at hLlen; simp at hLlen
  | cons a as =>
    cases hR : qs.drop ((qs.length + 1) / 2) with
    | nil => rw [hR] at hRlen; simp at hRlen
    | cons b bs =>
      exact ⟨a, as, b, bs, rfl, rfl, by rw [← hL, List.length_take]; omega,
        by rw [← hR, List.length_drop]; omega⟩

private theorem broadcastTreeMap_eq_off {m : ℕ} (qs : List (Fin m)) (x : Fin m → Bool)
    (q : Fin m) (hq : q ∉ qs) : broadcastTreeMap qs x q = x q := by
  by_cases h : qs.length ≤ 1
  · rw [broadcastTreeMap_of_le_one h]
  · obtain ⟨a, as, b, bs, hL, hR, h1, h2⟩ := list_split_mid h
    have hqL : q ∉ a :: as := fun hm ↦ hq (List.mem_of_mem_take (hL.symm ▸ hm))
    have hqR : q ∉ b :: bs := fun hm ↦ hq (List.mem_of_mem_drop (hR.symm ▸ hm))
    have hqb : q ≠ b := fun heq ↦ hqR (heq ▸ List.mem_cons_self ..)
    rw [broadcastTreeMap_of_split h hL hR,
      broadcastTreeMap_eq_off (b :: bs) _ q hqR,
      broadcastTreeMap_eq_off (a :: as) _ q hqL,
      Function.update_of_ne hqb]
termination_by qs.length

private theorem broadcastTreeMap_congr_on {m : ℕ} (qs : List (Fin m)) (x y : Fin m → Bool)
    (hxy : ∀ q ∈ qs, x q = y q) (q : Fin m) (hq : q ∈ qs) :
    broadcastTreeMap qs x q = broadcastTreeMap qs y q := by
  by_cases h : qs.length ≤ 1
  · rw [broadcastTreeMap_of_le_one h, broadcastTreeMap_of_le_one h]; exact hxy q hq
  · obtain ⟨a, as, b, bs, hL, hR, h1, h2⟩ := list_split_mid h
    have ha : a ∈ qs := List.mem_of_mem_take (hL.symm ▸ List.mem_cons_self ..)
    have hb : b ∈ qs := List.mem_of_mem_drop (hR.symm ▸ List.mem_cons_self ..)
    have hupd : ∀ r ∈ qs,
        Function.update x b (x b ^^ x a) r = Function.update y b (y b ^^ y a) r := by
      intro r hr
      by_cases hrb : r = b
      · subst hrb; simp [hxy a ha, hxy r hr]
      · simp [Function.update_of_ne hrb, hxy r hr]
    have hL_eq : ∀ r ∈ a :: as,
        broadcastTreeMap (a :: as) (Function.update x b (x b ^^ x a)) r =
        broadcastTreeMap (a :: as) (Function.update y b (y b ^^ y a)) r := fun r hr ↦
      broadcastTreeMap_congr_on (a :: as) _ _
        (fun w hw ↦ hupd w (List.mem_of_mem_take (hL.symm ▸ hw))) r hr
    rw [broadcastTreeMap_of_split h hL hR, broadcastTreeMap_of_split h hL hR]
    by_cases hqR : q ∈ b :: bs
    · refine broadcastTreeMap_congr_on (b :: bs) _ _ (fun w hw ↦ ?_) q hqR
      by_cases hwL : w ∈ a :: as
      · exact hL_eq w hwL
      · rw [broadcastTreeMap_eq_off (a :: as) _ w hwL,
          broadcastTreeMap_eq_off (a :: as) _ w hwL]
        exact hupd w (List.mem_of_mem_drop (hR.symm ▸ hw))
    · have hqL : q ∈ a :: as := by
        have : q ∈ qs.take ((qs.length + 1) / 2) ++ qs.drop ((qs.length + 1) / 2) := by
          rwa [List.take_append_drop]
        rw [hL, hR, List.mem_append] at this
        exact this.resolve_right hqR
      rw [broadcastTreeMap_eq_off (b :: bs) _ q hqR,
        broadcastTreeMap_eq_off (b :: bs) _ q hqR]
      exact hL_eq q hqL
termination_by qs.length

private theorem broadcastTreeMap_flip_head {m : ℕ} (a : Fin m) (rest : List (Fin m))
    (hnd : (a :: rest).Nodup) (x : Fin m → Bool) :
    broadcastTreeMap (a :: rest) (Function.update x a (!x a)) =
      fun q ↦ if q ∈ a :: rest then !(broadcastTreeMap (a :: rest) x q)
        else broadcastTreeMap (a :: rest) x q := by
  funext q
  by_cases hlen : (a :: rest).length ≤ 1
  · have hrest : rest = [] := by cases rest <;> simp_all
    subst hrest
    rw [broadcastTreeMap_of_le_one hlen, broadcastTreeMap_of_le_one hlen]
    by_cases hqa : q = a
    · subst hqa; simp
    · simp [hqa]
  · set k := ((a :: rest).length + 1) / 2 with hk_def
    have hk_pos : 1 ≤ k := by rw [hk_def]; simp only [List.length_cons]; omega
    have hLlen : 1 ≤ ((a :: rest).take k).length := by
      simp only [List.length_take, hk_def]; omega
    have hRlen : 1 ≤ ((a :: rest).drop k).length := by
      simp only [List.length_drop, hk_def]; omega
    have hnd_app : ((a :: rest).take k ++ (a :: rest).drop k).Nodup := by
      rwa [List.take_append_drop]
    have hdisj : ∀ w, w ∈ (a :: rest).take k → w ∉ (a :: rest).drop k :=
      fun w hwL hwR ↦ (List.nodup_append.mp hnd_app).2.2 w hwL w hwR rfl
    have hndL : ((a :: rest).take k).Nodup := (List.nodup_append.mp hnd_app).1
    have hndR : ((a :: rest).drop k).Nodup := (List.nodup_append.mp hnd_app).2.1
    have hLhead : ∃ as, (a :: rest).take k = a :: as := by
      cases hk0 : k with
      | zero => omega
      | succ k' => exact ⟨rest.take k', rfl⟩
    obtain ⟨as, hL⟩ := hLhead
    cases hR : (a :: rest).drop k with
    | nil => rw [hR] at hRlen; simp at hRlen
    | cons b bs =>
      have hab : a ≠ b := fun heq ↦
        hdisj a (hL.symm ▸ List.mem_cons_self ..) (hR.symm ▸ heq ▸ List.mem_cons_self ..)
      have h1 : (a :: as).length < (a :: rest).length := by
        rw [← hL, List.length_take, hk_def]; omega
      have h2 : (b :: bs).length < (a :: rest).length := by
        rw [← hR, List.length_drop, hk_def]; omega
      have h1' : as.length < rest.length := by simp only [List.length_cons] at h1; omega
      have h2' : bs.length < rest.length := by simp only [List.length_cons] at h2; omega
      rw [hL] at hndL hdisj
      rw [hR] at hndR hdisj
      rw [broadcastTreeMap_of_split hlen hL hR, broadcastTreeMap_of_split hlen hL hR]
      have hupd_eq : Function.update (Function.update x a (!x a)) b
            (Function.update x a (!x a) b ^^ Function.update x a (!x a) a) =
          Function.update (Function.update (Function.update x b (x b ^^ x a)) a (!x a)) b
            (!(x b ^^ x a)) := by
        funext r
        by_cases hrb : r = b
        · subst hrb; simp [Function.update_of_ne hab.symm, Function.update_self]
        · by_cases hra : r = a
          · subst hra; simp [Function.update_of_ne hab, Function.update_self]
          · simp [Function.update_of_ne hrb, Function.update_of_ne hra]
      rw [hupd_eq]
      set y := Function.update x b (x b ^^ x a)
      have hya : (!x a) = (!y a) := by simp [y, Function.update_of_ne hab]
      have hyb : (!(x b ^^ x a)) = (!y b) := by simp [y]
      rw [hya, hyb]
      have hL_comm : broadcastTreeMap (a :: as)
            (Function.update (Function.update y a (!y a)) b (!y b)) =
          Function.update (broadcastTreeMap (a :: as) (Function.update y a (!y a))) b (!y b) := by
        funext r
        by_cases hrL : r ∈ a :: as
        · have hrb : r ≠ b := fun heq ↦ hdisj r hrL (heq ▸ List.mem_cons_self ..)
          rw [Function.update_of_ne hrb]
          refine broadcastTreeMap_congr_on (a :: as) _ _ (fun w hw ↦ ?_) r hrL
          have hwb : w ≠ b := fun heq ↦ hdisj w hw (heq ▸ List.mem_cons_self ..)
          simp [Function.update_of_ne hwb]
        · rw [broadcastTreeMap_eq_off (a :: as) _ r hrL]
          by_cases hrb : r = b
          · subst hrb; simp
          · rw [Function.update_of_ne hrb, Function.update_of_ne hrb,
              broadcastTreeMap_eq_off (a :: as) _ r hrL]
      rw [hL_comm, broadcastTreeMap_flip_head a as hndL y]
      have hR_arg : ∀ w ∈ b :: bs,
          Function.update
            (fun r ↦ if r ∈ a :: as then !broadcastTreeMap (a :: as) y r
              else broadcastTreeMap (a :: as) y r) b (!y b) w =
          Function.update (broadcastTreeMap (a :: as) y) b
            (!broadcastTreeMap (a :: as) y b) w := by
        intro w hw
        have hwL : w ∉ a :: as := fun h' ↦ hdisj w h' hw
        by_cases hwb : w = b
        · subst hwb
          have hbL : w ∉ a :: as := fun h' ↦ hdisj w h' (List.mem_cons_self ..)
          simp [broadcastTreeMap_eq_off (a :: as) y w hbL]
        · simp only [Function.update_of_ne hwb, hwL, ↓reduceIte]
      have hmem_iff : q ∈ a :: rest ↔ q ∈ a :: as ∨ q ∈ b :: bs := by
        rw [← List.mem_append, ← hL, ← hR, List.take_append_drop]
      by_cases hqR : q ∈ b :: bs
      · have hq_in : q ∈ a :: rest := hmem_iff.mpr (Or.inr hqR)
        simp only [hq_in, ↓reduceIte]
        rw [broadcastTreeMap_congr_on (b :: bs) _ _ hR_arg q hqR,
          congrFun (broadcastTreeMap_flip_head b bs hndR (broadcastTreeMap (a :: as) y)) q]
        simp only [hqR, ↓reduceIte]
      · rw [broadcastTreeMap_eq_off (b :: bs) _ q hqR, broadcastTreeMap_eq_off (b :: bs) _ q hqR]
        have hqb : q ≠ b := fun heq ↦ hqR (heq ▸ List.mem_cons_self ..)
        rw [Function.update_of_ne hqb]
        by_cases hqL : q ∈ a :: as
        · have hqin : q ∈ a :: rest := hmem_iff.mpr (Or.inl hqL)
          simp only [hqL, hqin, ↓reduceIte]
        · have hqout : q ∉ a :: rest := fun hm ↦ (hmem_iff.mp hm).elim hqL hqR
          simp only [hqL, hqout, ↓reduceIte]
termination_by (a :: rest).length

private def broadcastTreeAux {m : ℕ} (qs : List (Fin m)) (hnd : qs.Nodup) :
    { C : LayeredCircuit m // ∀ q ∈ C.wireSet, q ∈ qs } :=
  if h : qs.length ≤ 1 then ⟨LayeredCircuit.empty m, fun _ hq ↦ by simp at hq⟩
  else
    have hnd_app : (qs.take ((qs.length + 1) / 2) ++ qs.drop ((qs.length + 1) / 2)).Nodup := by
      rwa [List.take_append_drop]
    have hndL : (qs.take ((qs.length + 1) / 2)).Nodup := (List.nodup_append.mp hnd_app).1
    have hndR : (qs.drop ((qs.length + 1) / 2)).Nodup := (List.nodup_append.mp hnd_app).2.1
    have hdisjLR : ∀ w ∈ qs.take ((qs.length + 1) / 2), w ∉ qs.drop ((qs.length + 1) / 2) :=
      fun w hwL hwR ↦ (List.nodup_append.mp hnd_app).2.2 w hwL w hwR rfl
    match hL : qs.take ((qs.length + 1) / 2), hR : qs.drop ((qs.length + 1) / 2) with
    | a :: as, b :: bs =>
      have h1 : (a :: as).length < qs.length := by rw [← hL, List.length_take]; omega
      have h2 : (b :: bs).length < qs.length := by rw [← hR, List.length_drop]; omega
      have hab : a ≠ b := fun heq ↦
        hdisjLR a (by rw [hL]; exact List.mem_cons_self ..)
          (by rw [hR, ← heq]; exact List.mem_cons_self ..)
      let CL := broadcastTreeAux (a :: as) (hL ▸ hndL)
      let CR := broadcastTreeAux (b :: bs) (hR ▸ hndR)
      ⟨(LayeredCircuit.single (CliffordTGate.cnot a b hab)).append
        (LayeredCircuit.parallel CL.1 CR.1 (by
          rw [Finset.disjoint_left]
          intro q hqL hqR
          exact hdisjLR q (by rw [hL]; exact CL.2 q hqL) (by rw [hR]; exact CR.2 q hqR))),
        fun q hq ↦ by
          simp only [LayeredCircuit.wireSet_append, LayeredCircuit.wireSet_single,
            Finset.mem_union] at hq
          rcases hq with hgate | hpar
          · simp only [CliffordTGate.wireSet_cnot, Finset.mem_insert, Finset.mem_singleton] at hgate
            rcases hgate with rfl | rfl
            · exact List.mem_of_mem_take (by rw [hL]; exact List.mem_cons_self ..)
            · exact List.mem_of_mem_drop (by rw [hR]; exact List.mem_cons_self ..)
          · rcases LayeredCircuit.mem_wireSet_parallel_iff _ hpar with hqL | hqR
            · exact List.mem_of_mem_take (by rw [hL]; exact CL.2 q hqL)
            · exact List.mem_of_mem_drop (by rw [hR]; exact CR.2 q hqR)⟩
    | _, _ => ⟨LayeredCircuit.empty m, fun _ hq ↦ by simp at hq⟩
termination_by qs.length

/-- Logarithmic-depth CNOT broadcast tree on a list of distinct qubits (`main.tex:468`). -/
def broadcastTree {m : ℕ} (qs : List (Fin m)) (hnd : qs.Nodup) : LayeredCircuit m :=
  (broadcastTreeAux qs hnd).1

theorem broadcastTree_wireSet {m : ℕ} (qs : List (Fin m)) (hnd : qs.Nodup) {q : Fin m}
    (hq : q ∈ (broadcastTree qs hnd).wireSet) : q ∈ qs :=
  (broadcastTreeAux qs hnd).2 q hq

private theorem broadcastTree_of_le_one {m : ℕ} {qs : List (Fin m)} (hnd : qs.Nodup)
    (h : qs.length ≤ 1) : broadcastTree qs hnd = LayeredCircuit.empty m := by
  simp only [broadcastTree]
  conv_lhs => rw [broadcastTreeAux]
  simp [h]

private theorem broadcastTree_of_split {m : ℕ} {qs : List (Fin m)} (hnd : qs.Nodup)
    (h : ¬qs.length ≤ 1) {a b : Fin m} {as bs : List (Fin m)}
    (hL : qs.take ((qs.length + 1) / 2) = a :: as)
    (hR : qs.drop ((qs.length + 1) / 2) = b :: bs) :
    ∃ (hab : a ≠ b) (hndL : (a :: as).Nodup) (hndR : (b :: bs).Nodup)
      (hdisj : Disjoint (broadcastTree (a :: as) hndL).wireSet
        (broadcastTree (b :: bs) hndR).wireSet),
      broadcastTree qs hnd =
        (LayeredCircuit.single (CliffordTGate.cnot a b hab)).append
          (LayeredCircuit.parallel (broadcastTree (a :: as) hndL)
            (broadcastTree (b :: bs) hndR) hdisj) := by
  have hnd_app : (qs.take ((qs.length + 1) / 2) ++ qs.drop ((qs.length + 1) / 2)).Nodup := by
    rwa [List.take_append_drop]
  have hndL : (a :: as).Nodup := hL ▸ (List.nodup_append.mp hnd_app).1
  have hndR : (b :: bs).Nodup := hR ▸ (List.nodup_append.mp hnd_app).2.1
  have hdisjLR : ∀ w ∈ a :: as, w ∉ b :: bs := fun w hwL hwR ↦
    (List.nodup_append.mp hnd_app).2.2 w (hL.symm ▸ hwL) w (hR.symm ▸ hwR) rfl
  have hab : a ≠ b := fun heq ↦ hdisjLR a (List.mem_cons_self ..) (heq ▸ List.mem_cons_self ..)
  have hdisj : Disjoint (broadcastTree (a :: as) hndL).wireSet
      (broadcastTree (b :: bs) hndR).wireSet := by
    rw [Finset.disjoint_left]
    intro q hqL hqR
    exact hdisjLR q (broadcastTree_wireSet _ _ hqL) (broadcastTree_wireSet _ _ hqR)
  refine ⟨hab, hndL, hndR, hdisj, ?_⟩
  simp only [broadcastTree]
  conv_lhs => rw [broadcastTreeAux]
  rw [dite_eq_right_of_eq_false (eq_false h)]
  split
  · rename_i a' as' b' bs' hL' hR'
    have hLa : a' = a ∧ as' = as := List.cons.inj (hL'.symm.trans hL)
    have hRb : b' = b ∧ bs' = bs := List.cons.inj (hR'.symm.trans hR)
    rcases hLa with ⟨rfl, rfl⟩; rcases hRb with ⟨rfl, rfl⟩
    rfl
  · rename_i heq
    exact (heq a as b bs hL hR).elim

theorem broadcastTree_tCount {m : ℕ} (qs : List (Fin m)) (hnd : qs.Nodup) :
    (broadcastTree qs hnd).tCount = 0 := by
  by_cases h : qs.length ≤ 1
  · rw [broadcastTree_of_le_one hnd h]; simp
  · obtain ⟨a, as, b, bs, hL, hR, h1, h2⟩ := list_split_mid h
    obtain ⟨_, hndL, hndR, _, heq⟩ := broadcastTree_of_split hnd h hL hR
    rw [heq]
    simp only [LayeredCircuit.tCount_append, LayeredCircuit.tCount_single,
      LayeredCircuit.tCount_parallel, broadcastTree_tCount (a :: as) hndL,
      broadcastTree_tCount (b :: bs) hndR]
    rfl
termination_by qs.length

theorem broadcastTree_tDepth {m : ℕ} (qs : List (Fin m)) (hnd : qs.Nodup) :
    (broadcastTree qs hnd).tDepth = 0 := by
  by_cases h : qs.length ≤ 1
  · rw [broadcastTree_of_le_one hnd h]; simp
  · obtain ⟨a, as, b, bs, hL, hR, h1, h2⟩ := list_split_mid h
    obtain ⟨_, hndL, hndR, hdisj, heq⟩ := broadcastTree_of_split hnd h hL hR
    rw [heq]
    have hle := LayeredCircuit.tDepth_parallel_le_add (broadcastTree (a :: as) hndL)
      (broadcastTree (b :: bs) hndR) hdisj
    rw [broadcastTree_tDepth (a :: as) hndL, broadcastTree_tDepth (b :: bs) hndR] at hle
    have h0 : (LayeredCircuit.parallel (broadcastTree (a :: as) hndL)
        (broadcastTree (b :: bs) hndR) hdisj).tDepth = 0 := by omega
    simp only [LayeredCircuit.tDepth_append, LayeredCircuit.tDepth_single, h0]
    rfl
termination_by qs.length

theorem broadcastTree_cnotCount {m : ℕ} (qs : List (Fin m)) (hnd : qs.Nodup) :
    (broadcastTree qs hnd).cnotCount = qs.length - 1 := by
  by_cases h : qs.length ≤ 1
  · rw [broadcastTree_of_le_one hnd h]; simp; omega
  · obtain ⟨a, as, b, bs, hL, hR, h1, h2⟩ := list_split_mid h
    have hsum : (a :: as).length + (b :: bs).length = qs.length := by
      rw [← hL, ← hR, ← List.length_append, List.take_append_drop]
    obtain ⟨_, hndL, hndR, _, heq⟩ := broadcastTree_of_split hnd h hL hR
    rw [heq]
    simp only [LayeredCircuit.cnotCount_append, LayeredCircuit.cnotCount_single,
      LayeredCircuit.cnotCount_parallel, broadcastTree_cnotCount (a :: as) hndL,
      broadcastTree_cnotCount (b :: bs) hndR]
    change 1 + (((a :: as).length - 1) + ((b :: bs).length - 1)) = qs.length - 1
    omega
termination_by qs.length

theorem broadcastTree_depth_le {m : ℕ} (qs : List (Fin m)) (hnd : qs.Nodup) :
    (broadcastTree qs hnd).depth ≤ Nat.clog 2 qs.length := by
  by_cases h : qs.length ≤ 1
  · rw [broadcastTree_of_le_one hnd h]; simp
  · obtain ⟨a, as, b, bs, hL, hR, h1, h2⟩ := list_split_mid h
    have hLle : (a :: as).length ≤ (qs.length + 1) / 2 := by rw [← hL, List.length_take]; omega
    have hRle : (b :: bs).length ≤ (qs.length + 1) / 2 := by rw [← hR, List.length_drop]; omega
    have hclog : Nat.clog 2 qs.length = Nat.clog 2 ((qs.length + 1) / 2) + 1 :=
      Nat.clog_of_one_lt (by norm_num) (by omega)
    obtain ⟨_, hndL, hndR, _, heq⟩ := broadcastTree_of_split hnd h hL hR
    rw [heq]
    simp only [LayeredCircuit.depth_append, LayeredCircuit.depth_single,
      LayeredCircuit.depth_parallel]
    have hdL := le_trans (broadcastTree_depth_le (a :: as) hndL) (Nat.clog_mono_right 2 hLle)
    have hdR := le_trans (broadcastTree_depth_le (b :: bs) hndR) (Nat.clog_mono_right 2 hRle)
    omega
termination_by qs.length

theorem broadcastTree_eval_ket {m : ℕ} (qs : List (Fin m)) (hnd : qs.Nodup) (x : Fin m → Bool) :
    (broadcastTree qs hnd).eval (ket x) = ket (broadcastTreeMap qs x) := by
  by_cases h : qs.length ≤ 1
  · rw [broadcastTree_of_le_one hnd h, broadcastTreeMap_of_le_one h]; simp
  · obtain ⟨a, as, b, bs, hL, hR, h1, h2⟩ := list_split_mid h
    obtain ⟨_, hndL, hndR, _, heq⟩ := broadcastTree_of_split hnd h hL hR
    rw [heq, broadcastTreeMap_of_split h hL hR]
    simp only [LayeredCircuit.eval_append, LayeredCircuit.eval_single,
      CliffordTGate.eval_cnot_ket, LayeredCircuit.eval_parallel]
    rw [broadcastTree_eval_ket (a :: as) hndL, broadcastTree_eval_ket (b :: bs) hndR]
termination_by qs.length

/-- Logarithmic-depth `CNOT_n` (`main.tex:468`, Table 3 row 2): `T† · CNOT(ctrl, head) · T` with
depth `≤ 2⌈log₂ n⌉ + 1`, CNOT count `2n - 1`, `0` T-gates, `0` ancillas. -/
def cnotFanoutTree {m : ℕ} (ctrl : Fin m) :
    (tgts : List (Fin m)) → tgts.Nodup → ctrl ∉ tgts → LayeredCircuit m
  | [], _, _ => LayeredCircuit.empty m
  | t :: ts, hnd, hctrl =>
    let T := broadcastTree (t :: ts) hnd
    let hct : ctrl ≠ t := fun h ↦ hctrl (h ▸ List.mem_cons_self ..)
    T.dagger.append ((LayeredCircuit.single (CliffordTGate.cnot ctrl t hct)).append T)

theorem cnotFanoutTree_tCount {m : ℕ} (ctrl : Fin m) (tgts : List (Fin m))
    (hnd : tgts.Nodup) (hctrl : ctrl ∉ tgts) :
    (cnotFanoutTree ctrl tgts hnd hctrl).tCount = 0 := by
  cases tgts with
  | nil => simp [cnotFanoutTree]
  | cons t ts =>
    simp only [cnotFanoutTree, LayeredCircuit.tCount_append, LayeredCircuit.tCount_dagger,
      LayeredCircuit.tCount_single, broadcastTree_tCount]
    rfl

theorem cnotFanoutTree_tDepth {m : ℕ} (ctrl : Fin m) (tgts : List (Fin m))
    (hnd : tgts.Nodup) (hctrl : ctrl ∉ tgts) :
    (cnotFanoutTree ctrl tgts hnd hctrl).tDepth = 0 := by
  cases tgts with
  | nil => simp [cnotFanoutTree]
  | cons t ts =>
    simp only [cnotFanoutTree, LayeredCircuit.tDepth_append, LayeredCircuit.tDepth_dagger,
      LayeredCircuit.tDepth_single, broadcastTree_tDepth]
    rfl

theorem cnotFanoutTree_depth_le {m : ℕ} (ctrl : Fin m) (tgts : List (Fin m))
    (hnd : tgts.Nodup) (hctrl : ctrl ∉ tgts) :
    (cnotFanoutTree ctrl tgts hnd hctrl).depth ≤
      if tgts = [] then 0 else 2 * Nat.clog 2 tgts.length + 1 := by
  cases tgts with
  | nil => simp [cnotFanoutTree]
  | cons t ts =>
    simp only [cnotFanoutTree, reduceCtorEq, ↓reduceIte, LayeredCircuit.depth_append,
      LayeredCircuit.depth_dagger, LayeredCircuit.depth_single]
    have hd := broadcastTree_depth_le (t :: ts) hnd
    omega

theorem cnotFanoutTree_cnotCount {m : ℕ} (ctrl : Fin m) (tgts : List (Fin m))
    (hnd : tgts.Nodup) (hctrl : ctrl ∉ tgts) :
    (cnotFanoutTree ctrl tgts hnd hctrl).cnotCount =
      if tgts = [] then 0 else 2 * tgts.length - 1 := by
  cases tgts with
  | nil => simp [cnotFanoutTree]
  | cons t ts =>
    simp only [cnotFanoutTree, reduceCtorEq, ↓reduceIte, LayeredCircuit.cnotCount_append,
      LayeredCircuit.cnotCount_dagger, LayeredCircuit.cnotCount_single, broadcastTree_cnotCount,
      List.length_cons]
    change ts.length + (1 + ts.length) = 2 * (ts.length + 1) - 1
    omega

theorem cnotFanoutTree_wireSet {m : ℕ} (ctrl : Fin m) (tgts : List (Fin m))
    (hnd : tgts.Nodup) (hctrl : ctrl ∉ tgts) {q : Fin m}
    (hq : q ∈ (cnotFanoutTree ctrl tgts hnd hctrl).wireSet) : q = ctrl ∨ q ∈ tgts := by
  cases tgts with
  | nil => simp [cnotFanoutTree] at hq
  | cons t ts =>
    simp only [cnotFanoutTree, LayeredCircuit.wireSet_append, LayeredCircuit.wireSet_dagger,
      LayeredCircuit.wireSet_single, Finset.mem_union] at hq
    rcases hq with h1 | (h2 | h3)
    · exact Or.inr (broadcastTree_wireSet _ _ h1)
    · simp only [CliffordTGate.wireSet_cnot, Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_self ..)
    · exact Or.inr (broadcastTree_wireSet _ _ h3)

theorem cnotFanoutTree_eval_ket {m : ℕ} (ctrl : Fin m) (tgts : List (Fin m))
    (hnd : tgts.Nodup) (hctrl : ctrl ∉ tgts) (x : Fin m → Bool) :
    (cnotFanoutTree ctrl tgts hnd hctrl).eval (ket x) = ket (fanoutMap ctrl tgts x) := by
  cases tgts with
  | nil =>
    rw [show fanoutMap ctrl [] x = x from funext fun _ ↦ by simp [fanoutMap]]
    simp [cnotFanoutTree]
  | cons t ts =>
    simp only [cnotFanoutTree, LayeredCircuit.eval_append, LayeredCircuit.eval_single]
    obtain ⟨z, hzx, hdag⟩ := eval_dagger_ket_of_classical (broadcastTree_eval_ket (t :: ts) hnd) x
    have hzc : z ctrl = x ctrl := by
      rw [← hzx, broadcastTreeMap_eq_off (t :: ts) z ctrl hctrl]
    rw [hdag, CliffordTGate.eval_cnot_ket, hzc, broadcastTree_eval_ket]
    cases hx : x ctrl
    · simp only [Bool.bne_false, Function.update_eq_self, hzx]
      congr 1; funext q; simp [fanoutMap, hx]
    · simp only [Bool.bne_true, broadcastTreeMap_flip_head t ts hnd z, hzx]
      congr 1; funext q; simp [fanoutMap, hx]

theorem cnotFanoutTree_layers_nil {m : ℕ} (ctrl : Fin m)
    (hnd : ([] : List (Fin m)).Nodup) (hctrl : ctrl ∉ ([] : List (Fin m))) :
    (cnotFanoutTree ctrl [] hnd hctrl).layers = [] :=
  LayeredCircuit.layers_empty

theorem cnotFanoutTree_layers_flatten_cons {m : ℕ} (ctrl t : Fin m) (ts : List (Fin m))
    (hnd : (t :: ts).Nodup) (hctrl : ctrl ∉ t :: ts) :
    (cnotFanoutTree ctrl (t :: ts) hnd hctrl).layers.flatten =
      (broadcastTree (t :: ts) hnd).dagger.layers.flatten ++
        [CliffordTGate.cnot ctrl t (fun h ↦ hctrl (h ▸ List.mem_cons_self ..))] ++
        (broadcastTree (t :: ts) hnd).layers.flatten := by
  simp only [cnotFanoutTree, LayeredCircuit.layers_append, LayeredCircuit.layers_single,
    List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

end Papers.arxiv_1812_00954

end
